// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, BTreeSet};

use serde::Serialize;
use sha2::{Digest, Sha256};

use super::{
    rvalues::AliasingMode,
    serialize::{
        serialize_boxed_ty, serialize_ty_slice, serialize_u128_decimal,
        serialize_u128_slice_decimal,
    },
    struct_ids::StructIdRange,
    target_layout::TargetLayout,
};

/// Admitted integer widths, corresponding 1-to-1 to
/// `Trusted.MirAst.IntWidth`. `Isize` has the pointer width of the capture
/// target ([`TargetLayout::current`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum IntWidth {
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
}

impl IntWidth {
    pub fn bits(self) -> u32 {
        match self {
            Self::I8 => 8,
            Self::I16 => 16,
            Self::I32 => 32,
            Self::I64 => 64,
            Self::Isize => TargetLayout::current().pointer_bits,
            Self::I128 => 128,
        }
    }

    pub fn mask(self) -> u128 {
        let bits = self.bits();
        if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 }
    }

    pub const fn lean_name(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
            Self::Isize => "isize",
        }
    }
}

/// Admitted binary floating-point widths, corresponding 1-to-1 to
/// `Trusted.MirAst.FloatWidth`. `f16` and `f128` stay refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum FloatWidth {
    F32,
    F64,
}

impl FloatWidth {
    /// The unsigned integer width with the same size and alignment, which
    /// stores the raw bit pattern (`Trusted.MirAst.FloatWidth.bitsWidth`).
    pub const fn bits_width(self) -> IntWidth {
        match self {
            Self::F32 => IntWidth::I32,
            Self::F64 => IntWidth::I64,
        }
    }

    pub const fn lean_name(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }
}

/// Element scalar type of a fixed-width packed SIMD vector (`Ty::Simd`),
/// corresponding 1-to-1 to `Trusted.MirAst.SimdElemTy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum SimdElemTy {
    Int(IntTy),
    Float { width: FloatWidth },
}

/// Maximum lane count admitted by `rustc` (`MAX_SIMD_LANES = 32768`,
/// matching `Trusted.MirSemantics.simdAdmitted`).
pub const MAX_SIMD_LANES: usize = 32_768;

impl SimdElemTy {
    /// The integer width with the size and alignment of the lane.
    const fn bits_width(self) -> IntWidth {
        match self {
            Self::Int(ity) => ity.width,
            Self::Float { width } => width.bits_width(),
        }
    }

    pub fn byte_size(self) -> usize {
        (self.bits_width().bits() / 8) as usize
    }

    pub fn align_log2(self) -> u32 {
        TargetLayout::current().int_align_log2(self.bits_width())
    }

    pub fn to_ty(self) -> Ty {
        match self {
            Self::Int(ity) => Ty::Int(ity),
            Self::Float { width } => Ty::Float { width },
        }
    }

    pub fn lean_expr(self) -> String {
        match self {
            Self::Int(ity) => format!(
                "(Trusted.MirAst.SimdElemTy.int Trusted.MirAst.IntWidth.{} {})",
                ity.width.lean_name(),
                ity.signed
            ),
            Self::Float { width } => format!(
                "(Trusted.MirAst.SimdElemTy.float Trusted.MirAst.FloatWidth.{})",
                width.lean_name()
            ),
        }
    }
}

/// Whether `Ty::Simd { elem, lanes, align_log2 }` satisfies
/// `Trusted.MirSemantics.simdAdmitted`: `1 <= lanes <= 32768`, byte size
/// strictly below the target's object size bound,
/// `elem.align_log2() <= align_log2 <= 29`, and byte size divisible by
/// `2^align_log2` (zero trailing padding).
pub fn simd_admitted(elem: SimdElemTy, lanes: usize, align_log2: u32) -> bool {
    if lanes == 0 || lanes > MAX_SIMD_LANES {
        return false;
    }
    let Some(size) = lanes.checked_mul(elem.byte_size()) else {
        return false;
    };
    if (size as u64) >= TargetLayout::current().obj_size_bound() {
        return false;
    }
    if align_log2 < elem.align_log2() || align_log2 > 29 {
        return false;
    }
    let align_bytes = 1usize << align_log2;
    size % align_bytes == 0
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct IntTy {
    pub width: IntWidth,
    pub signed: bool,
}

impl IntTy {
    /// Whether `core` implements the lossless conversion
    /// `impl From<self> for dst`, as `Trusted.MirSemantics.intFromPairAdmitted`
    /// decides it. The arms list the integer `impl_from!` invocations of
    /// `library/core/src/convert/num.rs:89-99,102-112,115-124,129-131`
    /// (`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) one for
    /// one, in upstream order:
    ///
    /// ```text
    /// // unsigned integer -> unsigned integer
    /// impl_from!(u8 => u16, #[stable(feature = "lossless_int_conv", since = "1.5.0")]);
    /// ...
    /// // signed integer -> signed integer
    /// impl_from!(i8 => i16, #[stable(feature = "lossless_int_conv", since = "1.5.0")]);
    /// ...
    /// // unsigned integer -> signed integer
    /// impl_from!(u8 => i16, #[stable(feature = "lossless_int_conv", since = "1.5.0")]);
    /// ...
    /// // The C99 standard defines bounds on INTPTR_MIN, INTPTR_MAX, and UINTPTR_MAX
    /// // which imply that pointer-sized integers must be at least 16 bits:
    /// // https://port70.net/~nsz/c/c99/n1256.html#7.18.2.4
    /// impl_from!(u16 => usize, #[stable(feature = "lossless_iusize_conv", since = "1.26.0")]);
    /// impl_from!(u8 => isize, #[stable(feature = "lossless_iusize_conv", since = "1.26.0")]);
    /// impl_from!(i16 => isize, #[stable(feature = "lossless_iusize_conv", since = "1.26.0")]);
    /// ```
    ///
    /// Every other pair is `false`: `core` converts those only through
    /// `TryFrom`, or through the reflexive `impl<T> From<T> for T`, which is
    /// a different function.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/convert/num.rs#L88-L131
    pub(crate) const fn lossless_from_admitted(self, dst: IntTy) -> bool {
        use IntWidth::{I8, I16, I32, I64, I128, Isize};
        matches!(
            (self.width, self.signed, dst.width, dst.signed),
            // unsigned integer -> unsigned integer
            (I8, false, I16, false)
                | (I8, false, I32, false)
                | (I8, false, I64, false)
                | (I8, false, I128, false)
                | (I8, false, Isize, false)
                | (I16, false, I32, false)
                | (I16, false, I64, false)
                | (I16, false, I128, false)
                | (I32, false, I64, false)
                | (I32, false, I128, false)
                | (I64, false, I128, false)
                // signed integer -> signed integer
                | (I8, true, I16, true)
                | (I8, true, I32, true)
                | (I8, true, I64, true)
                | (I8, true, I128, true)
                | (I8, true, Isize, true)
                | (I16, true, I32, true)
                | (I16, true, I64, true)
                | (I16, true, I128, true)
                | (I32, true, I64, true)
                | (I32, true, I128, true)
                | (I64, true, I128, true)
                // unsigned integer -> signed integer
                | (I8, false, I16, true)
                | (I8, false, I32, true)
                | (I8, false, I64, true)
                | (I8, false, I128, true)
                | (I16, false, I32, true)
                | (I16, false, I64, true)
                | (I16, false, I128, true)
                | (I32, false, I64, true)
                | (I32, false, I128, true)
                | (I64, false, I128, true)
                // pointer-sized targets (at least 16 bits)
                | (I16, false, Isize, false)
                | (I8, false, Isize, true)
                | (I16, true, Isize, true)
        )
    }

    /// Whether `core` implements the checked conversion
    /// `impl TryFrom<self> for dst` with `type Error = TryFromIntError`, as
    /// `Trusted.MirSemantics.intTryFromPairAdmitted` decides it: the two
    /// types are distinct and have no lossless `From` impl
    /// ([`IntTy::lossless_from_admitted`]). The `impl_try_from_*!`
    /// invocations of `library/core/src/convert/num.rs:393-425,474-497`
    /// (`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`, the
    /// second range under `#[cfg(target_pointer_width = "64")]`) cover exactly
    /// these 97 ordered pairs. Lines 427-472 list the same pairs for 16-bit
    /// and 32-bit pointers. For every other pair `try_from` is the blanket
    /// impl over `Into`, whose error type is `Infallible`.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/convert/num.rs#L393-L497
    pub(crate) fn checked_try_from_admitted(self, dst: IntTy) -> bool {
        self != dst && !self.lossless_from_admitted(dst)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum EnumTagRepr {
    ZeroSized,
    Scalar(IntTy),
}

/// Recover discriminant bits from raw tag bits as `rustc` does for
/// `TagEncoding::Direct`. The tag is read at the integer type of its layout
/// primitive and then cast to the discriminant type ("Cast bits from tag
/// layout to discriminant layout."). That integer cast first makes sure the
/// value "is sign-extended *if* it has a signed type" and then truncates it to
/// the target size.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/discriminant.rs#L95-L96
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/discriminant.rs#L119-L123
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/cast.rs#L266-L286
pub(super) fn tag_bits_to_discr_bits(tag: IntTy, discr_width: IntWidth, raw_tag: u128) -> u128 {
    let masked_tag = raw_tag & tag.width.mask();
    let extended = if tag.signed {
        let shift = 128 - tag.width.bits();
        (((masked_tag << shift) as i128) >> shift) as u128
    } else {
        masked_tag
    };
    extended & discr_width.mask()
}

/// Validated fieldless enum descriptor matching `Trusted.MirAst.EnumTy` and
/// `Trusted.MirSemantics.enumAdmitted`.
///
/// Private fields guarantee that every `EnumTy` instance is inhabited, has
/// fewer than `2^32` variants, carries pairwise-distinct discriminants within
/// `discr_width`, and round-trips losslessly through `tag_repr`.
///
/// `id` is the nominal key that Lean compares in enum type equality. Capture
/// derives it with `extract::enum_id` from the enum's semantic path rather
/// than from a compiler index, and refuses any emitted key shared by two local
/// enum definitions in the crate. This constructor does not check how the key
/// was derived.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EnumTy {
    id: u32,
    discr_width: IntWidth,
    discr_signed: bool,
    tag_repr: EnumTagRepr,
    #[serde(serialize_with = "serialize_u128_slice_decimal")]
    discriminants: Vec<u128>,
    /// For an instantiation of a generic crate-local fieldless enum
    /// ([`EnumTy::with_instance_key`]), its canonical pre-hash key and the key
    /// of its definition; `None` otherwise. Its own id names no definition, so
    /// [`Ty::collect_enum_ids`] records the definition key instead (catching
    /// definitions that share a printed path) and
    /// [`check_enum_instance_ids`] checks the id. The model sees an ordinary
    /// `Trusted.MirAst.EnumTy` either way.
    #[serde(skip)]
    pub(super) instance: Option<(String, u32)>,
    /// Whether this enum is a crate-local definition (`true`) or a modeled
    /// sysroot fieldless enum such as `core::sync::atomic::Ordering` (`false`).
    #[serde(skip)]
    pub(super) local: bool,
}

impl EnumTy {
    pub fn try_new(
        id: u32,
        discr: IntTy,
        tag_repr: EnumTagRepr,
        discriminants: Vec<u128>,
    ) -> Result<Self, String> {
        if discriminants.is_empty() {
            return Err("uninhabited zero-variant enums are unsupported".into());
        }
        if u64::try_from(discriminants.len()).unwrap_or(u64::MAX) >= (1u64 << 32) {
            return Err("enum variant count is at or above 2^32".into());
        }
        let discr_mask = discr.width.mask();
        for &d in &discriminants {
            if d > discr_mask {
                return Err("enum discriminant exceeds its discriminant width".into());
            }
        }
        let unique: BTreeSet<u128> = discriminants.iter().copied().collect();
        if unique.len() != discriminants.len() {
            return Err("duplicate enum discriminants are unsupported".into());
        }
        match tag_repr {
            EnumTagRepr::ZeroSized => {
                if discriminants.len() != 1 {
                    return Err("zero-sized enum tag requires a single variant".into());
                }
            }
            EnumTagRepr::Scalar(tag) => {
                let tag_mask = tag.width.mask();
                for &d in &discriminants {
                    let recovered = tag_bits_to_discr_bits(tag, discr.width, d & tag_mask);
                    if recovered != d {
                        return Err(
                            "enum discriminant does not round-trip through its tag representation"
                                .into(),
                        );
                    }
                }
            }
        }
        Ok(Self {
            id,
            discr_width: discr.width,
            discr_signed: discr.signed,
            tag_repr,
            discriminants,
            instance: None,
            local: true,
        })
    }

    /// Mark this fieldless enum as a sysroot definition (not crate-local) so
    /// nominal local-definition collision checks treat its key like a sysroot
    /// payload enum.
    pub fn as_sysroot(self) -> Self {
        Self { local: false, ..self }
    }

    /// Mark this crate-local fieldless enum as the instantiation keyed by
    /// `key` of the definition keyed by `def`. The digest of `key`
    /// ([`synthetic_struct_id`]) must be its id, so the emitted id always
    /// derives from the whole instantiation key.
    pub fn with_instance_key(self, key: String, def: u32) -> Result<Self, String> {
        if self.instance.is_some() || synthetic_struct_id(&key) != self.id {
            return Err(format!("enum instantiation id does not derive from its key `{key}`"));
        }
        Ok(Self { instance: Some((key, def)), ..self })
    }

    /// Whether this enum is an instantiation of a generic crate-local
    /// fieldless enum definition.
    pub fn is_instance(&self) -> bool {
        self.instance.is_some()
    }

    pub fn id(&self) -> u32 {
        self.id
    }

    pub fn discr(&self) -> IntTy {
        IntTy { width: self.discr_width, signed: self.discr_signed }
    }

    pub fn tag_repr(&self) -> EnumTagRepr {
        self.tag_repr
    }

    pub fn discriminants(&self) -> &[u128] {
        &self.discriminants
    }
}

/// Validated struct layout descriptor matching `Trusted.MirAst.StructLayout`
/// and the checks of `Trusted.MirSemantics.layoutOfArrayV2` and
/// `structFieldSpansV2`.
///
/// `field_offsets` are indexed in field-declaration (`FieldIdx`) order, not
/// memory order. `id` is the nominal key that `extract::struct_id` derives
/// from the struct's semantic path; `capture.rs` refuses any emitted key
/// shared by two local struct definitions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct StructLayout {
    pub(super) id: u32,
    pub(super) size: usize,
    pub(super) align_log2: u32,
    pub(super) field_offsets: Vec<usize>,
}

impl StructLayout {
    pub fn id(&self) -> u32 {
        self.id
    }

    pub fn size(&self) -> usize {
        self.size
    }

    pub fn align_log2(&self) -> u32 {
        self.align_log2
    }

    pub fn field_offsets(&self) -> &[usize] {
        &self.field_offsets
    }
}

/// Validated struct type matching `Trusted.MirAst.MirTy.struct_`.
///
/// Private fields guarantee the layout invariants shared by every constructor
/// (mirroring `layoutOfArrayV2` and `structFieldSpansV2`): one offset per
/// field, every field placed aligned to `min(field_align, struct_align)` and
/// in bounds, nonzero-size fields pairwise disjoint, and a size that is a
/// multiple of the alignment and below the target's object size bound.
/// Field-type admission depends on the constructor:
/// [`StructTy::try_new`], [`StructTy::try_new_synthetic`], and
/// [`StructTy::try_new_tuple`] restrict every field to owned Profile v2 data
/// ([`Ty::is_owned_data`]); [`StructTy::try_new_variant`] additionally admits
/// enum-variant reference fields ([`Ty::is_ref_enum_field_v2`]); and
/// [`StructTy::try_new_ptr_or_ref`] and
/// [`StructTy::try_new_synthetic_ptr_or_ref`] (crate-local structs, their
/// concrete generic instantiations, closures, and iterators with their
/// adapters) additionally admit borrowed reference or raw-pointer fields
/// ([`Ty::is_ptr_or_ref_struct_field_v2`]) and fields of reference data
/// ([`Ty::is_ref_data_v2`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructTy {
    pub(super) layout: StructLayout,
    pub(super) fields: Vec<Ty>,
    /// Canonical pre-hash identity key for a synthetic (non-local) struct
    /// (`Some(...)`) — such as a tuple lowered to a struct
    /// ([`StructTy::try_new_tuple`]) or a monomorphized sysroot struct
    /// ([`StructTy::try_new_synthetic`]) — or `None` for a crate-local nominal
    /// struct definition. The model sees an ordinary `.struct_` either way;
    /// retaining the pre-hash key lets [`check_synthetic_struct_ids`] reject
    /// 32-bit digest collisions even between distinct synthetic structs that
    /// share a layout and field list.
    pub(super) synthetic: Option<String>,
    /// The key of the generic crate-local struct definition that this
    /// synthetic struct instantiates ([`StructTy::with_instance_def`]), which
    /// [`Ty::collect_struct_ids`] records so that definitions sharing a
    /// printed path are refused.
    pub(super) instance_def: Option<u32>,
}

impl Serialize for StructTy {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // Keep the nominal layout id for existing consumers. A tool that
        // reconstructs Lean signatures also needs the model's id when it
        // differs. Never serialize the private pre-hash keys.
        #[derive(Serialize)]
        struct Encoded<'a> {
            layout: &'a StructLayout,
            #[serde(serialize_with = "serialize_ty_slice")]
            fields: &'a [Ty],
            #[serde(skip_serializing_if = "Option::is_none")]
            lean_id: Option<u64>,
        }
        let id = self.lean_data_id();
        Encoded {
            layout: &self.layout,
            fields: &self.fields,
            lean_id: (id != u64::from(self.layout.id())).then_some(id),
        }
        .serialize(serializer)
    }
}

impl StructTy {
    pub(crate) fn is_field_view(&self) -> bool {
        self.synthetic.as_deref().is_some_and(|key| key.starts_with("anneal:field-view:v1:"))
    }

    pub(crate) fn is_bound_view(&self) -> bool {
        self.synthetic
            .as_deref()
            .is_some_and(|key| key.starts_with("anneal:field-view:v1:bounds:"))
    }

    pub(crate) fn is_vector_view(&self) -> bool {
        self.synthetic
            .as_deref()
            .is_some_and(|key| key.starts_with("anneal:field-view:v1:vector:"))
    }

    fn inactive_payload(&self) -> bool {
        self.synthetic.as_deref().is_some_and(|key| key.starts_with("anneal:unread:v1:inactive:"))
    }

    pub(crate) fn is_unread_storage(&self) -> bool {
        self.synthetic.as_deref().is_some_and(|key| key.starts_with("anneal:unread:v1:"))
    }

    fn is_slice_iterator(&self) -> bool {
        self.synthetic.as_deref().is_some_and(|key| key.starts_with("anneal:iterator:"))
    }

    pub(crate) fn service_arc_layout(&self) -> Option<(u32, usize, u32)> {
        let id = self.synthetic.as_deref()?.strip_prefix(Ty::SERVICE_ARC_KEY)?.parse().ok()?;
        let [Ty::RawPtr { mutability: Mutability::Shared, pointee }] = self.fields() else {
            return None;
        };
        let Ty::Array { elem, len } = &**pointee else { return None };
        (elem.is_byte() && *len > 16 && len.is_multiple_of(8)).then(|| (id, len - 16, 3))
    }

    fn is_stored_byte_pair(&self) -> bool {
        self.synthetic.as_deref().is_some_and(|key| key.starts_with("anneal:byte-pair:v1:"))
    }

    fn is_enumerate(&self) -> bool {
        self.synthetic.as_deref().is_some_and(|key| key.starts_with(Ty::ENUMERATE_KEY))
    }

    /// Strings, byte Arcs, cursors, and `Enumerate`s have stronger invariants
    /// than ordinary structs with the same fields. Give each its own id range.
    pub(crate) fn lean_data_id(&self) -> u64 {
        let id = self.layout.id();
        if self.synthetic.as_deref() == Some(Ty::STRING_KEY) {
            StructIdRange::OwnedBytes.id(0)
        } else if self.synthetic.as_deref() == Some(Ty::DEQUE_KEY) {
            StructIdRange::OwnedBytes.id(2)
        } else if let Some((service, _, _)) = self.service_arc_layout() {
            StructIdRange::ServiceArc.id(service)
        } else if self.is_stored_byte_pair() {
            StructIdRange::StoredPair.id(id)
        } else if self.is_vector_view() {
            StructIdRange::VectorView.id(id)
        } else if self.is_unread_storage() {
            StructIdRange::UnreadStorage.id(id)
        } else if self.synthetic.as_deref() == Some(Ty::BYTE_ARC_KEY) {
            StructIdRange::OwnedBytes.id(1)
        } else if self.is_slice_iterator() {
            StructIdRange::IteratorState.id(id)
        } else if self.is_enumerate() {
            StructIdRange::Enumerate.id(id)
        } else {
            StructIdRange::Plain.id(id)
        }
    }

    pub fn try_new(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        Self::try_new_with(id, size, align_log2, field_offsets, fields, Ty::is_owned_data)
    }

    /// A payload enum variant's payload struct, whose fields may also hold
    /// references ([`Ty::is_enum_field_v2`]); [`AdtEnumTy`] then admits the
    /// enum only as owned data or as an enum of such fields
    /// ([`Ty::is_supported_v2_local`]).
    pub fn try_new_variant(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        Self::try_new_with(id, size, align_log2, field_offsets, fields, Ty::is_enum_field_v2)
    }

    /// A variant of the authenticated core Bound. A second-level shared
    /// reference may occur only as the result of borrowing a key.
    pub(crate) fn try_new_bound_variant(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        Self::try_new_with(id, size, align_log2, field_offsets, fields, |x| {
            x.is_bound_input()
                || matches!(x, Ty::Ref { mutability: Mutability::Shared, pointee }
                    if pointee.is_bound_input())
                || x.is_bound_key_ref()
        })
    }

    /// A payload enum variant's payload struct under Profile v3 Tree Borrows,
    /// whose fields may also be Tree Borrows struct fields
    /// ([`Ty::is_supported_tb_struct_field`]), such as the `&mut T` payload
    /// of `Option<&mut T>` (`Trusted.MirSemantics.isSupportedTbVariantListTy`).
    pub fn try_new_variant_tb(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        Self::try_new_with(id, size, align_log2, field_offsets, fields, |f| {
            f.is_owned_data()
                || f.is_ref_enum_field_v2()
                || f.is_supported_tb_struct_field()
                || f.is_buffer_owner_tb()
        })
    }

    /// An uninhabited payload enum variant's payload struct, matching the
    /// uninhabited branch of `Trusted.MirSemantics.adtVariantWfV2`. At least
    /// one field must be uninhabited (`!f.is_inhabited_v2()`), and every field
    /// must belong to the admitted variant-field fragment and have a Profile v2
    /// layout, while the fields are not required to fit within the enum or to
    /// be disjoint from each other or its tag.
    pub fn try_new_uninhabited_variant(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if field_offsets.len() != fields.len() {
            return Err(format!(
                "struct layout has {} offsets for {} fields",
                field_offsets.len(),
                fields.len()
            ));
        }
        let size_u64 = u64::try_from(size).map_err(|_| "struct size overflows u64")?;
        let size_bound = TargetLayout::current().obj_size_bound();
        if size_u64 >= size_bound {
            return Err(format!("struct size {size} is not below 2^{}", size_bound.ilog2()));
        }
        let Some(align) = (align_log2 <= 29).then(|| 1u64 << align_log2) else {
            return Err(format!("struct alignment 2^{align_log2} is unsupported"));
        };
        if !size_u64.is_multiple_of(align) {
            return Err(format!("struct size {size} is not a multiple of its alignment {align}"));
        }
        for (index, field) in fields.iter().enumerate() {
            if !field.is_enum_field_v2() {
                return Err(format!(
                    "struct field {index} of type {field:?} is outside the Profile v2 owned \
                     data fragment"
                ));
            }
            if field.v2_layout().is_none() {
                return Err(format!("struct field {index} of type {field:?} lacks layout"));
            }
        }
        if !fields.iter().any(|f| !f.is_inhabited_v2()) {
            return Err("uninhabited enum variant must have an uninhabited field".into());
        }
        Ok(Self {
            layout: StructLayout { id, size, align_log2, field_offsets },
            fields,
            synthetic: None,
            instance_def: None,
        })
    }

    /// A crate-local struct whose fields may be owned data, borrowed
    /// references / raw pointers ([`Ty::is_ptr_or_ref_struct_field_v2`]), or
    /// reference data ([`Ty::is_ref_data_v2`]). [`Ty::is_supported_v2_local`]
    /// admits the struct only when it is purely owned data or satisfies
    /// [`Ty::is_ptr_or_ref_struct_v2`] (preventing structs that mix `Vec`/`Box`
    /// heap handles with refs/raw pointers).
    pub fn try_new_ptr_or_ref(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        let buffer = Ty::is_service_buffer_fields(&fields);
        // The other modes admit no reference data beyond the fields that they
        // share.
        let ref_data = AliasingMode::current() == AliasingMode::NoAliasingV2;
        Self::try_new_with(id, size, align_log2, field_offsets, fields, |f| {
            buffer || f.is_struct_field_v2() || (ref_data && f.is_ref_data_v2())
        })
    }

    /// A crate-local struct lowered under Profile v3 Tree Borrows: a field may
    /// be any [`Self::try_new_ptr_or_ref`] field or any Tree Borrows struct
    /// field ([`Ty::is_supported_tb_struct_field`]), such as the
    /// `Option<&'a mut gz_header>` payload enum or a `&'a mut State<'a>`
    /// reference to a struct that has reference fields itself. Admission as a
    /// local is still checked by [`Ty::is_supported_tb_local`].
    pub fn try_new_ptr_or_ref_tb(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        Self::try_new_with(id, size, align_log2, field_offsets, fields, |f| {
            f.is_struct_field_v2()
                || f.is_supported_tb_struct_field()
                || f.is_buffer_owner_tb()
                || f.buffer_slice_element().is_some()
                || f.record_slice_element().is_some()
        })
    }

    /// [`Self::try_new_ptr_or_ref_tb`] for a concrete instantiation of a
    /// generic crate-local struct, keyed like
    /// [`Self::try_new_synthetic_ptr_or_ref`].
    pub fn try_new_synthetic_ptr_or_ref_tb(
        key: String,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if key.is_empty() {
            return Err("synthetic struct key must be non-empty".into());
        }
        let id = synthetic_struct_id(&key);
        let sty = if key.starts_with("anneal:closure:v1:")
            && matches!(fields.as_slice(), [edit] if edit.is_edit_loan())
        {
            Self::try_new_with(id, size, align_log2, field_offsets, fields, Ty::is_edit_loan)?
        } else if key.starts_with("anneal:closure:v1:")
            && (Ty::is_leaf_factory_fields(&fields)
                || matches!(fields.as_slice(), [loan] if loan.is_entry_buffer_ref()))
        {
            Self::try_new_with(id, size, align_log2, field_offsets, fields, |t| {
                matches!(t, Ty::Ref { mutability: Mutability::Shared, .. })
            })?
        } else {
            Self::try_new_ptr_or_ref_tb(id, size, align_log2, field_offsets, fields)?
        };
        Ok(Self { synthetic: Some(key), ..sty })
    }

    /// Raw-pointer wrapper structs admitted under Profile v3 Tree Borrows
    /// (`Trusted.MirSemantics.isSupportedTbStructTy`), e.g. `WriteBackOnDrop`.
    pub fn try_new_tb(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        Self::try_new_with(
            id,
            size,
            align_log2,
            field_offsets,
            fields,
            Ty::is_supported_tb_struct_field,
        )
    }

    /// A synthetic (non-local) struct lowered to `MirTy.struct_` under
    /// Profile v3 Tree Borrows (admitting raw-pointer fields inside
    /// `UnsafeCell<*mut T>` / `Cell<*mut T>` wrappers).
    pub fn try_new_synthetic_tb(
        key: String,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if key.is_empty() {
            return Err("synthetic struct key must be non-empty".into());
        }
        let id = synthetic_struct_id(&key);
        let sty = Self::try_new_tb(id, size, align_log2, field_offsets, fields)?;
        Ok(Self { synthetic: Some(key), ..sty })
    }

    /// Whether this is the synthetic struct that capture lowers
    /// `core::cell::UnsafeCell<T>` to under `AliasingMode::TreeBorrowsV3`
    /// (keyed by `extract::types::std_adt_key`). Every `!Freeze` type
    /// contains one, since `UnsafeCell` is the only type that opts out of
    /// `Freeze`.
    pub fn is_tb_unsafe_cell(&self) -> bool {
        self.synthetic.as_deref().is_some_and(|key| key.starts_with(TB_UNSAFE_CELL_KEY_PREFIX))
    }

    pub(super) fn try_new_with(
        id: u32,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
        field_ok: impl Fn(&Ty) -> bool,
    ) -> Result<Self, String> {
        if field_offsets.len() != fields.len() {
            return Err(format!(
                "struct layout has {} offsets for {} fields",
                field_offsets.len(),
                fields.len()
            ));
        }
        let size_u64 = u64::try_from(size).map_err(|_| "struct size overflows u64")?;
        // `Trusted.MirSemantics.structSizeBound` is the same bound.
        let size_bound = TargetLayout::current().obj_size_bound();
        if size_u64 >= size_bound {
            return Err(format!("struct size {size} is not below 2^{}", size_bound.ilog2()));
        }
        let Some(align) = 1u64.checked_shl(align_log2).filter(|a| *a < size_bound) else {
            return Err(format!("struct alignment 2^{align_log2} is unsupported"));
        };
        if !size_u64.is_multiple_of(align) {
            return Err(format!("struct size {size} is not a multiple of its alignment {align}"));
        }
        let mut occupied: Vec<(usize, usize)> = Vec::with_capacity(fields.len());
        for (index, (field, &offset)) in fields.iter().zip(&field_offsets).enumerate() {
            if !field_ok(field) {
                return Err(format!(
                    "struct field {index} of type {field:?} is outside the Profile v2 owned \
                     data fragment"
                ));
            }
            let Some((field_size, field_align_log2)) = field.v2_layout() else {
                return Err(format!("struct field {index} of type {field:?} lacks layout"));
            };
            let eff_align_log2 = field_align_log2.min(align_log2);
            if !offset.is_multiple_of(1usize << eff_align_log2) {
                return Err(format!("struct field {index} offset {offset} is misaligned"));
            }
            let end = offset
                .checked_add(field_size)
                .filter(|end| *end <= size)
                .ok_or_else(|| format!("struct field {index} exceeds the struct size {size}"))?;
            if field_size != 0 {
                if occupied.iter().any(|&(s, e)| offset < e && s < end) {
                    return Err(format!("struct field {index} overlaps another field"));
                }
                occupied.push((offset, end));
            }
        }
        Ok(Self {
            layout: StructLayout { id, size, align_log2, field_offsets },
            fields,
            synthetic: None,
            instance_def: None,
        })
    }

    /// A synthetic (non-local) struct lowered to `MirTy.struct_`, keyed by the
    /// canonical pre-hash identity string `key` (via [`synthetic_struct_id`]).
    /// Such a struct is not a crate-local nominal definition, so the
    /// crate-local struct collision check skips it ([`Ty::collect_struct_ids`])
    /// and [`check_synthetic_struct_ids`] checks it instead.
    pub fn try_new_synthetic(
        key: String,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if key.is_empty() {
            return Err("synthetic struct key must be non-empty".into());
        }
        let id = synthetic_struct_id(&key);
        // A `Rev` holds a `Range` or a `RangeInclusive` over any integer type.
        // The fields of a `RangeInclusive` are private to it.
        let sty = if key.starts_with("anneal:rev:") && fields.len() == 1 {
            let is_range = |ty: &Ty| ty.range_index().is_some();
            Self::try_new_with(id, size, align_log2, field_offsets, fields, is_range)?
        } else {
            Self::try_new(id, size, align_log2, field_offsets, fields)?
        };
        Ok(Self { synthetic: Some(key), ..sty })
    }

    /// A synthetic struct representing a concrete instantiation of a generic
    /// crate-local struct, a transparent sysroot wrapper (such as
    /// `core::mem::ManuallyDrop<T>`), the captured variables of a closure, or
    /// a library iterator or adapter, whose fields may be owned data, borrowed
    /// references / raw pointers ([`Ty::is_ptr_or_ref_struct_field_v2`]), or
    /// reference data ([`Ty::is_ref_data_v2`]), keyed by its canonical pre-hash
    /// identity string `key` (via [`synthetic_struct_id`]).
    /// [`Ty::is_supported_v2_local`] admits the struct only when it is purely
    /// owned data or satisfies [`Ty::is_ptr_or_ref_struct_v2`], and
    /// `validate_local_tys_with_exemptions` enforces the Profile v2 no-mix
    /// rule across its fields.
    pub fn try_new_synthetic_ptr_or_ref(
        key: String,
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if key.is_empty() {
            return Err("synthetic struct key must be non-empty".into());
        }
        let id = synthetic_struct_id(&key);
        // A position has a nested shared slice. Only the checked
        // seek closure can hold this loan across a cursor update.
        let sty = if key.starts_with("anneal:closure:v1:") && Ty::seek_fields(&fields) {
            Self::try_new_with(id, size, align_log2, field_offsets, fields, |f| {
                matches!(f, Ty::Ref { .. })
            })?
        } else {
            Self::try_new_ptr_or_ref(id, size, align_log2, field_offsets, fields)?
        };
        Ok(Self { synthetic: Some(key), ..sty })
    }

    /// A tuple lowered to a struct: `fields` in source order (so `.k`
    /// projections and drop order are unchanged) at `rustc`'s field offsets,
    /// keyed by [`tuple_struct_key`], which depends only on the layout and
    /// the translated field types as capture serializes them. Such a struct
    /// is synthetic, so the crate-local struct collision check skips it
    /// ([`Ty::collect_struct_ids`]) and [`check_synthetic_struct_ids`] checks
    /// it instead.
    pub fn try_new_tuple(
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        let key = tuple_struct_key(size, align_log2, &field_offsets, &fields)?;
        Self::try_new_synthetic(key, size, align_log2, field_offsets, fields)
    }

    /// Tuples containing borrowed byte slices also need their actual
    /// offsets when they occur in a collection or an enum payload.
    pub(crate) fn try_new_byte_tuple_tb(
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if !Ty::byte_tuple_tb(&fields) {
            return Err("expected a byte tuple".into());
        }
        let key = tuple_struct_key(size, align_log2, &field_offsets, &fields)?;
        Self::try_new_synthetic_ptr_or_ref_tb(key, size, align_log2, field_offsets, fields)
    }

    /// Profile v2 gives stored pairs a separate id range. Their loan
    /// and framing rules must never apply to a plain record or to a
    /// Tree Borrows tuple with the same field types.
    pub(crate) fn try_new_stored_byte_pair(
        size: usize,
        align_log2: u32,
        field_offsets: Vec<usize>,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if size != 32
            || align_log2 != 3
            || !matches!(field_offsets.as_slice(), [0, 16] | [16, 0])
            || fields.len() != 2
            || !fields.iter().all(Ty::is_shared_bytes)
        {
            return Err("expected two shared byte slices with the target layout".into());
        }
        let tuple = tuple_struct_key(size, align_log2, &field_offsets, &fields)?;
        Self::try_new_synthetic_ptr_or_ref_tb(
            format!("anneal:byte-pair:v1:{tuple}"),
            size,
            align_log2,
            field_offsets,
            fields,
        )
    }

    /// Mark this synthetic struct as an instantiation of the generic
    /// crate-local struct definition keyed by `def`.
    pub fn with_instance_def(self, def: u32) -> Result<Self, String> {
        if !self.is_synthetic() || self.instance_def.is_some() {
            return Err("only a synthetic struct can instantiate a generic definition".into());
        }
        Ok(Self { instance_def: Some(def), ..self })
    }

    /// Whether this is a synthetic (non-local) struct (such as a tuple or
    /// monomorphized sysroot struct lowered to `MirTy.struct_`).
    pub fn is_synthetic(&self) -> bool {
        self.synthetic.is_some()
    }

    /// Whether capture lowered this struct from the sysroot type
    /// `core::ops::range::{name}<_>`. The key holds the type's path
    /// (`std_adt_key`), so no crate-local or tuple struct with the same fields
    /// passes.
    fn is_core_range(&self, name: &str) -> bool {
        self.synthetic
            .as_deref()
            .and_then(|key| key.strip_prefix("anneal:adt:v1:core::ops::range::"))
            .and_then(|path| path.strip_prefix(name))
            .is_some_and(|args| args.starts_with('<'))
    }

    pub fn layout(&self) -> &StructLayout {
        &self.layout
    }

    pub fn fields(&self) -> &[Ty] {
        &self.fields
    }

    /// Whether this struct is a single-field transparent wrapper around
    /// `inner` (one field at byte offset `0` whose modeled size and alignment
    /// equal the struct's), matching
    /// `Trusted.MirSemantics.isTransparentWrapperStructV2`.
    pub fn is_transparent_wrapper_of(&self, inner: &Ty) -> bool {
        let Some((inner_size, inner_align_log2)) = inner.v2_layout() else {
            return false;
        };
        self.layout.field_offsets.as_slice() == [0]
            && matches!(self.fields.as_slice(), [field] if field == inner)
            && self.layout.size == inner_size
            && self.layout.align_log2 == inner_align_log2
    }
}

/// Per-range freeze interval relative to a reborrowed pointee base `[0, size)`,
/// mirroring `Trusted.MirSemantics.MiriFreezeSpan` (`TreeBorrows.lean`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct TbFreezeSpan {
    pub offset: usize,
    pub size: usize,
    pub frozen: bool,
}

/// Per-local Tree Borrows pointee type facts
/// (`Trusted.MirSemantics.MiriTypeFacts`), extracted under
/// `AliasingMode::TreeBorrowsV3` via Miri's `visit_freeze_sensitive` algorithm
/// for `!Freeze` (`UnsafeCell` / `Cell`) pointees.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct TbLocalFacts {
    pub is_freeze: bool,
    pub is_unpin: bool,
    pub is_unsafe_unpin: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub freeze_spans: Vec<TbFreezeSpan>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_dyn_trait: bool,
    /// Whether every value of the type has an `UnsafeCell` with at least one
    /// byte (`Trusted.MirAst.MiriTypeFacts.hasCell`).
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub has_cell: bool,
}

impl TbLocalFacts {
    pub fn is_default(&self) -> bool {
        self.is_freeze
            && self.is_unpin
            && self.is_unsafe_unpin
            && self.freeze_spans.is_empty()
            && !self.is_dyn_trait
            && !self.has_cell
    }
}

/// Validated pointer-free union type matching `Trusted.MirAst.MirTy.union_`.
///
/// Private fields enforce the layout invariants mirrored in
/// `Trusted.MirSemantics.layoutOfArrayV2` and `unionFieldSpansOkV2`: at least
/// one field, every field in the pointer-free Profile v2 data fragment
/// ([`Ty::is_supported_v2_data`]), all field offsets `0`, every field's size
/// and alignment within the union's, alignment at most `2^29`, and size a
/// multiple of alignment below the target's object size bound.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct UnionTy {
    pub(super) layout: StructLayout,
    #[serde(serialize_with = "serialize_ty_slice")]
    pub(super) fields: Vec<Ty>,
    #[serde(skip)]
    pub(super) synthetic: Option<String>,
    #[serde(skip)]
    pub(super) instance_def: Option<u32>,
}

impl UnionTy {
    pub fn try_new(id: u32, size: usize, align_log2: u32, fields: Vec<Ty>) -> Result<Self, String> {
        if fields.is_empty() {
            return Err("zero-field union is unsupported".into());
        }
        let size_u64 = u64::try_from(size).map_err(|_| "union size overflows u64")?;
        let size_bound = TargetLayout::current().obj_size_bound();
        if size_u64 >= size_bound {
            return Err(format!("union size {size} is not below 2^{}", size_bound.ilog2()));
        }
        if align_log2 > 29 {
            return Err(format!("union alignment 2^{align_log2} exceeds Align::MAX (2^29)"));
        }
        let Some(align) = 1u64.checked_shl(align_log2).filter(|a| *a < size_bound) else {
            return Err(format!("union alignment 2^{align_log2} is unsupported"));
        };
        if !size_u64.is_multiple_of(align) {
            return Err(format!("union size {size} is not a multiple of its alignment {align}"));
        }
        for (idx, field) in fields.iter().enumerate() {
            if !field.is_supported_v2_data() {
                return Err(format!(
                    "union field {idx} of type {field:?} is outside the Profile v2 data fragment"
                ));
            }
            let Some((field_size, field_align_log2)) = field.v2_layout() else {
                return Err(format!("union field {idx} of type {field:?} lacks layout"));
            };
            if field_align_log2 > align_log2 {
                return Err(format!("union field {idx} alignment exceeds the union alignment"));
            }
            if field_size > size {
                return Err(format!(
                    "union field {idx} (size {field_size}) exceeds the union size {size}"
                ));
            }
        }
        Ok(Self {
            layout: StructLayout { id, size, align_log2, field_offsets: vec![0; fields.len()] },
            fields,
            synthetic: None,
            instance_def: None,
        })
    }

    pub fn try_new_synthetic(
        key: String,
        size: usize,
        align_log2: u32,
        fields: Vec<Ty>,
    ) -> Result<Self, String> {
        if key.is_empty() {
            return Err("synthetic union key must be non-empty".into());
        }
        let id = synthetic_struct_id(&key);
        let uty = Self::try_new(id, size, align_log2, fields)?;
        Ok(Self { synthetic: Some(key), ..uty })
    }

    pub fn with_instance_def(self, def: u32) -> Result<Self, String> {
        if !self.is_synthetic() || self.instance_def.is_some() {
            return Err("only a synthetic union can instantiate a generic definition".into());
        }
        Ok(Self { instance_def: Some(def), ..self })
    }

    pub fn layout(&self) -> &StructLayout {
        &self.layout
    }

    pub fn fields(&self) -> &[Ty] {
        &self.fields
    }

    pub fn is_synthetic(&self) -> bool {
        self.synthetic.is_some()
    }

    /// Whether this union is the pointer-free lowering of
    /// `core::mem::MaybeUninit<inner>` (`#[repr(transparent)] pub union
    /// MaybeUninit<T> { uninit: (), value: ManuallyDrop<T> }`,
    /// `library/core/src/mem/maybe_uninit.rs:351-358`, `rust-lang/rust`
    /// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), matching
    /// `Trusted.MirSemantics.isMaybeUninitTyV2`: fields `[(), ManuallyDrop<T>]`
    /// with the second a transparent wrapper of `inner`, `inner` sized,
    /// inhabited, and free of `UnsafeCell`/atomics, the union in the Profile
    /// v2 data fragment, and the union's size and alignment equal to
    /// `inner`'s.
    pub fn is_maybe_uninit_of(&self, inner: &Ty) -> bool {
        let [Ty::Unit, Ty::Struct(md)] = self.fields.as_slice() else {
            return false;
        };
        md.is_transparent_wrapper_of(inner)
            && inner.is_sized()
            && inner.is_inhabited_v2()
            && !inner.contains_unsafe_cell_or_atomic()
            && Ty::Union(self.clone()).is_supported_v2_data()
            && inner.v2_layout() == Some((self.layout.size, self.layout.align_log2))
    }
}

/// Refuse a key shared by two different synthetic unions (generic crate-local
/// union instantiations), or by a synthetic union and any reserved local
/// definition or synthetic struct id.
pub fn check_synthetic_union_ids<'a>(
    synthetics: impl IntoIterator<Item = &'a UnionTy>,
    reserved: &BTreeSet<u32>,
) -> Result<(), String> {
    let mut seen: BTreeMap<u32, &UnionTy> = BTreeMap::new();
    for uty in synthetics {
        let id = uty.layout().id();
        if !uty.is_synthetic() {
            return Err(format!("non-synthetic union passed to synthetic identity check: id {id}"));
        }
        if reserved.contains(&id) {
            return Err(format!(
                "synthetic union identity collision: a synthetic union and another definition \
                 share id {id}"
            ));
        }
        match seen.get(&id) {
            Some(prev) if *prev != uty => {
                return Err(format!(
                    "synthetic union identity collision: two synthetic union types share id {id}"
                ));
            }
            _ => {
                seen.insert(id, uty);
            }
        }
    }
    Ok(())
}

/// Derive a 32-bit layout id from a canonical pre-hash key string.
pub fn synthetic_struct_id(key: &str) -> u32 {
    let digest = Sha256::digest(key);
    u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]])
}

/// Prefix of the synthetic struct key of `core::cell::UnsafeCell<T>`
/// ([`StructTy::is_tb_unsafe_cell`]).
const TB_UNSAFE_CELL_KEY_PREFIX: &str = "anneal:adt:v1:core::cell::UnsafeCell<";

/// Canonical pre-hash key for a tuple lowered to a struct: the JSON encoding
/// of the layout and translated field types as capture serializes them
/// (including fields the Lean term omits, such as an enum's `local` flag),
/// with the `anneal:tuple:v1:` prefix, so the same tuple type always gets the
/// same key and two tuples share a key only if their encodings are equal (or
/// the truncated digests collide, which [`check_synthetic_struct_ids`]
/// refuses).
pub(super) fn tuple_struct_key(
    size: usize,
    align_log2: u32,
    field_offsets: &[usize],
    fields: &[Ty],
) -> Result<String, String> {
    let encoded = serde_json::to_string(&(size, align_log2, field_offsets, fields))
        .map_err(|err| format!("cannot encode tuple layout: {err}"))?;
    Ok(format!("anneal:tuple:v1:{encoded}"))
}

/// Refuse a key shared by two different synthetic structs (whether tuples or
/// monomorphized sysroot structs), or by a synthetic struct and a crate-local
/// struct or enum definition, so every struct key that enters the program still
/// names one type.
pub fn check_synthetic_struct_ids<'a>(
    synthetics: impl IntoIterator<Item = &'a StructTy>,
    local_struct_ids: &BTreeSet<u32>,
    local_enum_ids: &BTreeSet<u32>,
) -> Result<(), String> {
    let mut seen: BTreeMap<u32, &StructTy> = BTreeMap::new();
    for sty in synthetics {
        let id = sty.layout().id();
        if !sty.is_synthetic() {
            return Err(format!(
                "non-synthetic struct passed to synthetic identity check: id {id}"
            ));
        }
        if local_struct_ids.contains(&id) || local_enum_ids.contains(&id) {
            return Err(format!(
                "synthetic struct identity collision: a synthetic struct and a local definition \
                 share id {id}"
            ));
        }
        match seen.get(&id) {
            Some(prev) if *prev != sty => {
                return Err(format!(
                    "synthetic struct identity collision: two synthetic struct types share id {id}"
                ));
            }
            _ => {
                seen.insert(id, sty);
            }
        }
    }
    Ok(())
}

/// An enum type whose `id` is not a crate-local nominal definition key:
/// either a generic crate-local fieldless enum instantiation
/// ([`EnumTy::with_instance_key`]) or a generic/sysroot payload enum
/// ([`AdtEnumTy`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeyedEnum {
    Fieldless(EnumTy),
    Payload(AdtEnumTy),
}

impl KeyedEnum {
    pub fn id(&self) -> u32 {
        match self {
            Self::Fieldless(ety) => ety.id(),
            Self::Payload(aty) => aty.layout().id(),
        }
    }

    fn is_instance(&self) -> bool {
        match self {
            Self::Fieldless(ety) => ety.instance.is_some(),
            Self::Payload(aty) => aty.instance.is_some(),
        }
    }
}

/// Refuse an id of a generic crate-local enum instantiation (fieldless or
/// payload) that is `reserved` (a crate-local struct or enum definition key,
/// or a synthetic struct id) or that another, different enum in `keyed` shares
/// (the instantiations and sysroot payload enums that
/// [`Ty::collect_keyed_enums`] gathers), so every instantiation id that enters
/// the program names one type.
pub fn check_enum_instance_ids<'a>(
    keyed: impl IntoIterator<Item = &'a KeyedEnum>,
    reserved: &BTreeSet<u32>,
) -> Result<(), String> {
    let mut seen: BTreeMap<u32, &KeyedEnum> = BTreeMap::new();
    for aty in keyed {
        let id = aty.id();
        let prev = seen.insert(id, aty);
        if !aty.is_instance() && prev.is_none_or(|p| !p.is_instance()) {
            continue;
        }
        if reserved.contains(&id) || prev.is_some_and(|p| p != aty) {
            return Err(format!(
                "enum instantiation identity collision: id {id} names another type"
            ));
        }
    }
    Ok(())
}

/// Tag encoding of a payload enum, matching `Trusted.MirAst.AdtTagEncoding`
/// and `rustc_abi::TagEncoding` (plus `Variants::Empty` as `Empty` and
/// `Variants::Single` as `Single`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1964-L2000
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum AdtTagEncoding {
    Empty,
    Single,
    Direct,
    Niche {
        untagged: u32,
        first: u32,
        last: u32,
        #[serde(serialize_with = "serialize_u128_decimal")]
        start: u128,
    },
}

/// Validated layout of a payload enum, matching `Trusted.MirAst.AdtEnumLayout`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AdtEnumLayout {
    id: u32,
    size: usize,
    align_log2: u32,
    discr: IntTy,
    #[serde(serialize_with = "serialize_u128_slice_decimal")]
    discriminants: Vec<u128>,
    tag_offset: usize,
    tag: IntTy,
    #[serde(serialize_with = "serialize_u128_decimal")]
    tag_valid_start: u128,
    #[serde(serialize_with = "serialize_u128_decimal")]
    tag_valid_end: u128,
    pub(super) encoding: AdtTagEncoding,
}

impl AdtEnumLayout {
    pub fn id(&self) -> u32 {
        self.id
    }
    pub fn size(&self) -> usize {
        self.size
    }
    pub fn align_log2(&self) -> u32 {
        self.align_log2
    }
    pub fn discr(&self) -> IntTy {
        self.discr
    }
    pub fn discriminants(&self) -> &[u128] {
        &self.discriminants
    }
    pub fn tag_offset(&self) -> usize {
        self.tag_offset
    }
    pub fn tag(&self) -> IntTy {
        self.tag
    }
    pub fn tag_valid_range(&self) -> (u128, u128) {
        (self.tag_valid_start, self.tag_valid_end)
    }
    pub fn encoding(&self) -> AdtTagEncoding {
        self.encoding
    }

    /// The tag's byte span `(offset, size)`, empty for `Empty` and `Single`
    /// (`Trusted.MirSemantics.adtTagSpanV2`).
    pub(super) fn tag_span(&self) -> (usize, usize) {
        match self.encoding {
            AdtTagEncoding::Empty | AdtTagEncoding::Single => (self.tag_offset, 0),
            _ => (self.tag_offset, self.tag.width.bits() as usize / 8),
        }
    }

    /// Whether variant `i` writes a tag
    /// (`Trusted.MirSemantics.adtVariantTaggedV2`).
    pub(super) fn variant_tagged(&self, i: usize) -> bool {
        match self.encoding {
            AdtTagEncoding::Empty | AdtTagEncoding::Single => false,
            AdtTagEncoding::Direct => true,
            AdtTagEncoding::Niche { untagged, .. } => i != untagged as usize,
        }
    }
}

/// Validated payload enum matching `Trusted.MirAst.MirTy.adtEnum`.
///
/// Private fields guarantee that every `AdtEnumTy` passes
/// [`AdtEnumTy::try_new`], which mirrors `Trusted.MirSemantics.adtEnumHeadWfV2`
/// and `adtVariantsWfV2`: one discriminant per variant; for `Direct`, every
/// discriminant round-trips through the tag; for `Niche`, the discriminants
/// are the variant indices and the niche parameters fit the tag; each variant
/// is a [`Ty::Struct`] with the enum's size and alignment whose fields (already
/// checked by [`StructTy::try_new`]) do not overlap the tag when the variant is
/// tagged.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct AdtEnumTy {
    pub(super) layout: AdtEnumLayout,
    /// Whether this is a crate-local enum, whose `id` is a nominal key checked
    /// for collisions ([`Ty::collect_enum_ids`]); `false` for a sysroot
    /// `Result`/`Option` instantiation.
    pub(super) local: bool,
    #[serde(serialize_with = "serialize_ty_slice")]
    pub(super) variants: Vec<Ty>,
    /// For an instantiation of a generic crate-local enum
    /// ([`AdtEnumTy::with_instance_key`]), its canonical pre-hash key and
    /// the key of its definition; `None` otherwise. Its own id names no
    /// definition, so [`Ty::collect_enum_ids`] records the definition key
    /// instead (catching definitions that share a printed path) and
    /// [`check_enum_instance_ids`] checks the id. The model sees an ordinary
    /// `.adtEnum` either way.
    #[serde(skip)]
    pub(super) instance: Option<(String, u32)>,
}

impl AdtEnumTy {
    #[allow(clippy::too_many_arguments)]
    pub fn try_new(
        id: u32,
        local: bool,
        size: usize,
        align_log2: u32,
        discr: IntTy,
        discriminants: Vec<u128>,
        tag_offset: usize,
        tag: IntTy,
        tag_valid_range: (u128, u128),
        encoding: AdtTagEncoding,
        variants: Vec<Ty>,
    ) -> Result<Self, String> {
        let n = variants.len();
        if (n == 0 && encoding != AdtTagEncoding::Empty) || discriminants.len() != n {
            return Err(format!(
                "payload enum has {n} variants and {} discriminants",
                discriminants.len()
            ));
        }
        if discriminants.iter().any(|&d| d > discr.width.mask()) {
            return Err("payload enum discriminant exceeds its discriminant width".into());
        }
        let unique: BTreeSet<u128> = discriminants.iter().copied().collect();
        if unique.len() != n {
            return Err("duplicate payload enum discriminants are unsupported".into());
        }
        let size_u64 = u64::try_from(size).map_err(|_| "payload enum size overflows u64")?;
        let size_bound = TargetLayout::current().obj_size_bound();
        if size_u64 >= size_bound {
            return Err(format!("payload enum size {size} is not below 2^{}", size_bound.ilog2()));
        }
        let Some(align) = (align_log2 <= 29).then(|| 1u64 << align_log2) else {
            return Err(format!("payload enum alignment 2^{align_log2} is unsupported"));
        };
        if !size_u64.is_multiple_of(align) {
            return Err(format!("payload enum size {size} is not a multiple of {align}"));
        }
        let tag_mask = tag.width.mask();
        let tag_bytes = tag.width.bits() as usize / 8;
        let tag_fits = tag_offset.checked_add(tag_bytes).is_some_and(|end| end <= size)
            && tag_valid_range.0 <= tag_mask
            && tag_valid_range.1 <= tag_mask;
        match encoding {
            // `Variants::Empty` (or a single-variant uninhabited enum): no
            // variant is inhabited (checked below).
            AdtTagEncoding::Empty => {}
            // `Variants::Single { index }` names its one inhabited variant
            // in `tag_valid_range` (`Trusted.MirSemantics.adtEnumHeadWfV2`);
            // every other variant must be uninhabited (checked below).
            AdtTagEncoding::Single => {
                if tag_valid_range.0 != tag_valid_range.1 || tag_valid_range.0 >= n as u128 {
                    return Err("an untagged payload enum must name one inhabited variant".into());
                }
            }
            AdtTagEncoding::Direct => {
                if !tag_fits {
                    return Err("payload enum tag does not fit the enum".into());
                }
                for &d in &discriminants {
                    if tag_bits_to_discr_bits(tag, discr.width, d & tag_mask) != d {
                        return Err("payload enum discriminant does not round-trip through \
                                    its tag"
                            .into());
                    }
                }
            }
            AdtTagEncoding::Niche { untagged, first, last, start } => {
                let (u, f, l) = (untagged as usize, first as usize, last as usize);
                if !tag_fits
                    || u >= n
                    || f > l
                    || l >= n
                    || start > tag_mask
                    || u128::from(last - first) > tag_mask
                {
                    return Err("payload enum niche does not fit its tag or variants".into());
                }
                if discriminants.iter().enumerate().any(|(i, &d)| d != i as u128) {
                    return Err("niche-encoded enum discriminants must be variant indices".into());
                }
            }
        }
        let layout = AdtEnumLayout {
            id,
            size,
            align_log2,
            discr,
            discriminants,
            tag_offset,
            tag,
            tag_valid_start: tag_valid_range.0,
            tag_valid_end: tag_valid_range.1,
            encoding,
        };
        let (tag_off, tag_len) = layout.tag_span();
        for (i, variant) in variants.iter().enumerate() {
            let Ty::Struct(sty) = variant else {
                return Err(format!("payload enum variant {i} is not a struct payload"));
            };
            if sty.layout().size() != size || sty.layout().align_log2() != align_log2 {
                return Err(format!(
                    "payload enum variant {i} payload layout differs from the enum"
                ));
            }
            let variant_inhabited = sty.fields().iter().all(Ty::is_inhabited_v2);
            if !variant_inhabited {
                // `Trusted.MirSemantics.adtVariantWfV2`: an uninhabited variant
                // cannot be `Single`'s selected variant or `Niche`'s untagged
                // variant, and its fields need not be disjoint from the tag.
                if encoding == AdtTagEncoding::Single && i as u128 == tag_valid_range.0 {
                    return Err(format!(
                        "payload enum variant {i} is uninhabited but is the untagged variant"
                    ));
                }
                if matches!(encoding, AdtTagEncoding::Niche { untagged, .. } if i == untagged as usize)
                {
                    return Err(format!(
                        "payload enum variant {i} is uninhabited but is the untagged niche variant"
                    ));
                }
            } else {
                if encoding == AdtTagEncoding::Empty {
                    return Err(format!(
                        "empty-encoded payload enum variant {i} must be uninhabited"
                    ));
                }
                // `Trusted.MirSemantics.adtSingleOtherVariantV2`: an untagged
                // enum's other variants must be uninhabited.
                if encoding == AdtTagEncoding::Single && i as u128 != tag_valid_range.0 {
                    return Err(format!(
                        "payload enum variant {i} is inhabited but not the untagged variant"
                    ));
                }
                if layout.variant_tagged(i) && tag_len != 0 {
                    for (field, &off) in sty.fields().iter().zip(sty.layout().field_offsets()) {
                        let Some((fsize, _)) = field.v2_layout() else {
                            return Err(format!("payload enum variant {i} field lacks layout"));
                        };
                        if fsize != 0 && off < tag_off + tag_len && tag_off < off + fsize {
                            return Err(format!("payload enum variant {i} field overlaps the tag"));
                        }
                    }
                }
            }
        }
        Ok(Self { layout, local, variants, instance: None })
    }

    /// Mark this crate-local enum as the instantiation keyed by `key` of the
    /// definition keyed by `def`. The digest of `key` ([`synthetic_struct_id`])
    /// must be its id, so the emitted id always derives from the whole
    /// instantiation key.
    pub fn with_instance_key(self, key: String, def: u32) -> Result<Self, String> {
        if !self.local || self.instance.is_some() || synthetic_struct_id(&key) != self.layout.id {
            return Err(format!("enum instantiation id does not derive from its key `{key}`"));
        }
        Ok(Self { instance: Some((key, def)), ..self })
    }

    pub fn layout(&self) -> &AdtEnumLayout {
        &self.layout
    }

    pub fn variants(&self) -> &[Ty] {
        &self.variants
    }

    /// The payload struct of variant `i`.
    pub fn variant(&self, i: usize) -> Option<&StructTy> {
        match self.variants.get(i)? {
            Ty::Struct(sty) => Some(sty),
            _ => None,
        }
    }
}

/// Whether `bits` is a Unicode scalar value (`0x0000..=0xD7FF` or
/// `0xE000..=0x10FFFF`), matching the Rust Reference ("A value of type `char`
/// is represented as a 32-bit unsigned word in the 0x0000 to 0xD7FF or 0xE000
/// to 0x10FFFF range. It is immediate [undefined behavior] to create a `char`
/// that falls outside this range.") and `Scalar::to_char`.
/// https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/types/char.md?plain=1#L17-L21
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/value.rs#L353-L359
pub const fn is_unicode_scalar(bits: u128) -> bool {
    bits <= 0x10_FFFF && !(0xD800 <= bits && bits <= 0xDFFF)
}

/// Mutability qualifier matching `Trusted.MirAst.Mutability`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Mutability {
    Shared,
    Mut,
}

impl Mutability {
    pub const fn lean_name(self) -> &'static str {
        match self {
            Self::Shared => "shared",
            Self::Mut => "mut",
        }
    }
}

/// Byte offset of a `Vec` handle's capacity word
/// (`Trusted.MirSemantics.vecCapOffsetV2`).
pub const VEC_CAP_OFFSET: u64 = 0;

/// Check `rustc`'s layout of a `Vec<T>` against the model's handle, which is
/// three pointer-sized words (`Trusted.MirSemantics.layoutOfTyV2`): size,
/// alignment, and the offsets of the capacity, buffer pointer, and length
/// words (`vecCapOffsetV2`, `vecPtrOffsetV2`, and `vecLenOffsetV2`), each of
/// which must be one word (`word_sizes`, in the order capacity, pointer,
/// length). Rust leaves the field order unspecified, so a compiler that
/// reorders them is refused here rather than modeled with the wrong order.
pub fn check_vec_layout(
    size: u64,
    align_log2: u32,
    cap: u64,
    ptr: u64,
    len: u64,
    word_sizes: [u64; 3],
) -> Result<(), String> {
    let target = TargetLayout::current();
    let word = target.pointer_bytes() as u64;
    let expected = (3 * word, target.pointer_align_log2, VEC_CAP_OFFSET, word, 2 * word);
    if (size, align_log2, cap, ptr, len) != expected || word_sizes != [word; 3] {
        return Err(format!(
            "rustc's Vec layout (size {size}, align 2^{align_log2}, cap@{cap}, ptr@{ptr}, \
             len@{len}, word sizes {word_sizes:?}) disagrees with the model's {expected:?}"
        ));
    }
    Ok(())
}

/// `rustc`'s niche value for `Option<Vec<T>>::None` in `RawVecInner.cap`
/// (`UsizeNoHighBit`, valid range `0..=isize::MAX`; `Niche::reserve` assigns
/// the target's `usize::MAX`, matching `Trusted.MirSemantics.vecNoneNicheV2`).
pub fn vec_none_niche() -> u128 {
    IntWidth::Isize.mask()
}

/// Kind of reference or owned heap handle whose `Option<H>` uses a niche layout
/// in Profile v2 (`Trusted.MirSemantics.{Layout,Bytes,Step}`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptionHandleNicheKind {
    /// `Option<&T>`, `Option<&[T]>`, or `Option<&str>`, shared or mutable: null
    /// data pointer niche (`niche_start == 0`) at byte offset `0`.
    Ref,
    /// `Option<Box<T>>` or `Option<Box<[T]>>`: null pointer niche
    /// (`niche_start == 0`) at byte offset `0`.
    Box,
    /// `Option<Vec<T>>`: `RawVecInner.cap : UsizeNoHighBit` niche
    /// (`niche_start == vec_none_niche()`) at `VEC_CAP_OFFSET` (`0`).
    Vec,
}

/// Cross-check `rustc`'s niche-encoded `Option<&T>`, `Option<Box<...>>`, or
/// `Option<Vec<T>>` layout against the Profile v2 model
/// (`Trusted.MirSemantics.{Layout,Bytes,Step}`): `Some` (`variant 1`) is
/// untagged, `None` (`variant 0`) is the sole niche variant, the niche tag is
/// one pointer-sized word at byte offset `0` (`VEC_CAP_OFFSET` for `Vec`) with
/// `niche_start == 0` for `Ref` and `Box` and `niche_start == vec_none_niche()`
/// for `Vec`, and the `Some` payload starts at byte offset `0`
/// (`optionSomeOffsetV2`).
#[allow(clippy::too_many_arguments)]
pub fn check_niche_option_handle_layout(
    kind: OptionHandleNicheKind,
    tag_bytes: u64,
    tag_offset: u64,
    untagged_variant: usize,
    niche_variants: (usize, usize),
    niche_start: u128,
    some_payload_offset: Option<u64>,
) -> Result<(), String> {
    let expected_tag_offset = match kind {
        OptionHandleNicheKind::Ref | OptionHandleNicheKind::Box => 0,
        OptionHandleNicheKind::Vec => VEC_CAP_OFFSET,
    };
    if untagged_variant != 1 || niche_variants != (0, 0) {
        return Err(format!(
            "Option<{kind:?}> niche variants (untagged={untagged_variant}, \
             niche={niche_variants:?}) disagree with modeled (None=0 niche, Some=1 untagged)"
        ));
    }
    let word = TargetLayout::current().pointer_bytes() as u64;
    if tag_bytes != word || tag_offset != expected_tag_offset {
        return Err(format!(
            "Option<{kind:?}> niche tag (size={tag_bytes}, offset={tag_offset}) \
             disagrees with modeled (size={word}, offset={expected_tag_offset})"
        ));
    }
    let niche_ok = match kind {
        OptionHandleNicheKind::Ref | OptionHandleNicheKind::Box => niche_start == 0,
        OptionHandleNicheKind::Vec => niche_start == vec_none_niche(),
    };
    if !niche_ok {
        return Err(format!(
            "Option<{kind:?}> niche_start ({niche_start:#x}) disagrees with modeled niche range"
        ));
    }
    if some_payload_offset != Some(0) {
        return Err(format!(
            "Option<{kind:?}> Some payload offset ({some_payload_offset:?}) \
             disagrees with modeled offset 0"
        ));
    }
    Ok(())
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Ty {
    Bool,
    Char,
    Ordering,
    Unit,
    Never,
    Int(IntTy),
    Enum(EnumTy),
    Struct(StructTy),
    Union(UnionTy),
    OverflowPair(IntTy),
    Tuple {
        #[serde(serialize_with = "serialize_ty_slice")]
        fields: Vec<Ty>,
    },
    Ref {
        mutability: Mutability,
        #[serde(serialize_with = "serialize_boxed_ty")]
        pointee: Box<Ty>,
    },
    RawPtr {
        mutability: Mutability,
        #[serde(serialize_with = "serialize_boxed_ty")]
        pointee: Box<Ty>,
    },
    Slice {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    Str,
    Array {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
        len: usize,
    },
    Vec {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    Box {
        #[serde(serialize_with = "serialize_boxed_ty")]
        pointee: Box<Ty>,
    },
    RangeTo {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    RangeFrom {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    Range {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    Option {
        #[serde(serialize_with = "serialize_boxed_ty")]
        elem: Box<Ty>,
    },
    /// A crate-local, non-generic, self-recursive struct
    /// (`Trusted.MirAst.MirTy.recAdt`): the closed term `μ id. defn`, where
    /// `defn` is the struct's own [`Self::Struct`] (with
    /// [`StructLayout::id`] `id`) and each recursive occurrence of the struct
    /// in it is [`Self::RecSelf`] `id`, directly under a `Box` or `Vec`.
    RecAdt {
        id: u32,
        #[serde(serialize_with = "serialize_boxed_ty")]
        defn: Box<Ty>,
    },
    /// The recursive occurrence of the enclosing [`Self::RecAdt`] with the
    /// same `id` (`Trusted.MirAst.MirTy.recSelf`).
    RecSelf {
        id: u32,
    },
    /// `core::num::NonZero<T>` (`Trusted.MirAst.MirTy.nonZero`).
    NonZero(IntTy),
    /// `f32` or `f64` (`Trusted.MirAst.MirTy.float`): an opaque fixed-size
    /// scalar whose value is its raw bit pattern. Only moves, copies, memory
    /// accesses, and constants are admitted for it; float arithmetic,
    /// comparisons, and casts stay refused.
    Float { width: FloatWidth },
    /// Fixed-width packed `#[repr(simd)]` vector (`Trusted.MirAst.MirTy.simd`)
    /// with zero trailing padding (`size = lanes * elem.byte_size()`,
    /// `align = 2^align_log2`), covering `core::arch` vector types (`__m128*`,
    /// `__m256*`, `__m512*`) and `core::simd::Simd<T, N>`.
    Simd {
        elem: SimdElemTy,
        lanes: usize,
        align_log2: u32,
    },
    /// `core::fmt::Formatter<'_>` (`Trusted.MirAst.MirTy.fmtFormatter`): an
    /// opaque layout-less sysroot formatting buffer admitted strictly behind
    /// `&mut` (`&mut Formatter<'_>`). An immediate Option can forward this
    /// reference without exposing any bytes. Owned `Formatter`, `&Formatter`,
    /// raw pointers to `Formatter` and containers of `Formatter` stay refused.
    FmtFormatter,
    /// Opaque `Box<dyn core::error::Error + Send + Sync>`. Preserve the
    /// wide handle for moves. Its concrete type and destructor are unknown.
    OpaqueBoxedError,
    /// Shared reference to the sysroot panic Location. The opaque handle
    /// carries identity only, without access to the source file or line.
    OpaquePanicLocation,
    /// Nominal uninspectable storage passed to or from an assumed stub.
    OpaqueHandle(StructLayout),
    /// Zero-sized function item type (`Trusted.MirAst.MirTy.fnDef`): a nominal
    /// 1-aligned ZST keyed by its canonical instantiated definition path.
    FnDef { id: u32 },
    /// Non-null function pointer type (`Trusted.MirAst.MirTy.fnPtr`): an
    /// opaque non-zero pointer-sized scalar keyed by its canonical signature,
    /// safety, ABI, and variadic flag. Indirect calls and function-pointer
    /// coercions stay refused.
    FnPtr { id: u32 },
    /// A payload enum (`Trusted.MirAst.MirTy.adtEnum`): a crate-local
    /// non-generic enum with a variant that has fields, `Result<T, E>`, or an
    /// `Option<T>` whose payload has no [`Self::Option`] layout.
    AdtEnum(Box<AdtEnumTy>),
    /// An existential trait object type (`Trusted.MirAst.MirTy.dynTrait`).
    DynTrait { trait_id: u32 },
    /// Symbolic vtable metadata pointer (`Trusted.MirAst.MirTy.dynMetadata`).
    DynMetadata { trait_id: u32 },
    /// `core::cell::UnsafeCell<T>` under `--concurrent`
    /// (`Trusted.MirAst.MirTy.unsafeCell`).
    UnsafeCell {
        #[serde(serialize_with = "serialize_boxed_ty")]
        inner: Box<Ty>,
    },
    /// `core::sync::atomic::Atomic<T>` under `--concurrent`
    /// (`Trusted.MirAst.MirTy.atomic`).
    Atomic {
        #[serde(serialize_with = "serialize_boxed_ty")]
        inner: Box<Ty>,
    },
}

impl Ty {
    /// A positive-sized, nominal struct crossing a stub boundary. No field
    /// offsets are exposed. Use the same size and alignment bounds as unions.
    pub fn opaque_handle(id: u32, size: usize, align_log2: u32) -> Result<Self, String> {
        let bytes = u64::try_from(size).map_err(|_| "opaque handle size overflows u64")?;
        if bytes == 0
            || bytes >= TargetLayout::current().obj_size_bound()
            || align_log2 > 29
            || !bytes.is_multiple_of(1u64 << align_log2)
        {
            return Err(format!("unsupported opaque handle size {size}, alignment 2^{align_log2}"));
        }
        Ok(Self::OpaqueHandle(StructLayout { id, size, align_log2, field_offsets: Vec::new() }))
    }

    /// Whether `rustc`'s `WithRetag::Yes` (`pub enum WithRetag { Yes, No }`,
    /// where `Rvalue::Use` "yields the operand unchanged, except for a
    /// potential retag") is an operational no-op for values of this type.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L497-L511
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1365
    ///
    /// In Miri (`Miri/Interpreter/Rvalue.lean` and `ValidityVisitor.lean`),
    /// `WithRetag::Yes` sets `RetagMode::Default` during `copyOp`, which calls
    /// `retagSafePointer` only inside `ValidityVisitor::checkSafe` on safe
    /// pointers (`&T`, `&mut T`, `Box<T>`). For reference-free scalar, `char`,
    /// `Ordering`, unit, never, fieldless-enum, raw-pointer, range, and `(int,
    /// bool)` overflow-pair types, `WithRetag::Yes` and `WithRetag::No` have
    /// identical semantics. Any reference-bearing type returns `false` so
    /// capture never erases active retags (`Rvalue::UseRetag` instead).
    pub fn is_retag_noop(&self) -> bool {
        match self {
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::FmtFormatter
            | Self::OpaquePanicLocation
            | Self::Vec { .. }
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. } => true,
            Self::Option { elem } => elem.is_retag_noop(),
            Self::UnsafeCell { inner } => inner.is_retag_noop(),
            Self::Atomic { .. } => true,
            Self::Ref { .. }
            | Self::Box { .. }
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_) => false,
            // A recursive struct owns a `Box` or `Vec` of itself; `RecSelf`
            // only occurs under one.
            Self::RecAdt { .. } | Self::RecSelf { .. } => false,
            Self::Array { elem, .. } => elem.is_retag_noop(),
            Self::Tuple { fields } => fields.iter().all(Self::is_retag_noop),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_retag_noop),
            Self::Union(uty) => uty.fields().iter().all(Self::is_retag_noop),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_retag_noop),
        }
    }

    /// Whether values of this type are always statically `Sized`.
    ///
    /// In `rustc_const_eval`'s `eval_statement` (`"PlaceMention(place) => {
    /// let _ = self.eval_place(**place)?; }"`) and `local_to_place` (`"let
    /// layout = self.layout_of_local(frame, local, None)?; let place = if
    /// layout.is_sized() { Place::Local { local, offset: None, locals_addr:
    /// frame.locals_addr() } } else { match frame.locals[local].access()? {
    /// Operand::Immediate(_) => bug!(), Operand::Indirect(mplace) =>
    /// Place::Ptr(*mplace), } };"`, where `layout_of_local` indexes
    /// `&frame.locals[local]` without calling `.access()`), and in
    /// `lean-miri`'s `Miri.Interpreter.localToPlace`, evaluating an unprojected
    /// `PlaceMention` of a `Sized` local returns `Place::Local` without reading
    /// memory or checking liveness (an exact operational no-op), whereas an
    /// unsized local accesses its local operand and checks liveness. Unsized
    /// [`Ty`] variants ([`Self::Slice`] and [`Self::Str`]) return `false` so
    /// capture fails closed rather than rendering `Statement::PlaceMention` as
    /// `StatementKind.nop`.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/step.rs#L117-L119
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/place.rs#L519-L536
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/stack.rs#L610-L631
    pub fn is_sized(&self) -> bool {
        match self {
            Self::OpaqueBoxedError | Self::OpaquePanicLocation | Self::OpaqueHandle(_) => true,
            Self::Slice { .. } | Self::Str | Self::DynTrait { .. } | Self::FmtFormatter => false,
            Self::Array { elem, .. } => elem.is_sized(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.is_sized(),
            Self::Tuple { fields } => fields.iter().all(Self::is_sized),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_sized),
            Self::Union(uty) => uty.fields().iter().all(Self::is_sized),
            Self::RecAdt { .. } | Self::RecSelf { .. } | Self::AdtEnum(_) => true,
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::DynMetadata { .. }
            | Self::Vec { .. }
            | Self::Box { .. }
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. }
            | Self::Option { .. } => true,
        }
    }

    /// Whether this type belongs to the Profile v1 scalar/unit/enum/pair
    /// fragment.
    pub fn is_supported_scalar_or_unit(&self) -> bool {
        matches!(
            self,
            Self::Bool
                | Self::Int(_)
                | Self::Char
                | Self::Ordering
                | Self::Unit
                | Self::Never
                | Self::Enum(_)
                | Self::OverflowPair(_)
        )
    }

    /// Whether this type is an admitted atomic element type (`bool`, primitive
    /// integer, or raw pointer to a sized-no-ref or Profile v2 data pointee;
    /// matching `Trusted.MirSemantics.isAtomicElemTyV2`).
    pub fn is_atomic_elem_v2(&self) -> bool {
        match self {
            Self::Bool | Self::Int(_) => true,
            Self::RawPtr { pointee, .. } => {
                pointee.is_sized_no_ref() || pointee.is_supported_v2_data()
            }
            _ => false,
        }
    }

    /// Whether this type is a provenance-free atomic scalar element (`bool` or
    /// primitive integer; matching
    /// `Trusted.MirSemantics.isAtomicDataElemTyV2`).
    pub fn is_atomic_data_elem_v2(&self) -> bool {
        matches!(self, Self::Bool | Self::Int(_))
    }

    /// Whether this type matches the `core::sync::atomic::Ordering` fieldless
    /// enum (`discriminants == [0, 1, 2, 3, 4]`, mirroring
    /// `Trusted.MirSemantics.decodeAtomicOrdV2`).
    pub fn is_atomic_ordering_enum(&self) -> bool {
        matches!(self, Self::Enum(ety) if ety.discriminants() == [0, 1, 2, 3, 4])
    }

    /// The type of the field at the path `path`, of field indices into this
    /// struct and the structs in it (`Trusted.MirSemantics.sortKeyRankV2`).
    pub(super) fn struct_field_at(&self, path: &[usize]) -> Option<&Ty> {
        path.iter().try_fold(self, |ty, &index| match ty {
            Self::Struct(sty) if ty.slice_iterator_fields().is_none() => sty.fields().get(index),
            _ => None,
        })
    }

    /// The logical fields of the private state of an iterator
    /// (`Trusted.MirSemantics.isIteratorStateV2`). It need not iterate over a
    /// slice.
    pub(crate) fn slice_iterator_fields(&self) -> Option<&[Ty]> {
        match self {
            Self::Struct(s) if s.is_slice_iterator() => Some(s.fields()),
            _ => None,
        }
    }

    /// [`Self::slice_iterator_fields`] of an iterator over a slice
    /// (`Trusted.MirSemantics.isSliceIteratorState`). The first field is the
    /// slice that is left.
    pub(crate) fn slice_cursor_fields(&self) -> Option<&[Ty]> {
        self.slice_iterator_fields().filter(|fields| {
            matches!(fields, [Self::Ref { pointee, .. }, ..]
                if matches!(**pointee, Self::Slice { .. }))
        })
    }

    /// Whether this is an `Enumerate` whose fields the library's own methods
    /// use, `iter` and `count` (`Trusted.MirSemantics.isEnumerateV2`). One over
    /// a slice iterator or a `ChunksExact` has a private state instead.
    pub(crate) fn is_enumerate(&self) -> bool {
        matches!(self, Self::Struct(s) if s.is_enumerate())
    }

    pub(crate) fn is_slice_iterator_local(&self) -> bool {
        self.slice_iterator_fields().is_some()
            || matches!(self, Self::Ref { mutability: Mutability::Mut, pointee }
                if pointee.slice_iterator_fields().is_some())
    }

    /// The item type of an `array::IntoIter` and the length of its array
    /// (`Trusted.MirSemantics.arrayIterItemsV2`).
    pub(crate) fn array_iterator_items(&self) -> Option<(&Ty, usize)> {
        match self.slice_iterator_fields()? {
            [Self::Int(_), Self::Int(_), Self::Array { elem, len }] => Some((elem, *len)),
            _ => None,
        }
    }

    /// The item type of a `vec::IntoIter`
    /// (`Trusted.MirSemantics.vecIterItemV2`).
    pub(crate) fn vec_iterator_item(&self) -> Option<&Ty> {
        match self.slice_iterator_fields()? {
            [Self::Vec { .. }, _, Self::Array { elem, len: 0 }] => Some(elem),
            _ => None,
        }
    }

    /// The item type of a `vec::Drain` (`Trusted.MirSemantics.drainItemV2`).
    pub(crate) fn drain_item(&self) -> Option<&Ty> {
        match self.slice_iterator_fields()? {
            [Self::Ref { mutability: Mutability::Mut, pointee }, _, _, _] => match &**pointee {
                Self::Vec { elem } => Some(elem),
                _ => None,
            },
            _ => None,
        }
    }

    /// The closed Option contracts accept exactly a machine word or
    /// rustc's layout for a pair of words. The latter uses the general
    /// payload enum encoding.
    pub(super) fn index_option_payload(&self) -> Option<&Ty> {
        let word = Self::Int(IntTy { width: IntWidth::Isize, signed: false });
        match self {
            Self::Option { elem } if **elem == word => Some(elem),
            _ => self.adt_option_payload().filter(|elem| {
                matches!(elem, Self::Struct(s) if s.is_synthetic()
                    && s.fields() == [word.clone(), word])
            }),
        }
    }

    /// A nonempty, pointer-free struct for a map or map_or callback.
    /// Keep the pinned Option layout and discriminants on this path.
    pub(super) fn struct_option_payload(&self) -> Option<&Ty> {
        let inner = self.adt_option_payload()?;
        (matches!(inner, Self::Struct(_))
            && super::body::tb_option_data(inner)
            && super::body::tb_option_input(self, inner))
        .then_some(inner)
    }

    /// Keep the two map families separate. Each struct has its own
    /// checked Option representation and field layout.
    pub(super) fn option_map_types<'a>(&'a self, dst: &'a Ty) -> Option<(&'a Ty, &'a Ty)> {
        self.index_option_payload()
            .zip(dst.index_option_payload())
            .or_else(|| self.struct_option_payload().zip(dst.struct_option_payload()))
    }

    /// Item passed to the predicate of the closed Windows<usize> fold.
    pub(super) fn window_item(&self) -> Option<&Ty> {
        let Self::Ref { mutability: Mutability::Mut, pointee } = self else {
            return None;
        };
        let word = IntTy { width: IntWidth::Isize, signed: false };
        match pointee.slice_iterator_fields()? {
            [item @ Self::Ref { mutability: Mutability::Shared, pointee }, Self::NonZero(n)]
                if *n == word
                    && matches!(pointee.as_ref(),
                    Self::Slice { elem } if **elem == Self::Int(word)) =>
            {
                Some(item)
            }
            _ => None,
        }
    }

    pub(super) fn is_empty_env(&self) -> bool {
        matches!(self, Self::Struct(s) if s.fields().is_empty() && self.v2_layout() == Some((0, 0)))
    }

    /// The index type of `RangeInclusive<T>` over a primitive integer `T`.
    pub(super) fn inclusive_range_index(&self) -> Option<&Self> {
        match self {
            Self::Struct(s) if s.is_core_range("RangeInclusive") => match s.fields() {
                [lo @ Self::Int(_), hi, Self::Bool] if lo == hi => Some(lo),
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn is_half_open_usize_range(&self) -> bool {
        matches!(self, Self::Range { elem } if **elem == Self::Int(IntTy { width: IntWidth::Isize, signed: false }))
    }

    /// The index type of `Range<T>` or `RangeInclusive<T>` over a primitive
    /// integer `T` (`Trusted.MirSemantics.rangeIndexTy?`).
    pub(super) fn range_index(&self) -> Option<&Self> {
        match self {
            Self::Range { elem } if self.is_half_open_usize_range() => Some(&**elem),
            Self::Struct(s) if s.is_core_range("Range") => match s.fields() {
                [lo @ Self::Int(_), hi] if lo == hi => Some(lo),
                _ => None,
            },
            _ => self.inclusive_range_index(),
        }
    }

    pub(super) fn is_reverse_usize(&self) -> bool {
        matches!(self, Self::Struct(s)
            if s.synthetic.as_deref().is_some_and(|k| k.starts_with("anneal:rev:"))
                && matches!(s.fields(), [f] if f.is_half_open_usize_range())
                && s.layout().field_offsets == [0] && self.v2_layout() == Some((16, 3)))
    }

    /// The index type of a range or of `Rev` over one
    /// (`Trusted.MirSemantics.rangeIterIndexTy?`).
    pub(super) fn range_iterator_index(&self) -> Option<&Self> {
        match self {
            Self::Struct(s)
                if s.synthetic.as_deref().is_some_and(|k| k.starts_with("anneal:rev:")) =>
            {
                match s.fields() {
                    [inner] => inner.range_index(),
                    _ => None,
                }
            }
            _ => self.range_index(),
        }
    }

    /// Whether this type belongs to the Profile v2 fixed-size data fragment
    /// (`Trusted.MirSemantics.isSupportedV2DataTy`): scalars, units, C-like
    /// and payload enums (`AdtEnum`), fixed arrays `[T; N]`, and admitted
    /// crate-local structs, all without embedded refs, ptrs, or overflow pairs.
    pub fn is_supported_v2_data(&self) -> bool {
        match self {
            Self::Array { elem, .. } => elem.is_supported_v2_data(),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_supported_v2_data),
            Self::UnsafeCell { inner } => inner.is_supported_v2_data(),
            Self::Atomic { inner } => inner.is_atomic_data_elem_v2(),
            Self::OverflowPair(_) => false,
            // `isSupportedV2DataTy` also refuses unions with a field holding a
            // function pointer (`tyListHasFnPtrV2`).
            Self::Union(uty) => {
                !uty.fields().is_empty()
                    && uty.fields().iter().all(Self::is_supported_v2_data)
                    && !uty.fields().iter().any(Self::has_fn_ptr_v2)
            }
            Self::NonZero(_) | Self::Float { .. } | Self::FnDef { .. } | Self::FnPtr { .. } => true,
            Self::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_supported_v2_data),
            _ => self.is_supported_scalar_or_unit(),
        }
    }

    /// Whether this type holds a function pointer by value (matching
    /// `Trusted.MirSemantics.tyHasFnPtrV2`).
    pub fn has_fn_ptr_v2(&self) -> bool {
        match self {
            Self::FnPtr { .. } => true,
            Self::Array { elem, .. } | Self::Option { elem } => elem.has_fn_ptr_v2(),
            Self::RecAdt { defn, .. } => defn.has_fn_ptr_v2(),
            Self::UnsafeCell { inner } => inner.has_fn_ptr_v2(),
            Self::Tuple { fields } => fields.iter().any(Self::has_fn_ptr_v2),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_fn_ptr_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::has_fn_ptr_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_fn_ptr_v2),
            _ => false,
        }
    }

    /// Whether this type contains an `UnsafeCell` or atomic by value or
    /// through an owned handle (matching
    /// `Trusted.MirSemantics.tyContainsUnsafeCellOrAtomic`). A range of cells
    /// also counts, as in `Trusted.MirSemantics.tyHoldsCellV2`, but no body has
    /// one. Each type has its name here, so a new one needs a decision.
    pub fn contains_unsafe_cell_or_atomic(&self) -> bool {
        match self {
            Self::UnsafeCell { .. } | Self::Atomic { .. } => true,
            Self::Tuple { fields } => fields.iter().any(Self::contains_unsafe_cell_or_atomic),
            Self::Struct(sty) => sty.fields().iter().any(Self::contains_unsafe_cell_or_atomic),
            Self::Union(uty) => uty.fields().iter().any(Self::contains_unsafe_cell_or_atomic),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::contains_unsafe_cell_or_atomic),
            Self::Array { elem, .. }
            | Self::Slice { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::Vec { elem } => elem.contains_unsafe_cell_or_atomic(),
            Self::Box { pointee } => pointee.contains_unsafe_cell_or_atomic(),
            Self::RecAdt { defn, .. } => defn.contains_unsafe_cell_or_atomic(),
            Self::Bool
            | Self::Int(_)
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Enum(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::OverflowPair(_)
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::RecSelf { .. }
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. } => false,
        }
    }

    /// Whether this type belongs to the Profile v2 structural `PartialEq`
    /// fragment (`Trusted.MirSemantics.isArrayEqElemSupported`): primitives,
    /// `Ordering`, `()`, and nested fixed-size arrays thereof, excluding enums
    /// and structs whose `PartialEq` impl may be non-structural.
    pub fn is_array_eq_elem_supported(&self) -> bool {
        match self {
            Self::Bool | Self::Int(_) | Self::Char | Self::Ordering | Self::Unit => true,
            Self::Array { elem, .. } => elem.is_array_eq_elem_supported(),
            Self::Never
            | Self::Enum(_)
            | Self::Struct(_)
            | Self::Union(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::OverflowPair(_)
            | Self::Tuple { .. }
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. }
            | Self::Option { .. }
            | Self::Vec { .. }
            | Self::Box { .. }
            | Self::RecAdt { .. }
            | Self::RecSelf { .. }
            | Self::AdtEnum(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::UnsafeCell { .. }
            | Self::Atomic { .. } => false,
        }
    }

    /// Layout `(size_bytes, align_log2)` matching
    /// `Trusted.MirSemantics.layoutOfTyV2`. An `Option<&T>` has one only in the
    /// default mode ([`Self::is_option_ref_payload_v2`]).
    pub fn v2_layout(&self) -> Option<(usize, u32)> {
        let target = TargetLayout::current();
        // A thin pointer, a wide pointer, and a `Vec` handle are one, two, and
        // three words.
        let words = |n: usize| (n * target.pointer_bytes(), target.pointer_align_log2);
        match self {
            Self::OpaqueBoxedError => Some(words(2)),
            Self::OpaquePanicLocation => Some(words(1)),
            Self::OpaqueHandle(l) => Some((l.size(), l.align_log2())),
            Self::Bool | Self::Ordering => Some((1, 0)),
            Self::Int(ity) | Self::NonZero(ity) => {
                Some(((ity.width.bits() / 8) as usize, target.int_align_log2(ity.width)))
            }
            Self::Float { width } => {
                Self::Int(IntTy { width: width.bits_width(), signed: false }).v2_layout()
            }
            Self::FnDef { .. } => Some((0, 0)),
            Self::FnPtr { .. } => Some(words(1)),
            Self::Simd { elem, lanes, align_log2 } => {
                if simd_admitted(*elem, *lanes, *align_log2) {
                    Some((lanes * elem.byte_size(), *align_log2))
                } else {
                    None
                }
            }
            Self::Char => Some((4, target.i32_align_log2)),
            Self::Unit | Self::Never => Some((0, 0)),
            Self::Enum(ety) => match ety.tag_repr() {
                EnumTagRepr::ZeroSized => Some((0, 0)),
                EnumTagRepr::Scalar(tag) => Self::Int(tag).v2_layout(),
            },
            Self::OverflowPair(ity) => {
                // The flag follows the integer, and padding fills the rest of
                // one alignment unit.
                let (w_bytes, align_log2) = Self::Int(*ity).v2_layout()?;
                Some((w_bytes + (1 << align_log2), align_log2))
            }
            Self::Array { elem, len } => {
                let (elem_size, align_log2) = elem.v2_layout()?;
                let size = len.checked_mul(elem_size)?;
                Some((size, align_log2))
            }
            Self::Struct(sty) => Some((sty.layout().size(), sty.layout().align_log2())),
            Self::Union(uty) => Some((uty.layout().size(), uty.layout().align_log2())),
            // `AdtEnumTy::try_new` checked `adtEnumHeadWfV2` and
            // `adtVariantsWfV2`.
            Self::AdtEnum(aty) => Some((aty.layout().size(), aty.layout().align_log2())),
            Self::RecAdt { defn, .. } => defn.v2_layout(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.v2_layout(),
            // An inline recursive occurrence would have infinite layout.
            Self::RecSelf { .. } => None,
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } => {
                Some(if matches!(&**pointee, Self::Slice { .. } | Self::Str | Self::DynTrait { .. }) {
                    words(2)
                } else {
                    words(1)
                })
            }
            Self::DynMetadata { .. } => Some(words(1)),
            Self::Box { pointee } => Some(
                if matches!(&**pointee, Self::Slice { .. } | Self::Str | Self::DynTrait { .. }) {
                    words(2)
                } else {
                    words(1)
                },
            ),
            Self::Vec { .. } => Some(words(3)),
            Self::Range { elem }
                if **elem == Self::Int(IntTy { width: IntWidth::Isize, signed: false }) =>
            {
                Some(words(2))
            }
            Self::RangeTo { elem } | Self::RangeFrom { elem }
                if matches!(
                    &**elem,
                    Self::Int(IntTy { width: IntWidth::Isize, signed: false })
                ) =>
            {
                Some(words(1))
            }
            Self::Option { elem } => match &**elem {
                // `Option<Box<T>>` and `Option<Vec<T>>` are niche-encoded
                // owned handles; other payloads must be sized, reference-free,
                // and option-payload-supported.
                Self::Box { pointee } => Some(
                    if matches!(&**pointee, Self::Slice { .. } | Self::Str | Self::DynTrait { .. })
                    {
                        words(2)
                    } else {
                        words(1)
                    },
                ),
                Self::Vec { .. } => Some(words(3)),
                Self::Bool | Self::Unit => Some((1, 0)),
                // `None` takes the null niche of the data pointer.
                Self::Ref { .. } => {
                    if elem.is_option_ref_payload_v2() {
                        elem.v2_layout()
                    } else {
                        None
                    }
                }
                inner => {
                    if !inner.is_sized_no_ref() || !inner.is_option_payload_supported_v2() {
                        return None;
                    }
                    let (size, align_log2) = inner.v2_layout()?;
                    let tag_bytes = 1usize.checked_shl(align_log2)?;
                    Some((tag_bytes.checked_add(size)?, align_log2))
                }
            },
            Self::Tuple { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::FmtFormatter
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. } => None,
        }
    }

    /// Whether this type is a sized Profile v2 pointee or slice-element type
    /// containing no nested references or raw pointers and having a fixed,
    /// guaranteed ABI layout (matching
    /// `Trusted.MirSemantics.isSizedNoRefV2Ty`).
    ///
    /// Tuples (`OverflowPair` and `Tuple`) and `Range`/`RangeTo`/`RangeFrom`
    /// are `#[repr(Rust)]` and subject to `rustc_abi`'s `univariant` field
    /// reordering (`compiler/rustc_abi/src/layout.rs:1111` at
    /// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), so they remain local-only
    /// (`is_supported_v2_local`) and are refused behind references, pointers,
    /// and slices. `Option<T>` additionally requires
    /// `is_option_payload_supported_v2` so `&Option<Option<u8>>` fails closed.
    /// Structs are admitted as pointees through `is_supported_v2_data`
    /// instead.
    pub fn is_sized_no_ref(&self) -> bool {
        match self {
            Self::Bool
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Enum(_) => true,
            Self::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
            Self::Option { elem } => {
                elem.is_sized_no_ref() && elem.is_option_payload_supported_v2()
            }
            Self::OverflowPair(_)
            | Self::Tuple { .. }
            | Self::Array { .. }
            | Self::Vec { .. }
            | Self::Box { .. }
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. }
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::Struct(_)
            | Self::Union(_)
            | Self::RecAdt { .. }
            | Self::RecSelf { .. }
            | Self::AdtEnum(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::UnsafeCell { .. }
            | Self::Atomic { .. } => false,
        }
    }

    /// Whether `self` is an admitted Profile v2 thin pointee (matching
    /// `Trusted.MirSemantics.isSupportedV2PointeeTy`): the union of
    /// [`Self::is_sized_no_ref`] and [`Self::is_supported_v2_data`].
    pub fn is_supported_v2_pointee(&self) -> bool {
        self.is_sized_no_ref()
            || self.is_supported_v2_data()
            || matches!(self, Self::Atomic { inner } if inner.is_atomic_elem_v2())
    }

    /// Whether `self` is a layout-verified, provenance-free, heap-handle-free
    /// Profile v2 data type admitted for byte-level `CastKind::Transmute`
    /// (matching `Trusted.MirSemantics.isTransmuteDataTyV2`): primitives,
    /// `NonZero`, `f32`/`f64`, `char`, `Ordering`, `()`, `!`, fieldless enums,
    /// addressable `Option` of `bool`/`()`/integers, fixed arrays, structs
    /// (including owned-data tuples lowered to synthetic structs), and payload
    /// enums of plain data. Excludes `OverflowPair`, unlowered `Tuple`,
    /// `Range*`, heap handles (`Box`/`Vec`/`RecAdt`/`RecSelf`), references,
    /// and raw pointers.
    pub fn is_transmute_data_v2(&self) -> bool {
        match self {
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_) => true,
            Self::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
            Self::Option { elem } => elem.is_sized_no_ref() && elem.is_option_payload_supported_v2(),
            Self::Array { elem, .. } => elem.is_transmute_data_v2(),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_transmute_data_v2),
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_transmute_data_v2),
            // Function-pointer-free unions of transmute data, such as
            // `MaybeUninit<T>` of pointer-free `T`, so
            // `[u8; N] <-> [MaybeUninit<u8>; N]` round-trips.
            Self::Union(uty) => {
                self.is_supported_v2_data() && uty.fields().iter().all(Self::is_transmute_data_v2)
            }
            Self::OverflowPair(_)
            | Self::Tuple { .. }
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::Vec { .. }
            | Self::Box { .. }
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. }
            | Self::RecAdt { .. }
            | Self::RecSelf { .. }
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::UnsafeCell { .. }
            | Self::Atomic { .. } => false,
        }
    }

    /// Whether `self` uses `rustc` `TagEncoding::Direct` with fixed layout
    /// inside `Option<self>` (scalars and raw pointers; matching
    /// `Trusted.MirSemantics.isNicheFreeOptionPayloadV2`). Tuples,
    /// `OverflowPair`, and `Range*` are refused due to `#[repr(Rust)]`
    /// field reordering and padding-tag optimizations.
    pub fn is_niche_free_option_payload(&self) -> bool {
        matches!(self, Self::Int(_) | Self::RawPtr { .. })
    }

    /// Payloads with a dedicated representation, including the iterator
    /// pairs in `Trusted.MirSemantics.isOptionPayloadSupportedV2`. A memory
    /// layout also requires `is_sized_no_ref`. Keep the additional
    /// immediate payloads out of layout and iterator checks.
    pub fn is_option_payload_supported_v2(&self) -> bool {
        match self {
            Self::Unit | Self::Bool => true,
            Self::Ref { pointee, .. } => {
                !matches!(&**pointee, Self::Ref { .. } | Self::FmtFormatter)
            }
            // Only the non-addressable pairs yielded by enumerate and
            // zip. Their element types cannot contain references. An
            // enumerated `ChunksExact` yields whole chunks, `(usize, &[T])`.
            Self::Tuple { fields } => match fields.as_slice() {
                [Self::Int(IntTy { width: IntWidth::Isize, signed: false }),
                 Self::Ref { mutability, pointee }] => match &**pointee {
                    Self::Slice { elem } => {
                        *mutability == Mutability::Shared && elem.is_array_eq_elem_supported()
                    }
                    elem => elem.is_array_eq_elem_supported(),
                },
                [Self::Ref { pointee: a, .. }, Self::Ref { pointee: b, .. }] => {
                    a.is_array_eq_elem_supported() && b.is_array_eq_elem_supported()
                }
                [Self::Tuple { fields: pair }, Self::Ref { pointee: c, .. }] => {
                    matches!(pair.as_slice(), [Self::Ref { pointee: a, .. }, Self::Ref { pointee: b, .. }]
                        if a.is_array_eq_elem_supported()
                            && b.is_array_eq_elem_supported()
                            && c.is_array_eq_elem_supported())
                }
                _ => false,
            },
            _ => self.is_niche_free_option_payload(),
        }
    }

    /// Additional payloads that can travel inside a local `Option` without a
    /// memory layout. Capture lowers tuples of owned fields to structs except
    /// for the checked arithmetic pair. Keep requiring that lowering for the
    /// other owned tuples. Mirrors `isImmediateOptionPayloadV2`.
    fn is_immediate_option_payload_v2(&self) -> bool {
        match self {
            Self::OverflowPair(_) | Self::RangeTo { .. } | Self::RangeFrom { .. } => true,
            Self::Ref { mutability: Mutability::Shared, pointee } => {
                matches!(&**pointee, Self::Ref { pointee, .. } if !pointee.is_ref_holder_v2())
            }
            Self::Ref { mutability: Mutability::Mut, pointee } => {
                matches!(&**pointee, Self::FmtFormatter)
            }
            Self::Tuple { fields } => {
                matches!(fields.as_slice(), [Self::Int(_), Self::Bool])
                    || !fields.iter().all(Self::is_owned_data)
            }
            Self::Struct(_) | Self::AdtEnum(_) | Self::Array { .. } | Self::Option { .. } => {
                !self.is_owned_data()
            }
            _ => false,
        }
    }

    /// Mirror `isNestedRefInnerPointeeV2`. Some shared receivers, such as
    /// `&Cow<[u8]>`, are admitted only as locals. Reusing local admission
    /// here would also allow them inside aggregates and reference slots.
    pub(super) fn is_nested_ref_inner_pointee_v2(&self) -> bool {
        match self {
            Self::Range { .. } | Self::Slice { .. } | Self::Ref { .. } | Self::RawPtr { .. } => {
                false
            }
            Self::Vec { .. } | Self::Box { .. } => self.handle_payload_is_owned_data(),
            _ => self.is_supported_v2_pointee() || self.is_owned_data(),
        }
    }

    /// Whether this type may be a field of a payload enum with reference
    /// fields (`Trusted.MirSemantics.isRefEnumFieldTyV2`): a shared `&T` that
    /// is an admitted 1-level local over a sized pointee that is not a
    /// reference or raw pointer (`isNestedRefInnerPointeeV2`), or owned data
    /// that owns no heap buffer.
    pub fn is_ref_enum_field_v2(&self) -> bool {
        match self {
            Self::Ref { mutability: Mutability::Shared, pointee } => {
                pointee.is_nested_ref_inner_pointee_v2()
            }
            _ => self.is_owned_data() && !self.has_heap_handle_v2(),
        }
    }

    /// A borrowed range enum or a payload enum with at least one reference
    /// and only [`Self::is_ref_enum_field_v2`] fields, such as `Result<&T, E>`.
    /// Also allow the byte slice in `ControlFlow<Option<Infallible>, &[u8]>`
    /// produced by `?`. Mirrors `Trusted.MirSemantics.isRefEnumTyV2`.
    pub fn is_ref_enum_v2(&self) -> bool {
        if self.is_borrowed_range_enum()
            || self.adt_control_flow_payloads().is_some_and(|(cont, brk)| {
                cont.is_shared_bytes() && brk.adt_option_payload() == Some(&Self::Never)
            })
        {
            return true;
        }
        let Self::AdtEnum(aty) = self else { return false };
        let fields = |v: &Ty| match v {
            Self::Struct(sty) => Some(sty.fields().to_vec()),
            _ => None,
        };
        let mut has_ref = false;
        for v in aty.variants() {
            let Some(fs) = fields(v) else { return false };
            for f in &fs {
                if !f.is_ref_enum_field_v2() {
                    return false;
                }
                has_ref |= matches!(f, Self::Ref { .. });
            }
        }
        has_ref
    }

    /// Field admission for a local v2 struct, apart from reference data
    /// ([`Self::is_ref_data_v2`]). Even a type with a checked
    /// layout can be restricted to locals. Use the same test when deciding
    /// whether a matching method stub must keep the receiver opaque.
    pub(crate) fn is_struct_field_v2(&self) -> bool {
        self.is_owned_data() || self.is_ptr_or_ref_struct_field_v2() || self.is_service_arc_ref()
    }

    /// Whether this type may be a field of a non-recursive `Freeze` struct
    /// carrying borrowed references or raw pointers
    /// (`Trusted.MirSemantics.isPtrOrRefStructFieldTyV2`).
    pub fn is_ptr_or_ref_struct_field_v2(&self) -> bool {
        match self {
            Self::Ref { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_sized_no_ref() || elem.is_owned_data(),
                Self::Str => true,
                other => other.is_nested_ref_inner_pointee_v2(),
            },
            Self::RawPtr { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_sized_no_ref(),
                Self::Str => true,
                other => other.is_supported_v2_pointee(),
            },
            Self::Struct(sty) => sty.fields().iter().all(Self::is_ptr_or_ref_struct_field_v2),
            Self::UnsafeCell { inner } => inner.is_ptr_or_ref_struct_field_v2(),
            Self::Atomic { inner } => inner.is_atomic_elem_v2(),
            Self::Array { elem, .. } => {
                matches!(&**elem, Self::Struct(sty) if sty.fields().iter().all(Self::is_ptr_or_ref_struct_field_v2))
                    || (elem.is_owned_data() && !elem.has_heap_handle_v2())
            }
            _ => self.is_owned_data() && !self.has_heap_handle_v2(),
        }
    }

    /// Whether this type is a non-recursive struct with at least one
    /// reference or raw-pointer field whose fields are all
    /// [`Self::is_ptr_or_ref_struct_field_v2`], or all reference data
    /// ([`Self::is_ref_data_v2`])
    /// (`Trusted.MirSemantics.isPtrOrRefStructTyV2`).
    pub fn is_ptr_or_ref_struct_v2(&self) -> bool {
        let Self::Struct(sty) = self else {
            return false;
        };
        (sty.fields().iter().all(Self::is_ptr_or_ref_struct_field_v2)
            || sty.fields().iter().all(Self::is_ref_data_v2))
            && (self.has_ref_v2() || self.has_raw_ptr_v2())
    }

    /// A page cursor has a single byte slice followed by machine-word
    /// metadata. Keep the slice's provenance and mutability through a
    /// reference to the record, including a shared borrow of a writer.
    /// Check declaration order here. The offset of the first field may
    /// be nonzero. See `Trusted.MirSemantics.isByteViewV2`.
    pub(super) fn is_byte_view_v2(&self) -> bool {
        let Self::Struct(s) = self else { return false };
        let [Self::Ref { pointee, .. }, metadata @ ..] = s.fields() else { return false };
        let word = Self::Int(IntTy { width: IntWidth::Isize, signed: false });
        u32::try_from(s.lean_data_id()).is_ok()
            && matches!(&**pointee, Self::Slice { elem } if elem.is_byte())
            && metadata.iter().all(|field| {
                field == &word || matches!(field, Self::Option { elem } if **elem == word)
            })
    }

    /// A read-only entry has exactly two shared byte slices. Its
    /// identity stays outside the private iterator and vector layouts.
    pub(crate) fn is_entry_view_v2(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if pointee.is_entry_v2())
    }

    pub(super) fn is_entry_v2(&self) -> bool {
        matches!(self, Self::Struct(s)
            if u32::try_from(s.lean_data_id()).is_ok()
                && s.layout().size() == 32 && s.layout().align_log2() == 3
                && matches!(s.layout().field_offsets(), [0, 16] | [16, 0])
                && s.fields().len() == 2 && s.fields().iter().all(Self::is_shared_bytes))
    }

    /// The outer receiver exposes one vector of keys or pairs. Its
    /// temporary reborrow retains the same element type. Keep other
    /// borrowing elements and nested views out of the owned fragment.
    pub(crate) fn is_borrowing_buffer_v2(&self) -> bool {
        let borrowed =
            |t: &Self| matches!(t, Self::Vec { elem } if elem.is_borrowing_vec_element());
        match self {
            Self::Struct(s) => {
                self.is_service_buffer()
                    || s.synthetic
                        .as_deref()
                        .is_some_and(|k| k.starts_with("anneal:field-view:v1:owned:borrowed:"))
                        && s.fields().iter().filter(|f| borrowed(f)).count() == 1
                        && s.fields().iter().all(|f| borrowed(f) || f.is_owned_data())
            }
            _ => borrowed(self),
        }
    }

    /// One shared service address, with at most one borrowing vector.
    /// No writable or whole-value form of this view exists.
    pub(crate) fn is_service_query_v2(&self) -> bool {
        let Self::Struct(s) = self else { return false };
        let handle = |t: &Self| {
            matches!(t, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::OpaqueHandle(_)))
        };
        let keys = |t: &Self| matches!(t, Self::Vec { elem } if elem.is_borrowing_vec_element());
        s.synthetic.as_deref().is_some_and(|k| {
            k.starts_with("anneal:field-view:v1:query:")
                || k.starts_with("anneal:field-view:v1:owned:size:")
        }) && s.fields().iter().filter(|f| handle(f)).count() == 1
            && s.fields().iter().filter(|f| keys(f)).count() <= 1
            && s.fields().iter().all(|f| handle(f) || keys(f) || f.is_owned_data())
    }

    /// A transaction owner carries two independent mutable loans and
    /// two shared service references. Match all fields, including the
    /// marker fields and any lifetime witnesses.
    pub(crate) fn is_txn_record(&self) -> bool {
        let Self::Struct(s) = self else { return false };
        let [
            Self::Ref { mutability: Mutability::Mut, pointee: root },
            Self::Ref { mutability: Mutability::Shared, pointee: alloc },
            Self::Ref { mutability: Mutability::Mut, pointee: freed },
            Self::Ref { mutability: Mutability::Shared, pointee: tracker },
            state @ ..,
            Self::Unit,
            Self::Unit,
            Self::Struct(marker),
        ] = s.fields()
        else {
            return false;
        };
        (state.is_empty() || matches!(state, [t] if t.is_edit_state()))
            && root.is_supported_v2_data()
            && !root.has_heap_handle_v2()
            && matches!(&**alloc, Self::OpaqueHandle(_))
            && matches!(&**freed, Self::Vec { elem } if elem.is_supported_v2_data()
                && !elem.has_heap_handle_v2())
            && tracker.service_arc_layout().is_some()
            && marker.fields() == [Self::Unit]
            && marker.layout().size() == 0
            && marker.layout().align_log2() == 0
    }

    pub(crate) fn is_batch_default(&self) -> bool {
        self.is_range_deque()
            || self.is_word_vec()
            || self.is_byte_vec()
            || matches!(self, Self::Option { elem } if elem.is_pending_insert())
            || self.adt_option_payload().is_some_and(|t| t.is_leaf_run() || t.is_path_position())
    }

    pub(crate) fn is_word_vec(&self) -> bool {
        matches!(self, Self::Vec { elem } if matches!(&**elem,
            Self::Int(IntTy { width: IntWidth::Isize, signed: false })))
    }

    fn is_entry_buffer(&self) -> bool {
        matches!(self, Self::Struct(s) if !s.is_synthetic() &&
            matches!(s.fields(), [ring, bytes] if ring.is_range_deque() && bytes.is_byte_vec()))
    }

    pub(crate) fn is_leaf_run(&self) -> bool {
        matches!(self, Self::Struct(s) if matches!(s.fields(),
            [root, Self::Enum(_), span, entries, Self::Int(IntTy { width: IntWidth::I64, signed: false })]
            if root.is_storage_record() && span.is_half_open_usize_range() && entries.is_entry_buffer()))
    }

    pub(crate) fn is_pending_insert(&self) -> bool {
        matches!(self, Self::Box { pointee } if matches!(&**pointee, Self::Struct(s)
            if matches!(s.fields(), [Self::Enum(_), Self::Option { elem: first },
                Self::Option { elem: last }, entries, Self::Int(IntTy { width: IntWidth::I64, signed: false })]
                if first.is_byte_vec() && first == last && entries.is_entry_buffer())))
    }

    pub(crate) fn is_path_position(&self) -> bool {
        matches!(self, Self::Struct(s) if matches!(s.fields(), [Self::Vec { elem }, leaf]
            if elem.is_path_element() && leaf.is_leaf_cursor()))
    }

    /// The optional position, pending removal indices, two flags,
    /// and owned batches. There are no additional borrower slots.
    pub(crate) fn is_edit_state(&self) -> bool {
        let word = Self::Int(IntTy { width: IntWidth::Isize, signed: false });
        matches!(self, Self::Struct(s) if matches!(s.fields(),
            [pos, Self::Vec { elem }, Self::Bool, Self::Bool, run, Self::Option { elem: insert }]
            if pos.adt_option_payload().is_some_and(Self::is_path_position)
                && **elem == word && run.adt_option_payload().is_some_and(Self::is_leaf_run)
                && insert.is_pending_insert()))
            && self.is_owned_data()
            && !self.has_raw_ptr_tb()
    }

    pub(crate) fn edit_state(&self) -> Option<&Self> {
        if !self.is_txn_record() {
            return None;
        }
        let Self::Struct(s) = self else { return None };
        (s.fields().len() == 8).then(|| &s.fields()[4])
    }

    pub(crate) fn is_edit_loan(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Mut, pointee }
            if pointee.edit_state().is_some())
    }

    fn closure_fields(&self) -> Option<&[Self]> {
        match self {
            Self::Struct(s) if s.synthetic.as_deref()?.starts_with("anneal:closure:v1:") => {
                Some(s.fields())
            }
            _ => None,
        }
    }

    pub(crate) fn is_edit_env(&self) -> bool {
        matches!(self.closure_fields(), Some([t]) if t.is_edit_loan())
    }

    pub(crate) fn is_gap_env(&self) -> bool {
        matches!(self.closure_fields(), Some([t]) if t.shared_word())
    }

    pub(crate) fn is_run_env(&self) -> bool {
        matches!(self.closure_fields(), Some([
            Self::Ref { mutability: Mutability::Shared, pointee: page }, idx,
            Self::Ref { mutability: Mutability::Shared, pointee: direction }])
            if page.is_storage_record() && idx.shared_word() && matches!(&**direction, Self::Enum(_)))
    }

    pub(crate) fn is_edit_ref(&self) -> bool {
        matches!(self, Self::Ref { pointee, .. } if pointee.edit_state().is_some())
    }

    /// A mutable table lends its root, allocator, local list and
    /// tracker to a transaction. Both shared service targets and
    /// the local vector's capacity also belong to its entry checks.
    pub(crate) fn is_table(&self) -> bool {
        let Self::Struct(s) = self else { return false };
        let [
            Self::OpaqueHandle(_),
            Self::OpaqueHandle(_),
            root,
            queue,
            Self::Vec { elem },
            tracker,
            Self::Unit,
            Self::Unit,
        ] = s.fields()
        else {
            return false;
        };
        root.is_supported_v2_data()
            && !root.has_heap_handle_v2()
            && !root.contains_unsafe_cell_or_atomic()
            && !elem.contains_unsafe_cell_or_atomic()
            && (queue.service_arc_layout().is_some()
                || (queue.is_lease_record() && queue.v2_layout() == Some((8, 3))))
            && elem.is_supported_v2_data()
            && !elem.has_heap_handle_v2()
            && tracker.service_arc_layout().is_some()
    }

    pub(crate) fn is_table_ref(&self) -> bool {
        matches!(self, Self::Ref { pointee, .. } if pointee.is_table())
    }

    pub(crate) fn is_txn_ref(&self) -> bool {
        matches!(self, Self::Ref { pointee, .. } if pointee.is_txn_record() || pointee.is_table())
    }

    pub(crate) fn is_service_arc_ref(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if pointee.service_arc_layout().is_some())
    }

    pub(crate) fn is_txn_local(&self) -> bool {
        self.is_status_ref()
            || matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
                if pointee.is_storage_error())
            || self.is_txn_ref()
            || self.is_edit_env()
            || self.is_txn_record()
            || self.is_service_arc_ref()
            || self.is_leaf_factory()
            || matches!(self,
                Self::Ref { mutability: Mutability::Shared, pointee } if pointee.is_leaf_factory())
    }

    pub(crate) fn is_reader_ref(&self) -> bool {
        let Self::Ref { mutability: Mutability::Shared, pointee } = self else { return false };
        let Self::Struct(s) = &**pointee else { return false };
        let word = Self::Int(IntTy { width: IntWidth::Isize, signed: false });
        matches!(s.fields(), [Self::Ref { mutability: Mutability::Shared, pointee }, n,
            Self::Option { elem }] if matches!(&**pointee, Self::OpaqueHandle(_))
                && n == &word && **elem == word)
    }

    pub(super) fn is_service_ref_v2(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if pointee.is_service_query_v2() || pointee.is_txn_record())
            || self.is_reader_ref()
    }

    /// Only the removal loop's checked FakeForPtrMetadata temporary.
    pub(crate) fn is_range_metadata(&self) -> bool {
        matches!(self, Self::RawPtr { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::Slice { elem } if elem.is_half_open_usize_range()))
    }

    /// A removal plan contains borrowed indexes, key and value spans,
    /// then their sizes and the leaf's original length and pair count.
    pub(crate) fn is_removal_plan(&self) -> bool {
        let word = Self::Int(IntTy { width: IntWidth::Isize, signed: false });
        let slice = |t: &Self, range: bool| {
            matches!(t,
            Self::Ref { mutability: Mutability::Shared, pointee }
                if matches!(&**pointee, Self::Slice { elem }
                    if if range { elem.is_half_open_usize_range() } else { **elem == word }))
        };
        matches!(self, Self::Struct(s) if u32::try_from(s.lean_data_id()).is_ok() &&
            matches!(s.fields(), [idx, keys, values, sizes @ ..]
                if slice(idx, false) && slice(keys, true) && slice(values, true)
                    && sizes.len() == 4 && sizes.iter().all(|t| *t == word)))
    }

    /// These borrows may appear only as direct parameters and temporaries.
    /// Keep recursive local-type checks and the other profiles unchanged.
    pub(crate) fn is_byte_view_ref_v2(&self) -> bool {
        // A byte reader is not a writer or a private iterator receiver.
        if matches!(self, Self::Ref { mutability: Mutability::Mut, pointee }
            if matches!(&**pointee, Self::Struct(s)
                if s.fields().first().is_some_and(Self::is_shared_bytes)))
        {
            return false;
        }
        matches!(self, Self::Ref { pointee, .. }
            if pointee.is_byte_view_v2() || pointee.is_borrowing_buffer_v2())
            || self.is_service_ref_v2()
            || self.is_entry_view_v2()
            || self.is_query_ref()
            || matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
                if pointee.is_removal_plan())
    }

    /// Whether this type is owned Profile v2 data
    /// (`Trusted.MirSemantics.isOwnedDataTyV2`): a data type
    /// ([`Self::is_supported_v2_data`]), a `Vec<T>`, `Box<T>`, or `Box<[T]>`
    /// handle whose element is owned data, a struct whose fields are all
    /// owned data, or an array of owned data. Owned data may be a `Vec`/`Box`
    /// element, a struct field, an array element, a local, or a reference
    /// pointee, but never a raw-pointer pointee unless it is plain data or the
    /// pointer only serves to read the length of a slice
    /// ([`Self::has_handle_slice_ptr_v2`]), so the model's handle encoding is
    /// never observable by reinterpreting bytes.
    pub fn is_owned_data(&self) -> bool {
        match self {
            Self::OpaqueBoxedError | Self::OpaquePanicLocation | Self::OpaqueHandle(_) => true,
            // A Range<usize> has two owned words. Capture checks rustc's
            // field offsets, size and alignment in ty_in before admitting it.
            Self::Range { .. } => self.is_half_open_usize_range(),
            Self::Vec { elem } => match &**elem {
                // A back edge of a recursive struct: its pointee is the
                // enclosing binder (`Self::rec_ty_wf` binds it).
                Self::RecSelf { .. } => true,
                other => other.is_owned_data(),
            },
            Self::Box { pointee } => match &**pointee {
                Self::Slice { elem } => elem.is_owned_data(),
                Self::RecSelf { .. } => true,
                other => other.is_owned_data(),
            },
            Self::RecAdt { defn, .. } => defn.is_owned_data(),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_owned_data),
            Self::UnsafeCell { inner } => inner.is_owned_data(),
            // An array is owned data when its element is
            // (`Trusted.MirSemantics.isOwnedDataTyV2`).
            Self::Array { elem, .. } => elem.is_owned_data(),
            // A payload enum is owned data when every variant's payload is.
            Self::AdtEnum(aty) => aty.variants().iter().all(Self::is_owned_data),
            // `Option<Box<T>>` and `Option<Vec<T>>` use the handle's niche
            // (`Trusted.MirSemantics.encodeValV2`).
            // `Option` of plain sized data has its `rustc` layout, which
            // `struct_ty` and `adt_enum_ty` check field by field.
            Self::Option { elem } => {
                matches!(&**elem, Self::Vec { .. } | Self::Box { .. }) && elem.is_owned_data()
                    || self.is_sized_no_ref()
            }
            _ => self.is_supported_v2_data(),
        }
    }

    /// For a `Vec<T>`, `Box<[T]>`, or `Box<T>`, whether `T` is owned data,
    /// mirroring the `.vec`/`.box` arms of
    /// `Trusted.MirSemantics.isSupportedV2LocalTy` (unlike `is_owned_data`, a
    /// bare back edge `RecSelf` is not); `false` for any other type.
    pub(super) fn handle_payload_is_owned_data(&self) -> bool {
        match self {
            Self::Vec { elem } => elem.is_owned_data(),
            Self::Box { pointee } => match &**pointee {
                Self::Slice { elem } => elem.is_owned_data(),
                other => other.is_owned_data(),
            },
            _ => false,
        }
    }

    /// The successful edit yields an optional pair of guards. A record
    /// that merely contains a lease is not a Result or a guard pair.
    pub(crate) fn is_edit_result(&self) -> bool {
        let Some((ok, err)) = self.adt_result_payloads() else { return false };
        err.is_storage_error()
            && matches!(ok.adt_option_payload(), Some(Self::Struct(s))
                if matches!(s.fields(), [k, v] if k.is_lease_guard() && v.is_lease_guard()))
    }

    pub(crate) fn edit_signature(&self, arg: &Self) -> bool {
        (*arg == Self::Unit && self.is_edit_result())
            || (*self == Self::Unit
                && matches!(arg, Self::Ref { mutability: Mutability::Shared, pointee }
                    if pointee.is_storage_error()))
    }

    /// A status test can borrow the result as a whole. This does
    /// not give opaque errors a byte codec. A spill or read for an
    /// active unrepresentable error still faults with unsupported.
    pub(crate) fn is_status_ref(&self) -> bool {
        let Self::Ref { mutability: Mutability::Shared, pointee } = self else { return false };
        let Some((ok, err)) = pointee.adt_result_payloads() else { return false };
        (matches!(ok, Self::Unit | Self::Bool)
            || ok.adt_option_payload().is_some_and(Self::is_leaf_cursor))
            && err.is_storage_error()
    }

    pub(crate) fn is_storage_error(&self) -> bool {
        let Self::AdtEnum(e) = self else { return false };
        let has = |x: Self| {
            e.variants().iter().any(|v| {
                matches!(v, Self::Struct(s)
            if s.fields() == [x.clone()])
            })
        };
        self.is_owned_data()
            && self.opaque_error_storage_ok(false)
            && has(Self::OpaqueBoxedError)
            && has(Self::OpaquePanicLocation)
    }

    /// Opaque errors have no byte codec. A value can cross a call in an
    /// immediate aggregate, but a reference or owned buffer would require
    /// decoding it. A recursive binder also describes its heap copies.
    /// Mirrors `opaqueErrorStorageOkV2` in the checked semantics.
    fn opaque_error_storage_ok(&self, stored: bool) -> bool {
        match self {
            Self::OpaqueBoxedError | Self::OpaquePanicLocation => !stored,
            Self::Ref { pointee, .. }
            | Self::RawPtr { pointee, .. }
            | Self::Box { pointee }
            | Self::Vec { elem: pointee }
            | Self::Slice { elem: pointee }
            | Self::RecAdt { defn: pointee, .. } => pointee.opaque_error_storage_ok(true),
            Self::Array { elem, .. } | Self::Option { elem } | Self::UnsafeCell { inner: elem } => {
                elem.opaque_error_storage_ok(stored)
            }
            Self::Tuple { fields } => fields.iter().all(|t| t.opaque_error_storage_ok(stored)),
            Self::Struct(t) => t.fields().iter().all(|t| t.opaque_error_storage_ok(stored)),
            Self::Union(t) => t.fields().iter().all(|t| t.opaque_error_storage_ok(stored)),
            Self::AdtEnum(t) => t.variants().iter().all(|t| t.opaque_error_storage_ok(stored)),
            _ => true,
        }
    }

    /// Whether this type is admitted as a Profile v2 local type (matching
    /// `Trusted.MirSemantics.isSupportedV2LocalTy`). A shared reference
    /// slot can travel in an immediate Option without exposing its bytes.
    /// The signature and iterator rules still apply independently. References
    /// behind raw pointers and in arrays, slices, and heap buffers (`*mut &T`,
    /// `[&T; N]`, `&[&T]`, `Vec<&T>`) stay excluded. The models of the other
    /// modes do not follow the references of every such type
    /// ([`Self::needs_ref_holder_v2`]), so a type that needs this is admitted
    /// only in the default mode.
    ///
    /// Also forbids tuple and overflow-pair pointees and overflow-pair
    /// array elements (`&(T, bool)`, `*const (T, bool)`,
    /// `[(T, bool); N]`). The Reference says "Tuples are
    /// laid out according to the [`Rust` representation][`Rust`]." Beyond
    /// field alignment and non-overlap, "There are no other guarantees of
    /// data layout made by this representation." Yet
    /// `Trusted.MirSemantics.overflowPairLayout` fixes one field order and
    /// size without a `layout_of` check. So overflow pairs stay
    /// non-addressable locals that hold checked-operator results, and no
    /// pointer can reach their bytes (see [`Self::is_sized_no_ref`]).
    /// https://github.com/rust-lang/reference/blob/ad35aca481751a06afeb23820a672b0f3b11a476/src/type-layout.md#L94
    /// https://github.com/rust-lang/reference/blob/ad35aca481751a06afeb23820a672b0f3b11a476/src/type-layout.md#L184
    pub fn is_supported_v2_local(&self) -> bool {
        if !self.opaque_error_storage_ok(false) {
            return false;
        }
        if AliasingMode::current() != AliasingMode::NoAliasingV2 && self.needs_ref_holder_v2() {
            return false;
        }
        let usize_ty = Self::Int(IntTy { width: IntWidth::Isize, signed: false });
        match self {
            Self::Bool
            | Self::Int(_)
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::DynMetadata { .. } => true,
            Self::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
            Self::Array { elem, .. } => {
                elem.is_supported_v2_data()
                    || elem.is_owned_data()
                    || elem.is_ptr_or_ref_struct_v2()
            }
            Self::Struct(_) => {
                self.is_owned_data()
                    || self.is_ptr_or_ref_struct_v2()
                    || self.is_seek_env()
                    || self.range_iterator_index().is_some()
            }
            Self::Union(_) => self.is_supported_v2_data(),
            Self::Tuple { fields } => fields.iter().all(Self::is_supported_v2_local),
            // As in Lean, the payload itself must be owned data, so a bare
            // back edge (`Box<RecSelf>`) is not a local type.
            Self::Vec { .. } | Self::Box { .. } => self.handle_payload_is_owned_data(),
            // References to `Vec`/`Box` are admitted, but raw pointers to them
            // are not: `Vec`'s layout is unspecified ("The order of these
            // fields is completely unspecified",
            // `library/alloc/src/vec/mod.rs:312-314`, `rust-lang/rust`
            // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), so a raw pointer
            // could reinterpret the handle's bytes in a way the model's
            // encoding (`Trusted.MirSemantics.encodeValV2`) does not match.
            Self::Ref { mutability, pointee } => match &**pointee {
                Self::Slice { elem } => elem.is_sized_no_ref() || elem.is_owned_data(),
                Self::Str => true,
                Self::DynTrait { .. } => true,
                t if t.is_fetch_env() || (*mutability == Mutability::Mut && t.is_seek_env()) => {
                    true
                }
                t if *mutability == Mutability::Shared
                    && (t.is_byte_cow()
                        || t.is_position()
                        || t.is_cursor_option()
                        || t.bound_payload().is_some_and(Self::is_borrowed_key)) =>
                {
                    true
                }
                Self::FmtFormatter if *mutability == Mutability::Mut => true,
                Self::Vec { .. } | Self::Box { .. } => pointee.handle_payload_is_owned_data(),
                // A reference to a place that holds references: `&&T`,
                // `& &mut T`, `&&[T]`, `&mut &T`, `&StructWithRef`, or
                // `&mut Option<&T>`, nested to any depth. A match guard on
                // `&mut self` views a `&mut T` binding through a shared
                // reference, and `&self` of a struct with a `&mut T` field
                // does too. Capture only admits reads through such a local
                // and through the `&mut` reference copied out of it
                // (`check_nested_mut_ref_copies` in `mir_shared.rs`).
                other => {
                    other.is_iterator_v2()
                        || other.is_supported_v2_pointee()
                        || other.is_owned_data()
                        || other.is_ref_holder_v2()
                }
            },
            Self::RawPtr { pointee, .. } => match &**pointee {
                // If the elements own heap buffers, the pointer only serves to
                // read the length of the slice (`has_handle_slice_ptr_v2`).
                Self::Slice { elem } => {
                    elem.is_supported_v2_pointee()
                        || elem.is_owned_data() && elem.has_heap_handle_v2()
                }
                // A raw `*const str` / `*mut str` is a wide `(ptr, byte_len)`
                // pointer with no validity invariant on its target, so both
                // mutabilities are admitted
                // (`Trusted.MirSemantics.isSupportedV2LocalTy`).
                Self::Str => true,
                Self::DynTrait { .. } => true,
                other => other.is_supported_v2_pointee(),
            },
            Self::RangeTo { elem } | Self::RangeFrom { elem } | Self::Range { elem } => {
                **elem == usize_ty
            }
            Self::Option { elem } => {
                elem.is_supported_v2_local()
                    && (elem.is_option_payload_supported_v2()
                        || elem.is_immediate_option_payload_v2())
                    || self.is_owned_data()
            }
            // A recursive struct is owned data
            // (`Trusted.MirSemantics.isOwnedDataTyV2`); an inline back edge
            // never is.
            Self::RecAdt { .. } => self.is_owned_data(),
            Self::AdtEnum(_) => {
                self.is_owned_data()
                    || self.is_ref_enum_v2()
                    || self.is_byte_cow()
                    || self.is_ref_holder_v2()
            }
            Self::UnsafeCell { inner } => inner.is_supported_v2_local(),
            Self::Atomic { inner } => inner.is_atomic_elem_v2(),
            Self::Slice { .. }
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::FmtFormatter => false,
        }
    }

    /// Struct field admission under Profile v3 Tree Borrows
    /// (`Trusted.MirSemantics.isSupportedTbStructFieldTy`): a raw pointer to a
    /// heap-handle-free admitted pointee; a reference to a heap-handle-free
    /// `Freeze` pointee, a sized-no-ref slice, `str`, or a nested struct or
    /// payload enum whose fields are admitted in turn (never a reference to a
    /// reference or raw pointer); heap-handle-free owned data; or a nested
    /// struct, fixed-size array of structs, or payload enum of payload structs
    /// whose fields are admitted in turn and that is `Freeze`
    /// ([`Self::has_interior_mutability_tb`]). Nested aggregates and
    /// reference pointees must be `Freeze` because Tree Borrows execution
    /// defaults missing freeze facts to `Freeze`. Disallows `Vec`/`Box` heap
    /// handles so raw-pointer wrapper structs cannot expose hardcoded handle
    /// layouts.
    pub fn is_supported_tb_struct_field(&self) -> bool {
        let heap_free_owned = || self.is_owned_data() && !self.has_heap_handle_v2();
        // Mirrors the model's nested-aggregate disjuncts.
        let freeze_fields = |fs: &[Ty]| {
            !fs.iter().any(Self::has_interior_mutability_tb)
                && fs.iter().all(Self::is_supported_tb_struct_field)
        };
        match self {
            Self::RawPtr { pointee, .. } => match &**pointee {
                Self::Slice { elem } => elem.is_sized_no_ref() && !elem.has_heap_handle_v2(),
                other => other.is_supported_v2_pointee() && !other.has_heap_handle_v2(),
            },
            Self::Ref { mutability: Mutability::Shared, pointee }
                if matches!(&**pointee, Self::OpaqueHandle(_)) => true,
            Self::Ref { pointee, .. } => {
                let heap_free_pointee =
                    || pointee.is_supported_v2_pointee() && !pointee.has_heap_handle_v2();
                match &**pointee {
                    Self::Slice { elem } => {
                        (elem.is_sized_no_ref() || elem.is_half_open_usize_range())
                            && !elem.has_heap_handle_v2()
                    }
                    Self::Range { .. } => pointee.is_half_open_usize_range(),
                    Self::Str => true,
                    Self::Ref { .. } | Self::RawPtr { .. } => false,
                    Self::Struct(sty) => {
                        !pointee.has_interior_mutability_tb()
                            && (heap_free_pointee()
                                || sty.fields().iter().all(Self::is_supported_tb_struct_field))
                    }
                    Self::AdtEnum(aty) => {
                        !pointee.has_interior_mutability_tb()
                            && (heap_free_pointee()
                                || aty.variants().iter().all(|v| {
                                    matches!(v, Self::Struct(sty)
                                        if sty.fields().iter().all(Self::is_supported_tb_struct_field))
                                }))
                    }
                    _ => heap_free_pointee() && !pointee.has_interior_mutability_tb(),
                }
            }
            Self::Struct(sty) => heap_free_owned() || freeze_fields(sty.fields()),
            Self::Array { elem, .. } => match &**elem {
                Self::Struct(sty) => heap_free_owned() || freeze_fields(sty.fields()),
                _ => heap_free_owned(),
            },
            Self::AdtEnum(aty) => {
                heap_free_owned()
                    || (!aty.variants().iter().any(Self::has_interior_mutability_tb)
                        && aty.variants().iter().all(|v| {
                            matches!(v, Self::Struct(sty)
                                if sty.fields().iter().all(Self::is_supported_tb_struct_field))
                        }))
            }
            _ => heap_free_owned(),
        }
    }

    /// Whether this type is or contains an `UnsafeCell` or atomic, mirroring
    /// `Trusted.MirSemantics.tyContainsUnsafeCellOrAtomic` and also counting
    /// the synthetic struct that `UnsafeCell<T>` lowers to under
    /// `AliasingMode::TreeBorrowsV3` ([`StructTy::is_tb_unsafe_cell`]). The
    /// model cannot tell that struct from a crate-local one, so capture is
    /// where `!Freeze` nested Tree Borrows aggregates are refused.
    pub fn has_interior_mutability_tb(&self) -> bool {
        match self {
            Self::UnsafeCell { .. } | Self::Atomic { .. } => true,
            Self::Tuple { fields } => fields.iter().any(Self::has_interior_mutability_tb),
            Self::Struct(sty) => {
                sty.is_tb_unsafe_cell() || sty.fields().iter().any(Self::has_interior_mutability_tb)
            }
            Self::Union(uty) => uty.fields().iter().any(Self::has_interior_mutability_tb),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_interior_mutability_tb),
            Self::Array { elem, .. }
            | Self::Slice { elem }
            | Self::Option { elem }
            | Self::Vec { elem } => elem.has_interior_mutability_tb(),
            Self::Box { pointee } => pointee.has_interior_mutability_tb(),
            Self::RecAdt { defn, .. } => defn.has_interior_mutability_tb(),
            _ => false,
        }
    }

    /// Structs whose fields satisfy [`Self::is_supported_tb_struct_field`]
    /// (`Trusted.MirSemantics.isSupportedTbStructTy`).
    pub fn is_supported_tb_struct(&self) -> bool {
        match self {
            Self::Struct(sty) => sty.fields().iter().all(Self::is_supported_tb_struct_field),
            _ => false,
        }
    }

    /// Pointee admitted behind a Profile v3 Tree Borrows reference or raw
    /// pointer local (`Trusted.MirSemantics.isSupportedTbPointeeTy`): a
    /// [`Self::is_supported_tb_struct`] struct, a payload enum admitted as a
    /// TB struct field (such as `Option<&mut T>` lowered to a payload enum),
    /// or a raw pointer or reference admitted as a TB struct field, so a
    /// pointer-to-pointer local is exactly two pointers deep (`*mut *mut T`,
    /// `&mut *const T`, `&mut &mut T`).
    pub fn is_supported_tb_pointee(&self) -> bool {
        match self {
            Self::RawPtr { .. } | Self::Ref { .. } | Self::AdtEnum(_) => {
                self.is_supported_tb_struct_field()
            }
            _ => self.is_supported_tb_struct(),
        }
    }

    /// Comparison of fields bound by reference from &(&u8, &u8).
    /// Keep raw and mutable references out of this local type.
    pub(super) fn is_triple_byte_ref(&self) -> bool {
        let mut t = self;
        for _ in 0..3 {
            let Self::Ref { mutability: Mutability::Shared, pointee } = t else {
                return false;
            };
            t = pointee;
        }
        t.is_byte()
    }

    pub(crate) fn is_shared_bytes(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::Slice { elem } if elem.is_byte()))
    }

    pub(crate) fn is_byte(&self) -> bool {
        matches!(self, Self::Int(IntTy { width: IntWidth::I8, signed: false }))
    }

    /// The shape of core's three Bound variants. Check identical payloads
    /// and logical discriminants independently of rustc's tag encoding.
    pub(crate) fn bound_payload(&self) -> Option<&Self> {
        let Self::AdtEnum(adt) = self else { return None };
        let [Self::Struct(left), Self::Struct(right), Self::Struct(open)] = adt.variants() else {
            return None;
        };
        let [inner] = left.fields() else { return None };
        (right.fields() == left.fields()
            && open.fields().is_empty()
            && adt.layout().discriminants() == [0, 1, 2])
        .then_some(inner)
    }

    pub(crate) const BYTE_ARC_KEY: &str = "anneal:adt:v1:alloc::sync::Arc<[u8],Global>";

    pub(crate) const SERVICE_ARC_KEY: &str = "anneal:service-arc:v1:";

    pub(crate) fn service_arc_layout(&self) -> Option<(u32, usize, u32)> {
        let Self::Struct(s) = self else { return None };
        s.service_arc_layout()
    }

    pub(crate) fn is_byte_arc(&self) -> bool {
        matches!(self, Self::Struct(sty) if sty.synthetic.as_deref() == Some(Self::BYTE_ARC_KEY)
            && sty.layout().field_offsets() == [0]
            && self.v2_layout() == Some((16, 3))
            && matches!(sty.fields(), [Self::RawPtr { mutability: Mutability::Shared, pointee }]
                if matches!(&**pointee, Self::Slice { elem } if elem.is_byte())))
    }

    /// A frozen record with exactly one inline byte Arc, optionally in
    /// another record. All siblings are nonempty plain data. Return the
    /// offset of ArcInner's NonNull word using rustc's actual field order.
    /// Exclude a bare Arc, hidden storage, and all reference, owner and
    /// raw-pointer peers. The authenticated Arc's private slot is the sole
    /// exception. See byte_arc_ty for the pinned layout checks.
    pub(crate) fn byte_arc_record_offset(&self) -> Option<usize> {
        let Self::Struct(s) = self else { return None };
        if self.is_byte_arc() || self.has_interior_mutability_tb() {
            return None;
        }
        let mut found = None;
        for (offset, field) in s.layout().field_offsets().iter().zip(s.fields()) {
            if super::body::tb_option_data(field) {
                continue;
            }
            if found.is_some() {
                return None;
            }
            let rel = if field.is_byte_arc() { 0 } else { field.byte_arc_record_offset()? };
            found = Some(offset.checked_add(rel)?);
        }
        found
    }

    /// The pinned null niche must be exactly the pointer word of the
    /// nested Arc, or of the thin shared reference returned by as_ref.
    /// Outside a checked transfer allow only the latter by value.
    /// Reject raw and mutable references, custom discriminants and
    /// other niches.
    /// rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
    /// library/alloc/src/sync.rs:269-276 and
    /// compiler/rustc_const_eval/src/interpret/discriminant.rs:105-207:
    /// > ptr: NonNull<ArcInner<T>>,
    /// > The niche must be just 0, and the ptr not null, then we
    /// > know this is okay.
    pub(crate) fn byte_arc_option(&self, shared: bool) -> bool {
        let Self::AdtEnum(adt) = self else { return false };
        let Some(inner) = self.adt_option_payload() else { return false };
        let offset = match inner {
            Self::Ref { mutability: Mutability::Shared, pointee }
                if pointee.byte_arc_record_offset().is_some() => 0,
            _ if shared => {
                let Some(pos) = inner.byte_arc_record_offset() else { return false };
                pos
            }
            _ => return false,
        };
        let l = adt.layout();
        !adt.local
            && super::body::tb_option_input(self, inner)
            && l.tag() == (IntTy { width: IntWidth::Isize, signed: false })
            && l.tag_span() == (offset, 8)
            && l.tag_valid_range() == (0, u64::MAX as u128)
            && l.encoding() == (AdtTagEncoding::Niche {
                untagged: 1, first: 0, last: 0, start: 0,
            })
            && inner.v2_layout() == Some((l.size(), l.align_log2()))
            && matches!(adt.variants(), [_, Self::Struct(payload)]
                if payload.layout().field_offsets() == [0])
    }

    /// Only the first variant of a checked constructor can be live.
    /// Keep the other payloads' layout but never admit a value of
    /// these types as an input, temporary operand or observable place.
    pub(crate) fn byte_arc_choice(&self) -> bool {
        let Self::AdtEnum(adt) = self else { return false };
        let [Self::Struct(first), rest @ ..] = adt.variants() else { return false };
        adt.local
            && adt.layout().encoding() == AdtTagEncoding::Direct
            && adt.layout().discriminants() == [0, 1, 2, 3]
            && matches!(first.fields(), [page] if page.byte_arc_move_record())
            && rest.len() == 3
            && rest.iter().all(|v| matches!(v, Self::Struct(s)
                if matches!(s.fields(), [Self::Struct(t)] if t.inactive_payload())))
    }

    pub(super) fn has_inactive_payload(&self) -> bool {
        let mut found = false;
        self.for_each_nested(&mut |t| {
            found |= matches!(t, Self::Struct(s) if s.inactive_payload());
        });
        found
    }

    pub(super) fn byte_arc_guard(&self) -> bool {
        let Self::Struct(s) = self else { return false };
        let [page, start, len, end, Self::Unit] = s.fields() else { return false };
        page.byte_arc_choice()
            && *start == Self::Int(IntTy { width: IntWidth::Isize, signed: false })
            && start == len
            && !s.is_tb_unsafe_cell()
            && matches!(end, Self::AdtEnum(adt)
                if end.is_owned_data() && !end.has_heap_handle_v2()
                    && !end.has_interior_mutability_tb()
                    && !end.has_inactive_payload()
                    && adt.variant(0).is_some_and(|v| v.fields().is_empty()))
    }

    /// A movable wrapper has one inline checked handle. Other fields
    /// contain only plain data or zero-sized Unit (including PhantomData).
    /// Never admit a standalone Arc, another owner, a borrowed peer, or
    /// interior mutability here. The full body must also pass
    /// check_byte_arc_moves, independently of the shared Option path.
    pub(crate) fn byte_arc_move_record(&self) -> bool {
        let Self::Struct(s) = self else { return false };
        if self.is_byte_arc() || self.has_interior_mutability_tb() {
            return false;
        }
        let mut found = false;
        for field in s.fields() {
            if matches!(field, Self::Unit) || super::body::tb_option_data(field) {
                continue;
            }
            if found || !(field.is_byte_arc() || field.byte_arc_move_record()) {
                return false;
            }
            found = true;
        }
        found
    }

    /// An owned Option uses the pointer of the inline handle. An
    /// Option<&Record> carries a loan instead and must not be counted as
    /// a move. The single-chain check treats None as a possible input
    /// and only passes that value through without reinterpreting it.
    pub(super) fn byte_arc_transfer(&self) -> bool {
        self.byte_arc_move_record()
            || (self.byte_arc_option(true)
                && self.adt_option_payload().is_some_and(Self::byte_arc_move_record))
    }

    /// Outside a checked transfer, the handle requires shared access through
    /// structs such as a borrowed page accessor. Refuse moving the owner,
    /// borrowing it mutably or through raw pointers, and any container
    /// other than the specifically checked null-niche Option.
    pub(super) fn byte_arc_storage_ok(&self, shared: bool) -> bool {
        match self {
            Self::Struct(s) if s.synthetic.as_deref() == Some(Self::BYTE_ARC_KEY) => {
                shared && self.is_byte_arc()
            }
            Self::AdtEnum(_) if self.byte_arc_option(shared) => true,
            Self::Struct(s) => s.fields().iter().all(|f| f.byte_arc_storage_ok(shared)),
            Self::Ref { mutability: Mutability::Shared, pointee } => {
                pointee.byte_arc_storage_ok(true)
            }
            _ => {
                let mut ok = true;
                self.for_each_nested(&mut |ty| {
                    if matches!(ty, Self::Struct(s)
                        if s.synthetic.as_deref() == Some(Self::BYTE_ARC_KEY))
                    {
                        ok = false;
                    }
                });
                ok
            }
        }
    }

    /// An independent raw pointer, writable reference, interior-mutable
    /// value or heap owner may alias an Arc allocation supplied by the
    /// caller. Only the checked handle's private NonNull slot is exempt.
    pub(super) fn byte_arc_peer_ok(&self) -> bool {
        match self {
            Self::AdtEnum(_) if self.byte_arc_option(true) || self.byte_arc_choice() => true,
            Self::Struct(_) if self.is_byte_arc() => true,
            Self::Struct(s) => {
                !s.is_tb_unsafe_cell() && s.fields().iter().all(Self::byte_arc_peer_ok)
            }
            Self::Ref { mutability: Mutability::Shared, pointee } => pointee.byte_arc_peer_ok(),
            _ => {
                let mut safe = true;
                self.for_each_nested(&mut |ty| match ty {
                    Self::RawPtr { .. }
                    | Self::Ref { mutability: Mutability::Mut, .. }
                    | Self::UnsafeCell { .. }
                    | Self::Atomic { .. }
                    | Self::DynTrait { .. }
                    | Self::OpaqueBoxedError
                    | Self::OpaqueHandle(_)
                    | Self::Box { .. }
                    | Self::Vec { .. } => safe = false,
                    Self::Struct(s) if s.is_tb_unsafe_cell() => safe = false,
                    _ => {}
                });
                safe
            }
        }
    }

    pub(crate) const DEQUE_KEY: &str = "anneal:adt:v1:deque:range-pair";

    pub(crate) fn is_range_deque(&self) -> bool {
        matches!(self, Self::Struct(s) if s.synthetic.as_deref() == Some(Self::DEQUE_KEY))
    }

    pub(crate) fn is_range_pair(&self) -> bool {
        matches!(self, Self::Struct(s) if s.is_synthetic()
            && s.layout().field_offsets() == [0, 16]
            && self.v2_layout() == Some((32, 3))
            && matches!(s.fields(), [k, v] if k.is_half_open_usize_range()
                && v.is_half_open_usize_range()))
    }

    pub(crate) const STRING_KEY: &str = "anneal:adt:v1:alloc::string::String";
    /// The start of the key of each `Enumerate` that is lowered field by field
    /// ([`Ty::is_enumerate`]).
    pub(crate) const ENUMERATE_KEY: &str = "anneal:enumerate:";

    pub(crate) fn is_owned_string(&self) -> bool {
        matches!(self, Self::Struct(sty) if sty.synthetic.as_deref() == Some(Self::STRING_KEY)
            && sty.layout().field_offsets() == [0]
            && matches!(sty.fields(), [v] if v.is_byte_vec() && v.v2_layout() == self.v2_layout()))
    }

    pub(crate) fn shared_word(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::Int(IntTy { width: IntWidth::Isize, signed: false })))
    }

    pub(crate) fn shared_niche(&self) -> bool {
        self.shared_word() || self.is_shared_bytes()
    }

    pub(crate) fn is_byte_vec(&self) -> bool {
        matches!(self, Self::Vec { elem } if elem.is_byte())
    }

    pub(crate) fn is_borrowed_key(&self) -> bool {
        self.is_shared_bytes()
            || matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
                if pointee.is_byte_vec())
    }

    pub(crate) fn is_byte_bound(&self) -> bool {
        self.bound_payload().is_some_and(Self::is_byte_vec)
    }

    /// In an authenticated bound query these are the only additional
    /// field, borrow and discriminant types the graph check may observe.
    pub(super) fn byte_arc_bound_peer(&self) -> bool {
        match self {
            Self::Ref { mutability: Mutability::Shared, pointee } => {
                matches!(&**pointee, Self::Struct(s) if s.is_bound_view())
                    || pointee.is_byte_bound() || pointee.is_byte_vec()
            }
            t => t.is_byte_bound() || t.bound_payload().is_some_and(Self::is_borrowed_key),
        }
    }

    pub(super) fn key_range_matches(&self, out: &Self) -> bool {
        matches!((self, out), (Self::Struct(s), Self::Ref {mutability: Mutability::Shared, pointee})
            if s.is_core_range("Range") && out.is_bound_key_ref()
                && matches!(s.fields(), [first,last] if first == last && *first == **pointee))
    }

    pub(crate) fn is_bound_key_ref(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if pointee.is_shared_bytes()
                || matches!(&**pointee, Self::Int(IntTy { width: IntWidth::I64, signed: false })))
    }

    /// Inputs of Bound::as_ref. The output holds a reference to the active
    /// payload, so the two borrowed cases need a two-level shared reference.
    pub(crate) fn is_bound_input(&self) -> bool {
        matches!(self, Self::Int(IntTy { width: IntWidth::Isize, signed: false }))
            || self.is_byte_vec()
            || self.is_borrowed_key()
    }

    /// Check the entire shape before accepting either of the new reference
    /// forms. Leave ordinary Result and Option field checks unchanged.
    fn is_borrowed_range_enum(&self) -> bool {
        if let Some(x) = self.bound_payload() {
            return x.is_borrowed_key()
                || matches!(x, Self::Ref { mutability: Mutability::Shared, pointee }
                    if pointee.is_borrowed_key());
        }
        // The four cursor positions (start, end, before key, after key)
        // use the same two loans but have separate unbounded endpoints.
        matches!(self, Self::AdtEnum(e) if matches!(e.variants(),
            [Self::Struct(start), Self::Struct(end), Self::Struct(a), Self::Struct(b)]
                if start.fields().is_empty() && end.fields().is_empty()
                    && matches!(a.fields(), [k] if k.is_shared_bytes())
                    && b.fields() == a.fields()))
    }

    /// Structural signature only. Extraction authenticates the sysroot
    /// enum and the concrete instance for each operation on it.
    pub(crate) fn is_byte_cow(&self) -> bool {
        matches!(self, Self::AdtEnum(e) if matches!(e.variants(),
            [Self::Struct(borrowed), Self::Struct(owned)]
                if matches!(borrowed.fields(), [s] if s.is_shared_bytes())
                    && matches!(owned.fields(), [Self::Vec { elem }] if elem.is_byte())))
    }

    /// A shared slice of byte pairs or Cows. The fold passes each
    /// element directly to the mapper.
    pub(crate) fn buffer_slice_element(&self) -> Option<&Self> {
        let Self::Ref { mutability: Mutability::Shared, pointee } = self else { return None };
        let Self::Slice { elem } = &**pointee else { return None };
        elem.is_borrowing_vec_element().then_some(&**elem)
    }

    /// Private TakeWhile over two borrowed byte slices. The cursor
    /// keeps the predicate identity even though its value is empty.
    pub(super) fn prefix_env(&self) -> Option<&Self> {
        let [left, right, env] = self.slice_iterator_fields()? else { return None };
        (left.is_shared_bytes()
            && right.is_shared_bytes()
            && env.is_empty_env()
            && matches!(env, Self::Struct(s) if s.is_synthetic()))
        .then_some(env)
    }

    /// The closure receives a reference to two thin shared pointers.
    /// Capture uses rustc's actual field offsets for the pair.
    pub(super) fn is_prefix_pair(&self) -> bool {
        matches!(self, Self::Struct(s) if s.is_synthetic() && Self::byte_refs(s.fields()))
    }

    pub(super) fn is_prefix_pair_ref(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if pointee.is_prefix_pair())
    }

    fn byte_refs(fields: &[Self]) -> bool {
        fields.len() == 2 && fields.iter().all(|x| matches!(x,
            Self::Ref { mutability: Mutability::Shared, pointee } if pointee.is_byte()))
    }

    /// Shared reader whose first field is a borrowed byte slice.
    pub(crate) fn is_shared_view_v2(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if pointee.is_byte_view_v2()
                && matches!(&**pointee, Self::Struct(s)
                    if s.fields()[0].is_shared_bytes()))
    }

    pub(super) fn is_index_env_v2(&self) -> bool {
        matches!(self, Self::Struct(s) if s.synthetic.as_deref()
            .is_some_and(|k| k.starts_with("anneal:closure:v1:"))
            && matches!(s.fields(), [view] if view.is_shared_view_v2()))
    }

    pub(super) fn is_index_map_v2(&self) -> bool {
        self.mapped_slice().is_some_and(|(_, env)| env.is_index_env_v2())
    }

    pub(super) fn is_index_local_v2(&self) -> bool {
        self.is_index_env_v2() || self.is_index_map_v2() || self.is_index_callback_v2()
    }

    pub(super) fn is_index_callback_v2(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Mut, pointee }
            if pointee.is_index_env_v2())
    }

    pub(crate) fn mapped_slice(&self) -> Option<(&Self, &Self)> {
        let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
        match self.slice_iterator_fields()? {
            [view, f] if f.is_empty_env() && self.is_buffer_cursor() => {
                let elem = view.buffer_slice_element()?;
                elem.is_byte_pair().then_some((elem, f))
            }
            [view, n, f] if *n == word && f.is_empty_env() && self.is_buffer_cursor() => {
                Some((view.buffer_slice_element()?, f))
            }
            [Self::Ref { mutability: Mutability::Shared, pointee }, f @ Self::Struct(env)]
                if env.is_synthetic() && matches!(env.fields(),
                    [t @ Self::Ref { mutability: Mutability::Shared, pointee }]
                        if matches!(&**pointee, Self::Struct(_)) &&
                            t.is_supported_tb_struct_field()) =>
            {
                let Self::Slice { elem } = &**pointee else { return None };
                (**elem == word).then_some((&**elem, f))
            }
            _ => None,
        }
    }

    pub(crate) fn is_buffer_cursor(&self) -> bool {
        let Some([view, rest @ ..]) = self.slice_iterator_fields() else { return false };
        let word = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
        view.buffer_slice_element().is_some()
            && match rest {
                [] => true,
                [n] => {
                    *n == word
                        || (n.is_empty_env()
                            && view.buffer_slice_element().is_some_and(Self::is_byte_pair))
                }
                [n, Self::Struct(f)] => *n == word && f.is_synthetic() && f.fields().is_empty(),
                _ => false,
            }
    }

    pub(super) fn is_split_loan(&self) -> bool {
        self.is_buffer_cursor()
            || self.buffer_slice_element().is_some()
            || matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
                if pointee.is_byte_pair())
            || matches!(self, Self::Ref { mutability: Mutability::Mut, pointee }
                if pointee.is_buffer_cursor())
            || matches!(self, Self::Option { elem } if matches!(&**elem,
                Self::Ref { mutability: Mutability::Shared, pointee } if pointee.is_byte_pair()))
            || self.adt_option_payload().is_some_and(|p| {
                matches!(p, Self::Ref { mutability: Mutability::Shared, pointee }
                    if pointee.is_byte_pair())
            })
    }

    /// Only the stored tuple has the reserved Profile v2 identity.
    /// An ordinary generic struct can have the same fields. Tree
    /// Borrows uses the ordinary layout id (see isBytePairTb).
    pub(crate) fn is_byte_pair(&self) -> bool {
        let Self::Struct(s) = self else { return false };
        s.is_synthetic()
            && s.fields().len() == 2
            && s.fields().iter().all(Self::is_shared_bytes)
            && match AliasingMode::current() {
                AliasingMode::NoAliasingV2 => s.is_stored_byte_pair(),
                AliasingMode::TreeBorrowsV3 => u32::try_from(s.lean_data_id()).is_ok(),
                AliasingMode::ConcurrentV2 => false,
            }
    }

    /// Unlike plain owned elements, these require seeding and retaining
    /// the tags of references stored in the initialized prefix.
    pub(crate) fn is_borrowing_vec_element(&self) -> bool {
        self.is_byte_pair() || self.is_byte_cow()
    }

    /// An owning aggregate with a mix of vectors and shared borrows.
    /// This is deliberately separate from the heap-free field grammar
    /// used under raw pointers. Do not admit interior mutability, mutable
    /// references, raw access to a handle, or a vector of arbitrary
    /// borrowed values through this extension.
    pub(crate) fn is_buffer_owner_tb(&self) -> bool {
        let field = |t: &Ty| {
            if t.has_heap_handle_v2() {
                t.is_buffer_owner_tb()
            } else {
                match t {
                    Ty::Ref { mutability: Mutability::Shared, pointee } => {
                        t.is_shared_bytes()
                            || matches!(&**pointee, Self::OpaqueHandle(_))
                            || (pointee.is_owned_data()
                                && !pointee.has_heap_handle_v2()
                                && !pointee.has_interior_mutability_tb())
                    }
                    _ => t.is_owned_data(),
                }
            }
        };
        if !self.has_heap_handle_v2() || self.has_raw_ptr_tb() || self.has_interior_mutability_tb()
        {
            return false;
        }
        match self {
            Self::OpaqueBoxedError | Self::OpaqueHandle(_) => true,
            Self::Vec { elem } => {
                elem.is_borrowing_vec_element()
                    || elem.is_page_bound()
                    || (elem.is_owned_data() && !elem.has_heap_handle_v2())
            }
            Self::Struct(s) => s.fields().iter().all(field),
            Self::AdtEnum(e) => e
                .variants()
                .iter()
                .all(|v| matches!(v, Self::Struct(s) if s.fields().iter().all(field))),
            _ => false,
        }
    }

    /// Only the unadvanced IntoIter or its Map by a zero-sized
    /// Cow::into_owned function item. Calls authenticate both items.
    pub(super) fn is_owning_cow_iter(&self) -> bool {
        matches!(self.slice_iterator_fields(), Some([Ty::Vec { elem }, f @ ..])
            if elem.is_byte_cow() && elem.v2_layout() == Some((24, 3))
                && matches!(f, [] | [Ty::FnDef { .. }]))
    }

    /// Storage-only records of integers, possibly nested one level,
    /// and half-open ranges. IntoIter checks the concrete element has
    /// no destructor. A shared iterator may also borrow an owned byte Vec.
    pub(crate) fn is_storage_record(&self) -> bool {
        self.is_half_open_usize_range() || self.is_range_pair() || self.is_integer_record()
    }

    fn is_integer_record(&self) -> bool {
        let integer = |t: &Self| matches!(t, Self::Int(_));
        matches!(self, Self::Struct(s)
            if !s.fields().is_empty() && s.fields().iter().all(|f| integer(f)
                || matches!(f, Self::Struct(t)
                    if !t.fields().is_empty() && t.fields().iter().all(integer))))
    }

    pub(crate) fn is_cursor_element(&self) -> bool {
        self.is_byte_pair() || self.is_storage_record()
    }

    /// Immediate comparison of the stored and carried upper bounds.
    /// Each arm borrows bytes through the same niche.
    pub(super) fn is_bound_comparison(&self) -> bool {
        matches!(self, Self::Tuple { fields } if matches!(fields.as_slice(),
                [a, b] if a == b && a.adt_option_payload().is_some_and(Ty::is_shared_bytes)
                    && a.is_supported_tb_struct_field()))
    }

    pub(crate) fn is_page_bound(&self) -> bool {
        matches!(self, Self::Struct(s) if s.is_synthetic()
            && self.v2_layout() == Some((40, 3))
            && s.layout().field_offsets() == [0, 16]
            && matches!(s.fields(), [page, key] if page.is_integer_record() && key.is_byte_vec()))
    }

    fn cursor_layout(&self, size: usize, offsets: &[usize]) -> bool {
        matches!(self, Self::Struct(s) if s.is_slice_iterator()
            && self.v2_layout() == Some((size, 3))
            && s.layout().field_offsets() == offsets)
    }

    pub(super) fn frame_cursor(&self, mapped: bool) -> Option<&Ty> {
        let [Ty::Vec { elem }, tail @ ..] = self.slice_iterator_fields()? else { return None };
        let shape = if mapped {
            matches!(tail, [Ty::FnDef { .. }]) && self.cursor_layout(32, &[0, 24])
        } else {
            tail.is_empty() && self.cursor_layout(32, &[0])
        };
        (shape && elem.is_path_element()).then_some(&**elem)
    }

    /// Keep the function item and the full identity of its local body
    /// together in the iterator's pre-hash key. Replacing the call target
    /// and its name together must still agree with the type of the map.
    pub(crate) fn frame_map_key(mapper: u32, identity: &str) -> String {
        format!("anneal:iterator:frame-map:v1:{mapper}:{identity}")
    }

    pub(super) fn is_frame_cursor(&self) -> bool {
        self.frame_cursor(false).is_some() || self.frame_cursor(true).is_some()
    }

    pub(super) fn path_input(&self, mapper: u32, identity: &str) -> Option<&Ty> {
        let Self::Struct(s) = self else { return None };
        let [_, Ty::FnDef { id }] = self.slice_iterator_fields()? else { return None };
        if *id != mapper || s.synthetic.as_deref()? != Self::frame_map_key(mapper, identity) {
            return None;
        }
        self.frame_cursor(true)
    }

    pub(super) fn is_bound_iter(&self) -> bool {
        match self.slice_iterator_fields() {
            Some([Ty::Vec { elem }]) => elem.is_page_bound() && self.cursor_layout(32, &[0]),
            Some([Ty::Vec { elem }, f]) => {
                elem.is_page_bound() && f.is_empty_env() && self.cursor_layout(32, &[0, 24])
            }
            _ => false,
        }
    }

    pub(crate) fn is_shared_record(&self) -> bool {
        self.is_storage_record()
            || self.is_byte_vec()
            || self.is_page_bound()
            || matches!(self, Self::Struct(s) if s.is_synthetic()
                && matches!(s.fields(), [page, Self::Int(IntTy { width: IntWidth::I128, signed: false }),
                    Self::Option { elem }] if page.is_storage_record() && elem.is_byte_vec()))
    }

    pub(crate) fn is_spliced_child(&self) -> bool {
        self.is_shared_record()
            && matches!(self, Self::Struct(s)
            if matches!(s.fields(), [_, _, Self::Option { .. }]))
    }

    // Named cursor frames and the tuple form used when unfolding
    // the path carry the same two fields. Check layout on each type.
    pub(crate) fn is_path_element(&self) -> bool {
        matches!(self, Self::Struct(s) if u32::try_from(s.lean_data_id()).is_ok()
            && matches!(s.fields(), [Self::OpaqueHandle(_),
                Self::Int(IntTy { width: IntWidth::Isize, signed: false })]))
    }

    pub(super) fn leaf_ref_payload(&self) -> Option<&Self> {
        let inner = match self {
            Self::Option { elem } => &**elem,
            _ => self.adt_option_payload()?,
        };
        matches!(inner, Self::Ref { mutability: Mutability::Shared, pointee }
            if pointee.is_leaf_cursor())
        .then_some(inner)
    }

    pub(crate) fn is_position(&self) -> bool {
        matches!(self, Self::AdtEnum(e) if e.variants().len() == 4
            && self.is_borrowed_range_enum())
    }

    pub(crate) fn is_cursor(&self) -> bool {
        matches!(self, Self::Struct(s) if matches!(s.fields(), [root, Self::Vec { elem },
            leaf, Self::OpaqueHandle(_), Self::Enum(_), Self::Bool, Self::Unit, Self::Unit]
            if root.is_storage_record() && elem.is_path_element()
                && leaf.adt_option_payload().is_some_and(Self::is_leaf_cursor)))
    }

    pub(crate) fn is_cursor_option(&self) -> bool {
        matches!(self.adt_option_payload(),
            Some(Self::Ref { mutability: Mutability::Shared, pointee }) if pointee.is_cursor())
    }

    pub(crate) fn is_seek_env(&self) -> bool {
        matches!(self, Self::Struct(s) if s.synthetic.as_deref().is_some_and(|k|
            k.starts_with("anneal:closure:v1:")) && Self::seek_fields(s.fields()))
    }

    fn seek_fields(fields: &[Self]) -> bool {
        matches!(fields, [
                Self::Ref { mutability: Mutability::Shared, pointee: root },
                Self::Ref { mutability: Mutability::Mut, pointee: path },
                Self::Ref { mutability: Mutability::Mut, pointee: leaf },
                Self::Ref { mutability: Mutability::Mut, pointee: resolver },
                Self::Ref { mutability: Mutability::Mut, pointee: hint },
                Self::Ref { mutability: Mutability::Shared, pointee: position }]
                if root.is_storage_record()
                && matches!(&**path, Self::Vec { elem } if elem.is_path_element())
                && leaf.adt_option_payload().is_some_and(Self::is_leaf_cursor)
                && resolver.is_lease_record() && matches!(&**hint, Self::Enum(_))
                && position.is_position())
    }

    /// Cursor callbacks have their own nested loan checks. The mutable
    /// fetch receiver can be reborrowed as the shared closure receiver.
    pub(crate) fn is_cursor_env_ref(&self) -> bool {
        matches!(self, Self::Ref { mutability, pointee }
            if pointee.is_fetch_env()
                || (*mutability == Mutability::Mut && pointee.is_seek_env()))
    }

    pub(crate) fn is_fetch_env(&self) -> bool {
        matches!(self, Self::Struct(s) if s.synthetic.as_deref().is_some_and(|k|
            k.starts_with("anneal:closure:v1:")) && matches!(s.fields(),
                [Self::Ref { mutability: Mutability::Shared, pointee: service }, rest @ ..]
                if service.is_lease_record() && matches!(rest, [] | [Self::Ref {
                    mutability: Mutability::Shared, .. }]) && rest.iter().all(|t|
                        matches!(t, Self::Ref { pointee, .. } if matches!(&**pointee, Self::Enum(_))))))
    }

    /// A positioned leaf has one immutable page and two index fields.
    pub(crate) fn is_leaf_cursor(&self) -> bool {
        let word = Self::Int(IntTy { width: IntWidth::Isize, signed: false });
        matches!(self, Self::Struct(s) if u32::try_from(s.lean_data_id()).is_ok()
            && matches!(s.fields(), [Self::OpaqueHandle(_), a, b] if a == &word && b == &word))
    }

    pub(crate) fn record_slice_element(&self) -> Option<&Self> {
        let Self::Ref { mutability: Mutability::Shared, pointee } = self else { return None };
        let Self::Slice { elem } = &**pointee else { return None };
        (elem.is_shared_record() || elem.is_path_element()).then_some(&**elem)
    }

    pub(super) fn path_zip_element(&self) -> Option<&Ty> {
        let [
            a,
            b,
            Ty::Int(IntTy { width: IntWidth::Isize, signed: false }),
            Ty::Int(IntTy { width: IntWidth::Isize, signed: false }),
        ] = self.slice_iterator_fields()?
        else {
            return None;
        };
        let elem = a.record_slice_element()?;
        (a == b && elem.is_path_element() && self.cursor_layout(48, &[0, 16, 32, 40]))
            .then_some(elem)
    }

    pub(super) fn is_record_cursor(&self) -> bool {
        matches!(self.slice_iterator_fields(), Some([view]) if view.record_slice_element().is_some())
            || matches!(self.slice_iterator_fields(), Some([view, Self::Int(IntTy {
                width: IntWidth::Isize, signed: false })])
                if view.record_slice_element().is_some_and(Self::is_half_open_usize_range))
    }

    /// The two successive borrowed slices of a range-pair deque.
    pub(crate) fn is_ring_iter(&self) -> bool {
        matches!(self.slice_iterator_fields(), Some([a, b]) if a == b
            && self.cursor_layout(32, &[0, 16])
            && a.record_slice_element().is_some_and(Self::is_range_pair))
    }

    pub(crate) fn is_entry_map(&self) -> bool {
        matches!(self.slice_iterator_fields(), Some([a, b, f]) if a == b
            && self.cursor_layout(40, &[0, 16, 32])
            && a.record_slice_element().is_some_and(Self::is_range_pair)
            && f.is_entry_mapper_env())
    }

    /// Match `isEntryBufferRef` in the semantics. A user-defined owner
    /// can have the same fields but a larger alignment or trailing padding.
    pub(crate) fn is_entry_buffer_ref(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::Struct(s) if !s.is_synthetic()
                && pointee.v2_layout() == Some((56, 3))
                && s.layout().field_offsets() == [0, 32]
                && matches!(s.fields(), [ring, bytes] if ring.is_range_deque() && bytes.is_byte_vec())))
    }

    pub(crate) fn is_entry_mapper_env(&self) -> bool {
        matches!(self, Self::Struct(s) if s.is_synthetic()
            && u32::try_from(s.lean_data_id()).is_ok()
            && self.v2_layout() == Some((8, 3)) && s.layout().field_offsets() == [0]
            && matches!(s.fields(), [loan] if loan.is_entry_buffer_ref()))
    }

    pub(crate) fn is_leaf_factory_loan(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::Vec { elem } if elem.is_byte_pair()))
    }

    pub(crate) fn is_leaf_factory_fields(fields: &[Self]) -> bool {
        let service = |t: &Self| {
            matches!(t, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::OpaqueHandle(_)))
        };
        let width = |t: &Self| {
            matches!(t, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::Option { elem }
                if matches!(&**elem, Self::Int(IntTy { width: IntWidth::Isize, signed: false }))))
        };
        matches!(fields, [a, b, x, y, v]
            if service(a) && b.is_service_arc_ref() && width(x) && width(y) && v.is_leaf_factory_loan())
    }

    pub(crate) fn is_leaf_factory(&self) -> bool {
        matches!(self, Self::Struct(s) if s.is_synthetic() && Self::is_leaf_factory_fields(s.fields()))
    }

    pub(crate) fn is_entry_closure(&self) -> bool {
        self.is_leaf_factory()
            || self.is_entry_mapper_env()
            || matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
                if pointee.is_leaf_factory() || pointee.is_entry_mapper_env())
            || matches!(self, Self::Ref { mutability: Mutability::Mut, pointee }
                if pointee.is_entry_mapper_env())
    }

    /// The closure holds one shared loan of a branch accessor with a
    /// page lease reference, a count and an optional fixed key width.
    pub(crate) fn is_branch_env(&self) -> bool {
        matches!(self, Self::Struct(s)
            if s.synthetic.as_deref().is_some_and(|k| k.starts_with("anneal:closure:v1:"))
                && self.v2_layout() == Some((8, 3)) && s.layout().field_offsets() == [0]
                && matches!(s.fields(), [view] if view.is_reader_ref()))
    }

    /// The caller cannot project any of these flat cursor records.
    /// Both ranges borrow the same closure type. The middle Map
    /// takes shared page/key pairs and a zero-sized environment.
    pub(super) fn is_child_map(&self) -> bool {
        match self.slice_iterator_fields() {
            Some([range, Ty::Ref { mutability: Mutability::Shared, pointee }]) => {
                self.cursor_layout(24, &[0, 16])
                    && range.is_half_open_usize_range()
                    && pointee.is_branch_env()
            }
            Some([view, f]) => {
                self.cursor_layout(16, &[0, 16])
                    && view.record_slice_element().is_some_and(Ty::is_page_bound)
                    && f.is_empty_env()
            }
            _ => false,
        }
    }

    pub(super) fn is_child_chain(&self) -> bool {
        let Some([r, f, s, g, tail @ ..]) = self.slice_iterator_fields() else { return false };
        r.is_half_open_usize_range()
            && matches!(f, Ty::Ref { mutability: Mutability::Shared, pointee }
                if pointee.is_branch_env())
            && s.record_slice_element().is_some_and(Ty::is_page_bound)
            && g.is_empty_env()
            && match tail {
                [] => self.cursor_layout(40, &[0, 16, 24, 40]),
                [u, v] => u == r && v == f && self.cursor_layout(72, &[0, 16, 24, 40, 40, 56]),
                _ => false,
            }
    }

    pub(super) fn complete_child_chain(&self) -> bool {
        self.is_child_chain() && self.slice_iterator_fields().is_some_and(|f| f.len() == 6)
    }

    pub(super) fn child_key(&self) -> bool {
        matches!(self, Self::Option { elem } if elem.is_shared_bytes())
            || self.adt_option_payload().is_some_and(Ty::is_shared_bytes)
    }

    pub(super) fn child_fields(&self) -> Option<&[Self]> {
        let Self::Tuple { fields } = self else { return None };
        matches!(fields.as_slice(), [page, Self::Int(IntTy { width: IntWidth::I128, signed: false }), key]
            if page.is_integer_record() && key.child_key()).then_some(fields)
    }

    pub(super) fn child_option(&self) -> Option<&[Self]> {
        match self {
            Self::Option { elem } => elem.child_fields(),
            _ => None,
        }
    }

    pub(crate) fn is_branch_callback(&self) -> bool {
        matches!(self, Self::Ref { pointee, .. } if pointee.is_branch_env())
    }

    pub(crate) fn branch_mapper(&self) -> Option<&Ty> {
        match self.slice_iterator_fields()? {
            [range, f] if range.is_half_open_usize_range() && f.is_branch_env() => Some(f),
            _ => None,
        }
    }

    pub(crate) fn is_shared_query_env(&self) -> bool {
        let shared = |t: &Self, ty: Self| {
            matches!(t,
            Self::Ref { mutability: Mutability::Shared, pointee } if **pointee == ty)
        };
        matches!(self, Self::Struct(s) if s.is_synthetic() &&
            matches!(s.fields(), [flag, Self::Ref { mutability: Mutability::Shared, pointee },
                pos, key, value] if shared(flag, Self::Bool) &&
                    matches!(&**pointee, Self::OpaqueHandle(_)) &&
                    shared(pos, Self::Int(IntTy { width: IntWidth::Isize, signed: false })) &&
                    key.is_shared_bytes() && value.is_shared_bytes()))
    }

    pub(crate) fn is_query_ref(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if pointee.is_shared_query_env())
    }

    /// One shared lease plus range data. A false bool::then invocation
    /// has no destructor work. The callback takes the environment by value.
    pub(crate) fn is_guard_env(&self) -> bool {
        let lease = |t: &Self| {
            matches!(t, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::OpaqueHandle(_)))
        };
        matches!(self, Self::Struct(s) if s.is_synthetic() && matches!(s.fields(), [a, b]
            if lease(a) && b.is_half_open_usize_range() || lease(b) && a.is_half_open_usize_range()))
    }

    /// A frozen tree handle contains two service handles, an optional
    /// cached page and only plain data beyond those three fields.
    pub(crate) fn is_cached_reader(&self) -> bool {
        matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::Struct(s) if matches!(s.fields(),
                [Self::OpaqueHandle(_), Self::OpaqueHandle(_), slot, data @ ..]
                if matches!(slot.adt_option_payload(), Some(Self::OpaqueHandle(_)))
                    && data.iter().all(Self::is_supported_v2_data))))
    }

    /// A shared closure borrowing an immutable byte view and a
    /// lease. The callback receives one index and returns owned data.
    pub(crate) fn is_lease_mapper(&self) -> bool {
        matches!(self, Self::Struct(s) if s.is_synthetic()
            && s.layout().size() == 16 && s.layout().align_log2() == 3
            && s.layout().field_offsets() == [0, 8]
            && matches!(s.fields(), [view, Self::Ref { mutability: Mutability::Shared, pointee }]
                if view.is_shared_view_v2() && matches!(&**pointee, Self::OpaqueHandle(_))))
    }

    /// Mirror isLeaseGuardV2. A page lease or an owned byte buffer
    /// supplies the backing. No borrowed payload escapes the mapper.
    pub(crate) fn is_lease_guard(&self) -> bool {
        let Self::Struct(s) = self else { return false };
        let word = Self::Int(IntTy { width: IntWidth::Isize, signed: false });
        let [Self::AdtEnum(pages), start, size, Self::AdtEnum(_), Self::Unit] = s.fields() else {
            return false;
        };
        let lease = |ty: &Self| {
            matches!(ty, Self::Struct(s)
            if matches!(s.fields(), [Self::OpaqueHandle(_)]))
        };
        *start == word
            && *size == word
            && self.owned_lease_payload()
            && matches!(pages.variants(), [a, b, Self::Struct(bytes), d]
                if lease(a) && lease(b) && lease(d)
                    && matches!(bytes.fields(), [v] if v.is_byte_vec()))
    }

    pub(crate) fn is_lease_record(&self) -> bool {
        matches!(self, Self::OpaqueHandle(_))
    }

    pub(crate) fn lease_map_types<'a>(&'a self, dst: &'a Ty, env: &Ty) -> Option<(&'a Ty, &'a Ty)> {
        if !env.is_lease_mapper() {
            return None;
        }
        let inner = self.index_option_payload()?;
        let out = dst.adt_option_payload()?;
        (*inner == Self::Int(IntTy { width: IntWidth::Isize, signed: false })
            && out.is_lease_guard()
            && super::body::tb_option_input(dst, out))
        .then_some((inner, out))
    }

    pub(super) fn is_pair_cursor(&self) -> bool {
        matches!(self.slice_iterator_fields(), Some([Ty::Vec { elem }, Ty::Int(IntTy {
            width: IntWidth::Isize, signed: false,
        })]) if elem.is_cursor_element())
    }

    pub(crate) fn reversible_item(&self) -> Option<&Ty> {
        let [Ty::Vec { elem }, Ty::Int(IntTy { width: IntWidth::Isize, signed: false })] =
            self.slice_iterator_fields()?
        else {
            return None;
        };
        (elem.is_path_element() || elem.is_range_pair()).then_some(&**elem)
    }

    pub(crate) fn path_cursor_item(&self) -> Option<&Ty> {
        let [Ty::Vec { elem }, Ty::Int(IntTy { width: IntWidth::Isize, signed: false })] =
            self.slice_iterator_fields()?
        else {
            return None;
        };
        elem.is_path_element().then_some(&**elem)
    }

    pub(super) fn is_pair_local(&self) -> bool {
        // Enumerate over a borrowed replacement plan yields an index
        // and a shared reference to a range, carried in an immediate
        // Option until the loop reads the two fields.
        let item = match self {
            Self::Option { elem } => elem.as_ref(),
            _ => self,
        };
        let range = |t: &Self| {
            matches!(t, Self::Ref { mutability: Mutability::Shared, pointee }
                if pointee.is_half_open_usize_range())
        };
        range(self)
            // The last_mut().unwrap().len() receiver is a reborrow
            // of the slot that carries the mutable plan entry.
            || matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
                if matches!(&**pointee, Self::Ref { mutability: Mutability::Mut, pointee }
                    if pointee.is_half_open_usize_range()))
            || matches!(self, Self::Tuple { fields } if matches!(fields.as_slice(),
                [arg] if range(arg)))
            || matches!(item, Self::Tuple { fields } if matches!(fields.as_slice(),
                [Self::Int(IntTy { width: IntWidth::Isize, signed: false }), arg] if range(arg)))
            || self.is_child_map()
            || self.is_child_chain()
            || matches!(self, Ty::Ref { mutability: Mutability::Mut, pointee }
                if pointee.complete_child_chain())
            || self.is_ring_iter()
            || self.is_entry_map()
            || self.is_bound_iter()
            || self.is_frame_cursor()
            || self.path_cursor_item().is_some()
            || self.is_pair_cursor()
            || self.is_record_cursor()
            || matches!(self, Ty::Ref { mutability: Mutability::Mut, pointee }
                if pointee.path_cursor_item().is_some() || pointee.is_pair_cursor() || pointee.is_record_cursor())
    }

    pub(super) fn is_service_buffer_ref(&self) -> bool {
        matches!(self, Ty::Ref { pointee, .. } if pointee.is_service_buffer())
    }

    fn is_service_buffer_fields(fields: &[Self]) -> bool {
        let [data @ .., x, y] = fields else { return false };
        let handle = |t: &Self| {
            matches!(t, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::OpaqueHandle(_)))
        };
        let borrowed =
            |t: &Self| matches!(t, Self::Vec { elem } if elem.is_borrowing_vec_element());
        handle(x)
            && handle(y)
            && data.iter().filter(|t| borrowed(t)).count() == 1
            && data.iter().all(|t| borrowed(t) || t.is_owned_data())
    }

    pub(crate) fn is_service_buffer(&self) -> bool {
        matches!(self, Self::Struct(s) if s.synthetic.is_none() && Self::is_service_buffer_fields(s.fields()))
    }

    pub(crate) fn is_fresh_buffer(&self) -> bool {
        let Self::Struct(s) = self else { return false };
        let [data @ .., x, y] = s.fields() else { return false };
        let handle = |t: &Self| {
            matches!(t, Self::Ref { mutability: Mutability::Shared, pointee }
            if matches!(&**pointee, Self::Struct(s) if s.is_unread_storage()))
        };
        let borrowed =
            |t: &Self| matches!(t, Self::Vec { elem } if elem.is_borrowing_vec_element());
        s.synthetic.as_deref().is_some_and(|k| k.starts_with("anneal:field-view:v1:fresh:"))
            && handle(x)
            && handle(y)
            && data.iter().filter(|t| borrowed(t)).count() == 1
            && data.iter().all(|t| borrowed(t) || t.is_owned_data())
    }

    /// Two leases of the same nominal kind and a separator. The
    /// separator can own its bytes or share the input backing store.
    pub(crate) fn split_fields(fields: &[Self]) -> bool {
        matches!(fields, [a @ Self::OpaqueHandle(_), sep, b]
            if a == b && sep.is_byte_cow())
    }

    pub(crate) fn is_split_tuple(&self) -> bool {
        matches!(self, Self::Struct(s) if s.is_synthetic() && Self::split_fields(s.fields()))
    }

    pub(crate) fn is_split_result(&self) -> bool {
        self.adt_result_payloads().is_some_and(|(ok, err)| {
            ok.is_split_tuple() && err.is_owned_data() && !err.has_raw_ptr_tb()
        })
    }

    pub(crate) fn byte_tuple_tb(fields: &[Self]) -> bool {
        Self::byte_refs(fields)
            || matches!(fields, [first, tail @ ..]
                if first.byte_arc_move_record() && tail.iter().all(super::body::tb_option_data))
            || (fields.len() == 2 && fields.iter().all(Self::is_shared_bytes))
            || (fields.iter().any(Self::is_byte_cow)
                && fields.iter().all(|t| t.is_owned_data() || t.is_buffer_owner_tb()))
    }

    /// Local type admission under Profile v3 Tree Borrows
    /// (`Trusted.MirSemantics.isSupportedTbLocalTy`): the Profile v2 locals
    /// apart from those whose stored references only the sequential model
    /// follows ([`Self::needs_ref_holder_v2`]), and places of its own.
    pub fn is_supported_tb_local(&self) -> bool {
        if self.packs_pointer_tb() {
            return false;
        }
        if !self.opaque_error_storage_ok(false) {
            return self.is_status_ref()
                || matches!(self,
                Self::Ref { mutability: Mutability::Shared, pointee } if pointee.is_storage_error());
        }
        // isBufferRefTb admits the entry mapper through &mut only. The
        // body retained by a factory must pass this check even when no
        // captured consumer invokes it. Leaf factories still take &self.
        if matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
            if pointee.is_entry_mapper_env())
        {
            return false;
        }
        (self.is_supported_v2_local() && !self.needs_ref_holder_v2())
            || self.is_buffer_owner_tb()
            || self.is_txn_local()
            || self.is_split_loan()
            || self.is_pair_local()
            || self.is_query_ref()
            || self.is_seek_env()
            || self.is_cursor_env_ref()
            || matches!(self, Self::Ref { mutability: Mutability::Shared, pointee }
                if pointee.is_cursor_option())
            || matches!(self, Self::Ref { mutability: Mutability::Mut, pointee }
                if pointee.path_zip_element().is_some())
            || self.is_entry_closure()
            || self.is_branch_env()
            || self.branch_mapper().is_some()
            || self.is_branch_callback()
            || self.is_triple_byte_ref()
            || self.is_bound_comparison()
            || self.child_option().is_some()
            || self.child_fields().is_some()
            || match self {
                Self::Struct(_) => self.is_supported_tb_struct(),
                Self::AdtEnum(_) => self.is_supported_tb_struct_field(),
                Self::Option { elem } => match &**elem {
                    Self::Ref { .. }
                    | Self::RawPtr { .. }
                    | Self::Vec { .. }
                    | Self::Struct(_)
                    | Self::AdtEnum(_)
                    | Self::Option { .. } => !elem.is_owned_data() && elem.is_supported_tb_local(),
                    _ => false,
                },
                Self::Ref { mutability, pointee } => {
                    pointee.is_half_open_usize_range() || pointee.is_supported_tb_pointee()
                        || (*mutability == Mutability::Mut
                            && (pointee.is_service_buffer()
                                || matches!(&**pointee, Ty::Struct(s) if s.is_vector_view()))
                            && pointee.is_buffer_owner_tb())
                        || (*mutability == Mutability::Mut
                            && matches!(&**pointee, Ty::Vec { elem }
                                if elem.is_borrowing_vec_element() || elem.is_page_bound()))
                        || (*mutability == Mutability::Mut && pointee.is_buffer_cursor())
                        || (*mutability == Mutability::Mut
                            && matches!(pointee.slice_iterator_fields(), Some([Ty::Vec { elem }, _])
                                if elem.is_byte_pair()))
                        || (*mutability == Mutability::Shared
                            && (pointee.is_buffer_owner_tb()
                                || matches!(&**pointee, Ty::Slice { elem } if elem.is_byte_cow())))
                }
                // Slice indexing materializes the metadata of &raw const
                // *slice. The two-word range layout was checked at capture.
                Self::RawPtr { mutability: Mutability::Shared, pointee }
                    if matches!(&**pointee, Self::Slice { elem }
                        if elem.is_half_open_usize_range()) =>
                {
                    true
                }
                Self::RawPtr { pointee, .. } => {
                    pointee.is_supported_tb_pointee() && !pointee.has_heap_handle_v2()
                }
                _ => false,
            }
    }

    /// Look for a raw slice pointer to handles, including stored byte pairs,
    /// as in `Trusted.MirSemantics.tyHasHandleSlicePtrV2`. The local type
    /// check independently rejects the pointer to the borrowed pairs.
    pub(super) fn has_handle_slice_ptr_v2(&self) -> bool {
        match self {
            Self::RawPtr { pointee, .. } => {
                matches!(&**pointee, Self::Slice { elem } if elem.has_heap_handle_v2())
            }
            Self::Tuple { fields } => fields.iter().any(Self::has_handle_slice_ptr_v2),
            Self::Option { elem } | Self::UnsafeCell { inner: elem } => {
                elem.has_handle_slice_ptr_v2()
            }
            _ => false,
        }
    }

    /// Whether this type is or reaches a packed struct with a pointer that need
    /// not be at a multiple of the size of a pointer (matching
    /// `Trusted.MirSemantics.tyPacksPointerTb`). The payload of an enum variant
    /// is not visited here, but Lean tests it too. It is never packed, because
    /// `#[repr(packed)]` cannot apply to an enum, so its alignment is at least
    /// that of its fields.
    pub fn packs_pointer_tb(&self) -> bool {
        let is_pointer = |ty: &Self| ty.has_ref_v2() || ty.has_raw_ptr_v2() || ty.has_fn_ptr_v2();
        let pointer_align = TargetLayout::current().pointer_align_log2;
        let mut found = false;
        self.for_each_nested(&mut |ty| {
            if let Self::Struct(sty) = ty {
                found |= sty.layout().align_log2() < pointer_align
                    && sty.fields().iter().any(is_pointer);
            }
        });
        found
    }

    /// Whether a value of this type has drop glue, mirroring
    /// `Trusted.MirSemantics.tyNeedsDropV2`: `Vec`, `Box`, and `vec::Drain`
    /// always do (they implement `Drop`); tuples, structs, `Option`, ranges,
    /// and slices do when a component does; arrays do when their length is
    /// nonzero and their element does; every other type does not. Capture
    /// compares this with `rustc`'s `Ty::needs_drop` for every `Drop`
    /// terminator and refuses on disagreement, so a type with drop glue the
    /// model does not see (such as a `Drop` impl on a fieldless enum) fails
    /// closed.
    pub fn needs_drop_v2(&self) -> bool {
        match self {
            Self::Vec { .. }
            | Self::Box { .. }
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_) => true,
            Self::RecAdt { .. } | Self::RecSelf { .. } => true,
            Self::Tuple { fields } => fields.iter().any(Self::needs_drop_v2),
            Self::Struct(sty) => {
                self.drain_item().is_some() || sty.fields().iter().any(Self::needs_drop_v2)
            }
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::needs_drop_v2),
            Self::Array { elem, len } => *len != 0 && elem.needs_drop_v2(),
            Self::Slice { elem }
            | Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::UnsafeCell { inner: elem } => elem.needs_drop_v2(),
            Self::Atomic { .. } => false,
            Self::Bool
            | Self::Char
            | Self::Str
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::Union(_) => false,
        }
    }

    /// Whether this type is a reference or a `Box` (which the aliasing models
    /// retag like a unique reference), or an `Option`, range, tuple, array,
    /// struct (recursive or not), or `Vec` containing one, mirroring
    /// `Trusted.MirSemantics.tyHasRefV2`.
    pub fn has_ref_v2(&self) -> bool {
        match self {
            // A `Vec`'s handle bytes are model-internal, so, like a `Box`, it
            // counts as a reference and may not share a body with raw
            // pointers (`Trusted.MirSemantics.tyHasRefV2`).
            Self::Ref { .. } | Self::Box { .. } | Self::Vec { .. } => true,
            Self::Array { elem, .. } => elem.has_ref_v2(),
            Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem } => elem.has_ref_v2(),
            Self::Tuple { fields } => fields.iter().any(Self::has_ref_v2),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_ref_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::has_ref_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_ref_v2),
            Self::RecAdt { defn, .. } => defn.has_ref_v2(),
            Self::UnsafeCell { inner } => inner.has_ref_v2(),
            Self::Atomic { .. } => false,
            // A back edge is under a `Box` or `Vec` of its binder, already
            // counted.
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter => false,
        }
    }

    /// Whether this type is a raw pointer or an `Option`, range, tuple, array,
    /// struct (recursive or not), `Vec`, or `Box` containing one, mirroring
    /// `Trusted.MirSemantics.tyHasRawPtrV2`.
    pub fn has_raw_ptr_v2(&self) -> bool {
        match self {
            Self::RawPtr { .. } => true,
            Self::Array { elem, .. } => elem.has_raw_ptr_v2(),
            Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem } => elem.has_raw_ptr_v2(),
            Self::Tuple { fields } => fields.iter().any(Self::has_raw_ptr_v2),
            Self::Vec { elem } => elem.has_raw_ptr_v2(),
            Self::Box { pointee } => pointee.has_raw_ptr_v2(),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_raw_ptr_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::has_raw_ptr_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_raw_ptr_v2),
            Self::RecAdt { defn, .. } => defn.has_raw_ptr_v2(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.has_raw_ptr_v2(),
            // A back edge stands for its enclosing binder, whose `defn` is
            // scanned by the `RecAdt` arm.
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::Ref { .. }
            | Self::Slice { .. }
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter => false,
        }
    }

    /// Whether this type is or contains a two-level `&&T` reference,
    /// mirroring `Trusted.MirSemantics.tyHasNestedRefV2`.
    pub fn has_nested_ref_v2(&self) -> bool {
        match self {
            Self::Ref { pointee, .. } => {
                matches!(pointee.as_ref(), Self::Ref { .. })
                    || matches!(pointee.as_ref(), Self::Option { elem }
                        if matches!(elem.as_ref(), Self::Ref { .. }))
            }
            Self::Tuple { fields } => fields.iter().any(Self::has_nested_ref_v2),
            Self::Struct(st) => st.fields().iter().any(Self::has_nested_ref_v2),
            Self::AdtEnum(adt) => adt.variants().iter().any(Self::has_nested_ref_v2),
            Self::Array { elem, .. } => elem.has_nested_ref_v2(),
            Self::Option { elem } => elem.has_nested_ref_v2(),
            Self::UnsafeCell { inner } => inner.has_nested_ref_v2(),
            _ => false,
        }
    }

    /// Whether this type has the shape of `core::num::TryFromIntError`: a
    /// struct whose one field is a fieldless enum with the six discriminants
    /// of `core::num::IntErrorKind`, `0` to `5` (mirroring the destination
    /// type that `Trusted.MirSemantics.execIntTryFrom` requires).
    pub fn is_try_from_int_error(&self) -> bool {
        matches!(self, Self::Struct(sty) if matches!(
            sty.fields(),
            [Self::Enum(ety)] if ety.discriminants() == [0, 1, 2, 3, 4, 5]
        ))
    }

    /// Whether this type has the shape of `core::array::TryFromSliceError`: a
    /// struct whose one field is `()` (mirroring
    /// `Trusted.MirSemantics.isTryFromSliceErrorTyV2`).
    pub fn is_try_from_slice_error(&self) -> bool {
        matches!(self, Self::Struct(sty) if matches!(sty.fields(), [Self::Unit]))
    }

    /// Whether this type is the `Ok` payload of a slice-to-array conversion
    /// result: `&[T; N]` (shared) over sized ref-free elements `T`
    /// (`Trusted.MirSemantics.isSharedArrayRefTyV2`), or `[T; N]` over such
    /// elements that is also plain data
    /// (`Trusted.MirSemantics.isSupportedV2DataTy`).
    pub fn is_slice_to_array_target(&self) -> bool {
        match self {
            Self::Ref { mutability: Mutability::Shared, pointee } => {
                matches!(&**pointee, Self::Array { elem, .. } if elem.is_sized_no_ref())
            }
            Self::Array { elem, .. } => elem.is_sized_no_ref() && self.is_supported_v2_data(),
            _ => false,
        }
    }

    /// For a payload enum with the shape of `Result<T, E>` (two variants with
    /// one field each), `(T, E)` (`Trusted.MirSemantics.adtResultShapeV2`).
    pub fn adt_result_payloads(&self) -> Option<(&Ty, &Ty)> {
        let Self::AdtEnum(aty) = self else {
            return None;
        };
        match aty.variants() {
            [Self::Struct(ok), Self::Struct(err)]
                if ok.fields().len() == 1 && err.fields().len() == 1 =>
            {
                Some((&ok.fields()[0], &err.fields()[0]))
            }
            _ => None,
        }
    }

    /// For a `ControlFlow<B, C>`-shaped payload enum (two variants with one
    /// field each, `Continue(C)` first), `(C, B)`
    /// (`Trusted.MirSemantics.adtControlFlowV2`).
    pub fn adt_control_flow_payloads(&self) -> Option<(&Ty, &Ty)> {
        self.adt_result_payloads()
    }

    /// For a payload enum with the shape of `Option<T>` (variant 0 without
    /// fields, variant 1 with one field), `T`
    /// (`Trusted.MirSemantics.adtOptionShapeV2`).
    pub fn adt_option_payload(&self) -> Option<&Ty> {
        let Self::AdtEnum(aty) = self else {
            return None;
        };
        match aty.variants() {
            [Self::Struct(none), Self::Struct(some)]
                if none.fields().is_empty() && some.fields().len() == 1 =>
            {
                some.fields().first()
            }
            _ => None,
        }
    }

    /// Whether a stored element can reach further allocations through
    /// owned buffers, service handles or a stored byte pair. Mirrors
    /// `Trusted.MirSemantics.tyHasHeapHandleV2`.
    pub fn has_heap_handle_v2(&self) -> bool {
        match self {
            Self::Vec { .. }
            | Self::Box { .. }
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_) => true,
            Self::Array { elem, .. } | Self::Option { elem } => elem.has_heap_handle_v2(),
            Self::Tuple { fields } => fields.iter().any(Self::has_heap_handle_v2),
            Self::Struct(sty) => {
                sty.is_stored_byte_pair() || sty.fields().iter().any(Self::has_heap_handle_v2)
            }
            Self::Union(uty) => uty.fields().iter().any(Self::has_heap_handle_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_heap_handle_v2),
            Self::RecAdt { defn, .. } => defn.has_heap_handle_v2(),
            Self::UnsafeCell { inner } => inner.has_heap_handle_v2(),
            _ => false,
        }
    }

    /// Whether this type contains a raw pointer anywhere inside it, including
    /// behind references and slices, mirroring
    /// `Trusted.MirSemantics.tyHasRawPtrTb`.
    pub fn has_raw_ptr_tb(&self) -> bool {
        match self {
            Self::RawPtr { .. } => true,
            Self::Ref { pointee, .. } | Self::Box { pointee } => pointee.has_raw_ptr_tb(),
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Vec { elem } => elem.has_raw_ptr_tb(),
            Self::Tuple { fields } => fields.iter().any(Self::has_raw_ptr_tb),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_raw_ptr_tb),
            Self::Union(uty) => uty.fields().iter().any(Self::has_raw_ptr_tb),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_raw_ptr_tb),
            Self::RecAdt { defn, .. } => defn.has_raw_ptr_tb(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.has_raw_ptr_tb(),
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter => false,
        }
    }

    /// Whether this type is or reaches a `Vec`/`Box` handle anywhere inside it,
    /// including behind references, raw pointers, and slices, mirroring
    /// `Trusted.MirSemantics.tyHasHeapHandleTb`.
    pub fn has_heap_handle_tb(&self) -> bool {
        match self {
            Self::Vec { .. }
            | Self::Box { .. }
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_) => true,
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } => {
                pointee.has_heap_handle_tb()
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem } => elem.has_heap_handle_tb(),
            Self::Tuple { fields } => fields.iter().any(Self::has_heap_handle_tb),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_heap_handle_tb),
            Self::Union(uty) => uty.fields().iter().any(Self::has_heap_handle_tb),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_heap_handle_tb),
            Self::RecAdt { defn, .. } => defn.has_heap_handle_tb(),
            Self::UnsafeCell { inner } => inner.has_heap_handle_tb(),
            Self::Atomic { .. } => false,
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RecSelf { .. }
            | Self::Str
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::OpaquePanicLocation
            | Self::FmtFormatter => false,
        }
    }

    /// Whether this type is or reaches an owner next to which a run may not use
    /// raw pointers: a `Box`, an opaque owner, a `Vec` whose elements are not
    /// plain owned data, a type of the library with a `Vec` that promises more
    /// about it, such as a `String` or a `VecDeque`, a `vec::Drain`, or a byte
    /// `Cow`, mirroring `Trusted.MirSemantics.tyHasBoxTb`.
    pub fn has_box_tb(&self) -> bool {
        let mut found = false;
        self.for_each_nested(&mut |ty| {
            found |= match ty {
                Self::Box { .. } | Self::OpaqueBoxedError | Self::OpaqueHandle(_) => true,
                Self::Vec { elem } => !elem.is_owned_data(),
                Self::Struct(sty) => {
                    let program_struct =
                        sty.lean_data_id() <= u64::from(u32::MAX) || sty.is_vector_view();
                    !program_struct && sty.fields().iter().any(Self::has_heap_handle_v2)
                        || ty.drain_item().is_some()
                }
                ty => ty.is_byte_cow(),
            }
        });
        found
    }

    /// Whether this type is or reaches a byte `Arc` ([`Self::is_byte_arc`]).
    pub(super) fn has_byte_arc(&self) -> bool {
        let mut found = false;
        self.for_each_nested(&mut |ty| found |= ty.is_byte_arc());
        found
    }

    /// Whether this type contains any `DynTrait` or `DynMetadata`, mirroring
    /// `Trusted.MirSemantics.tyHasDynV2`.
    pub fn has_dyn_v2(&self) -> bool {
        match self {
            Self::DynTrait { .. } | Self::DynMetadata { .. } => true,
            Self::Tuple { fields } => fields.iter().any(Self::has_dyn_v2),
            Self::Struct(sty) => sty.fields().iter().any(Self::has_dyn_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::has_dyn_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::has_dyn_v2),
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                pointee.has_dyn_v2()
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Vec { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem } => elem.has_dyn_v2(),
            Self::RecAdt { defn, .. } => defn.has_dyn_v2(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.has_dyn_v2(),
            Self::Bool
            | Self::Char
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RecSelf { .. } => false,
        }
    }

    /// Record every `trait_id` referenced by any `DynTrait` or `DynMetadata`
    /// occurring inside this type, mirroring
    /// `Trusted.MirSemantics.tyDynTraitIdsAdmittedV2`.
    pub fn collect_dyn_trait_ids(&self, out: &mut BTreeSet<u32>) {
        match self {
            Self::DynTrait { trait_id } | Self::DynMetadata { trait_id } => {
                out.insert(*trait_id);
            }
            Self::Tuple { fields } => {
                for field in fields {
                    field.collect_dyn_trait_ids(out);
                }
            }
            Self::Struct(sty) => {
                for field in sty.fields() {
                    field.collect_dyn_trait_ids(out);
                }
            }
            Self::Union(uty) => {
                for field in uty.fields() {
                    field.collect_dyn_trait_ids(out);
                }
            }
            Self::AdtEnum(aty) => {
                for variant in aty.variants() {
                    variant.collect_dyn_trait_ids(out);
                }
            }
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                pointee.collect_dyn_trait_ids(out);
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Vec { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => elem.collect_dyn_trait_ids(out),
            Self::RecAdt { defn, .. } => defn.collect_dyn_trait_ids(out),
            Self::Bool
            | Self::Char
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::RecSelf { .. } => {}
        }
    }

    /// Whether this type is structurally inhabited in Profile v2, mirroring
    /// `Trusted.MirSemantics.isInhabitedV2Ty`.
    pub fn is_inhabited_v2(&self) -> bool {
        match self {
            Self::Bool
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Char
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::Ordering
            | Self::Unit
            | Self::DynMetadata { .. }
            | Self::RecSelf { .. }
            | Self::Option { .. }
            | Self::RawPtr { .. }
            | Self::Vec { .. } => true,
            Self::Simd { elem, lanes, align_log2 } => simd_admitted(*elem, *lanes, *align_log2),
            Self::Never
            | Self::Str
            | Self::FmtFormatter
            | Self::Slice { .. }
            | Self::DynTrait { .. } => false,
            Self::Enum(_) => true,
            Self::OverflowPair(_) => true,
            Self::Array { elem, len } => *len == 0 || elem.is_inhabited_v2(),
            Self::Tuple { fields } => fields.iter().all(Self::is_inhabited_v2),
            Self::Struct(sty) => sty.fields().iter().all(Self::is_inhabited_v2),
            Self::Union(uty) => uty.fields().iter().any(Self::is_inhabited_v2),
            Self::AdtEnum(aty) => aty.variants().iter().any(Self::is_inhabited_v2),
            Self::RecAdt { defn, .. } => defn.is_inhabited_v2(),
            Self::UnsafeCell { inner } | Self::Atomic { inner } => inner.is_inhabited_v2(),
            Self::Ref { mutability, pointee } => match &**pointee {
                Self::Slice { .. } | Self::Str | Self::DynTrait { .. } => true,
                Self::FmtFormatter => *mutability == Mutability::Mut,
                other => other.is_inhabited_v2(),
            },
            Self::Box { pointee } => match &**pointee {
                Self::Slice { .. } => true,
                other => other.is_inhabited_v2(),
            },
            Self::RangeTo { elem } | Self::RangeFrom { elem } | Self::Range { elem } => {
                matches!(
                    &**elem,
                    Self::Int(IntTy { width: IntWidth::Isize, signed: false })
                )
            }
        }
    }

    /// Whether this type is an admissible concrete receiver behind a
    /// `VTableDesc`, mirroring `Trusted.MirSemantics.isDynV2ConcreteTyCore`.
    pub fn is_dyn_v2_concrete_ty(&self) -> bool {
        (self.is_supported_v2_pointee() || self.is_owned_data())
            && !self.has_dyn_v2()
            && self.is_sized()
            && self.is_inhabited_v2()
            && self.rec_ty_wf(None)
    }

    /// Whether this type uses Profile v2 extensions.
    pub fn is_profile_v2(&self) -> bool {
        match self {
            Self::Tuple { .. }
            | Self::Ref { .. }
            | Self::RawPtr { .. }
            | Self::Slice { .. }
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::Array { .. }
            | Self::Vec { .. }
            | Self::Box { .. }
            | Self::Struct(_)
            | Self::Union(_)
            | Self::RangeTo { .. }
            | Self::RangeFrom { .. }
            | Self::Range { .. }
            | Self::Option { .. }
            | Self::RecAdt { .. }
            | Self::RecSelf { .. }
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::AdtEnum(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::UnsafeCell { .. }
            | Self::Atomic { .. } => true,
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::Enum(_)
            | Self::OverflowPair(_) => false,
        }
    }

    /// Record every nominal [`EnumTy::id`] embedded in this type.
    ///
    /// Keep the match exhaustive so any future compound type variant must
    /// recurse into its constituent types rather than hiding an enum key from
    /// collision checks.
    pub fn collect_enum_ids(&self, out: &mut BTreeSet<u32>) {
        self.for_each_nested(&mut |ty| match ty {
            Self::Enum(ety) => match &ety.instance {
                Some((_, def)) => {
                    out.insert(*def);
                }
                None if ety.local => {
                    out.insert(ety.id());
                }
                None => {}
            },
            Self::AdtEnum(aty) => match &aty.instance {
                Some((_, def)) => {
                    out.insert(*def);
                }
                None if aty.local => {
                    out.insert(aty.layout().id());
                }
                None => {}
            },
            _ => {}
        });
    }

    /// Collect every enum embedded in this type whose id is not a nominal
    /// definition key: generic crate-local fieldless or payload enum
    /// instantiations and sysroot payload instantiations such as
    /// `Result<T, E>`.
    pub fn collect_keyed_enums(&self, out: &mut Vec<KeyedEnum>) {
        self.for_each_nested(&mut |ty| match ty {
            Self::Enum(ety) if ety.instance.is_some() || !ety.local => {
                out.push(KeyedEnum::Fieldless(ety.clone()));
            }
            Self::AdtEnum(aty) if aty.instance.is_some() || !aty.local => {
                out.push(KeyedEnum::Payload((**aty).clone()));
            }
            _ => {}
        });
    }

    /// Well-formedness of self-recursive structs, mirroring
    /// `Trusted.MirSemantics.recTyWfV2`: `scope` is the id of the innermost
    /// enclosing [`Self::RecAdt`]. Every [`Self::RecSelf`] must be the direct
    /// pointee of a `Box` or `Vec` (possibly inside `Option`) and name the
    /// innermost binder, so each type is closed and a binder's definition
    /// mentions no outer binder; a binder must not rebind an enclosing id, and
    /// its definition must be the struct or payload enum with layout id equal
    /// to its id.
    pub fn rec_ty_wf(&self, scope: Option<u32>) -> bool {
        match self {
            Self::RecSelf { .. } => false,
            Self::Box { pointee: inner } | Self::Vec { elem: inner } => match &**inner {
                Self::RecSelf { id } => scope == Some(*id),
                other => other.rec_ty_wf(scope),
            },
            Self::RecAdt { id, defn } => {
                scope != Some(*id)
                    && match &**defn {
                        Self::Struct(sty) => sty.layout().id() == *id,
                        Self::AdtEnum(aty) => aty.layout().id() == *id,
                        _ => false,
                    }
                    && defn.rec_ty_wf(Some(*id))
            }
            Self::Tuple { fields } => fields.iter().all(|t| t.rec_ty_wf(scope)),
            Self::Struct(sty) => sty.fields().iter().all(|t| t.rec_ty_wf(scope)),
            Self::Union(uty) => uty.fields().iter().all(|t| t.rec_ty_wf(scope)),
            Self::AdtEnum(aty) => aty.variants().iter().all(|t| t.rec_ty_wf(scope)),
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } => pointee.rec_ty_wf(scope),
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => elem.rec_ty_wf(scope),
            Self::Bool
            | Self::Char
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. } => true,
        }
    }

    /// Replace every [`Self::RecSelf`] `id` by `r`, leaving nested binders
    /// unchanged (`Trusted.MirSemantics.substRecSelfV2`).
    pub(super) fn subst_rec_self(&self, id: u32, r: &Ty) -> Ty {
        let sub = |t: &Ty| Box::new(t.subst_rec_self(id, r));
        match self {
            Self::RecSelf { id: j } if *j == id => r.clone(),
            Self::Tuple { fields } => {
                Self::Tuple { fields: fields.iter().map(|t| t.subst_rec_self(id, r)).collect() }
            }
            Self::Ref { mutability, pointee } => {
                Self::Ref { mutability: *mutability, pointee: sub(pointee) }
            }
            Self::RawPtr { mutability, pointee } => {
                Self::RawPtr { mutability: *mutability, pointee: sub(pointee) }
            }
            Self::Slice { elem } => Self::Slice { elem: sub(elem) },
            Self::Array { elem, len } => Self::Array { elem: sub(elem), len: *len },
            Self::Vec { elem } => Self::Vec { elem: sub(elem) },
            Self::Box { pointee } => Self::Box { pointee: sub(pointee) },
            Self::RangeTo { elem } => Self::RangeTo { elem: sub(elem) },
            Self::RangeFrom { elem } => Self::RangeFrom { elem: sub(elem) },
            Self::Range { elem } => Self::Range { elem: sub(elem) },
            Self::Option { elem } => Self::Option { elem: sub(elem) },
            Self::UnsafeCell { inner } => Self::UnsafeCell { inner: sub(inner) },
            Self::Atomic { inner } => Self::Atomic { inner: sub(inner) },
            Self::Struct(sty) => Self::Struct(StructTy {
                layout: sty.layout.clone(),
                fields: sty.fields.iter().map(|t| t.subst_rec_self(id, r)).collect(),
                synthetic: sty.synthetic.clone(),
                instance_def: sty.instance_def,
            }),
            Self::Union(uty) => Self::Union(UnionTy {
                layout: uty.layout.clone(),
                fields: uty.fields.iter().map(|t| t.subst_rec_self(id, r)).collect(),
                synthetic: uty.synthetic.clone(),
                instance_def: uty.instance_def,
            }),
            Self::AdtEnum(aty) => Self::AdtEnum(Box::new(AdtEnumTy {
                layout: aty.layout.clone(),
                local: aty.local,
                variants: aty.variants.iter().map(|t| t.subst_rec_self(id, r)).collect(),
                instance: aty.instance.clone(),
            })),
            other => other.clone(),
        }
    }

    /// One unfolding of a [`Self::RecAdt`]
    /// (`Trusted.MirSemantics.unfoldRecV2`): its definition with each back
    /// edge replaced by the closed binder.
    pub fn unfold_rec(&self) -> Option<Ty> {
        match self {
            Self::RecAdt { id, defn } => Some(defn.subst_rec_self(*id, self)),
            _ => None,
        }
    }

    /// The payload enum this type is, unfolding a recursive one so that its
    /// variants' back edges are the closed binder
    /// (`Trusted.MirSemantics.adtVariantsV2`).
    pub fn as_adt_enum(&self) -> Option<AdtEnumTy> {
        match self {
            Self::AdtEnum(aty) => Some((**aty).clone()),
            Self::RecAdt { .. } => match self.unfold_rec() {
                Some(Self::AdtEnum(aty)) => Some(*aty),
                _ => None,
            },
            _ => None,
        }
    }

    /// Walk this type for [`check_rec_tys`], mirroring
    /// `Trusted.MirSemantics.recAdmitWalkV2`: `scope` is the id of the
    /// innermost enclosing [`Self::RecAdt`]. Fail when this type is not
    /// well-formed ([`Self::rec_ty_wf`]), when a binder id has two different
    /// definitions, or when a binder id is also a plain layout id; otherwise
    /// record the definition of each binder id in `defs` and the layout ids
    /// of the structs and payload enums that do not head a binder's
    /// definition in `plain`. A binder's head and definition are checked only
    /// when its id is first recorded, in the binder's own scope; a binder
    /// whose id already has an equal definition is not walked again. A binder
    /// that rebinds the enclosing id is part of the definition being walked
    /// for that id, so it differs from it and fails as incoherent.
    pub(super) fn walk_rec_admit<'a>(
        &'a self,
        scope: Option<u32>,
        defs: &mut BTreeMap<u32, &'a Ty>,
        plain: &mut BTreeSet<u32>,
    ) -> Result<(), String> {
        let ill_formed = || Err(format!("ill-formed recursive type {self:?}"));
        match self {
            Self::RecSelf { .. } => ill_formed(),
            Self::Box { pointee: inner } | Self::Vec { elem: inner }
                if matches!(&**inner, Self::RecSelf { .. }) =>
            {
                if matches!(&**inner, Self::RecSelf { id } if scope == Some(*id)) {
                    Ok(())
                } else {
                    ill_formed()
                }
            }
            Self::RecAdt { id, defn } => {
                if plain.contains(id) {
                    return Err(format!(
                        "recursive type id {id} is reused by a plain struct or payload enum"
                    ));
                }
                if let Some(first) = defs.get(id) {
                    if **first != **defn {
                        return Err(format!("recursive type {id} has two different definitions"));
                    }
                    return Ok(());
                }
                defs.insert(*id, defn);
                match &**defn {
                    Self::Struct(sty) if sty.layout().id() == *id => {
                        for field in sty.fields() {
                            field.walk_rec_admit(Some(*id), defs, plain)?;
                        }
                        Ok(())
                    }
                    Self::AdtEnum(aty) if aty.layout().id() == *id => {
                        for variant in aty.variants() {
                            variant.walk_rec_admit(Some(*id), defs, plain)?;
                        }
                        Ok(())
                    }
                    _ => ill_formed(),
                }
            }
            Self::OpaqueHandle(l) => Self::record_plain_id(l.id(), defs, plain),
            Self::Struct(sty) => {
                Self::record_plain_id(sty.layout().id(), defs, plain)?;
                for field in sty.fields() {
                    field.walk_rec_admit(scope, defs, plain)?;
                }
                Ok(())
            }
            Self::Union(uty) => {
                Self::record_plain_id(uty.layout().id(), defs, plain)?;
                for field in uty.fields() {
                    field.walk_rec_admit(scope, defs, plain)?;
                }
                Ok(())
            }
            Self::Tuple { fields } => {
                for field in fields {
                    field.walk_rec_admit(scope, defs, plain)?;
                }
                Ok(())
            }
            Self::AdtEnum(aty) => {
                Self::record_plain_id(aty.layout().id(), defs, plain)?;
                for variant in aty.variants() {
                    variant.walk_rec_admit(scope, defs, plain)?;
                }
                Ok(())
            }
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                pointee.walk_rec_admit(scope, defs, plain)
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Vec { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => elem.walk_rec_admit(scope, defs, plain),
            Self::Bool
            | Self::Char
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. } => Ok(()),
        }
    }

    /// Record the plain layout id `id` for [`Self::walk_rec_admit`],
    /// failing when a binder already uses it.
    pub(super) fn record_plain_id(
        id: u32,
        defs: &BTreeMap<u32, &Ty>,
        plain: &mut BTreeSet<u32>,
    ) -> Result<(), String> {
        if defs.contains_key(&id) {
            return Err(format!(
                "recursive type id {id} is reused by a plain struct or payload enum"
            ));
        }
        plain.insert(id);
        Ok(())
    }

    /// Record every nominal [`StructLayout::id`] embedded in this type, and
    /// the definition key of every generic struct instantiation.
    pub fn collect_struct_ids(&self, out: &mut BTreeSet<u32>) {
        self.for_each_nested(&mut |ty| {
            if let Self::OpaqueHandle(l) = ty {
                out.insert(l.id());
            } else if let Self::Struct(sty) = ty {
                if let Some(def) = sty.instance_def {
                    out.insert(def);
                } else if !sty.is_synthetic() {
                    out.insert(sty.layout().id());
                }
            } else if let Self::Union(uty) = ty {
                if let Some(def) = uty.instance_def {
                    out.insert(def);
                } else if !uty.is_synthetic() {
                    out.insert(uty.layout().id());
                }
            }
        });
    }

    /// Collect every synthetic (non-local) union embedded in this type.
    pub fn collect_synthetic_unions(&self, out: &mut Vec<UnionTy>) {
        self.for_each_nested(&mut |ty| {
            if let Self::Union(uty) = ty
                && uty.is_synthetic()
            {
                out.push(uty.clone());
            }
        });
    }

    /// Collect every synthetic (non-local) struct embedded in this type.
    pub fn collect_synthetic_structs(&self, out: &mut Vec<StructTy>) {
        self.for_each_nested(&mut |ty| {
            if let Self::Struct(sty) = ty
                && sty.is_synthetic()
            {
                out.push(sty.clone());
            }
        });
    }

    /// A reference type parameter can occur solely as PhantomData.
    /// Check the complete lowered representation, including nested
    /// enum payloads, rather than inferring storage from that parameter.
    pub(crate) fn owned_lease_payload(&self) -> bool {
        let mut handle = false;
        let mut pointer = false;
        self.for_each_nested(&mut |part| {
            handle |= matches!(part, Ty::OpaqueHandle(_));
            pointer |= matches!(part, Ty::Ref { .. } | Ty::RawPtr { .. });
        });
        handle && !pointer && self.is_owned_data()
    }

    pub(crate) fn contains_stub_handle(&self, token: &Ty) -> bool {
        let mut found = false;
        self.for_each_nested(&mut |part| {
            found |= part == token && matches!(part, Self::OpaqueHandle(_))
        });
        found
    }

    /// Visit this type and every type nested inside it, in pre-order.
    pub(super) fn for_each_nested(&self, f: &mut dyn FnMut(&Ty)) {
        f(self);
        match self {
            Self::Tuple { fields } => {
                for field in fields {
                    field.for_each_nested(f);
                }
            }
            Self::Struct(sty) => {
                for field in sty.fields() {
                    field.for_each_nested(f);
                }
            }
            Self::Union(uty) => {
                for field in uty.fields() {
                    field.for_each_nested(f);
                }
            }
            // A variant's payload struct is not a nominal struct, so only its
            // fields are visited.
            Self::AdtEnum(aty) => {
                for variant in aty.variants() {
                    if let Self::Struct(sty) = variant {
                        for field in sty.fields() {
                            field.for_each_nested(f);
                        }
                    }
                }
            }
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                pointee.for_each_nested(f);
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Vec { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => {
                elem.for_each_nested(f);
            }
            Self::RecAdt { defn, .. } => {
                defn.for_each_nested(f);
            }
            Self::RecSelf { .. } => {}
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. }
            | Self::Enum(_)
            | Self::OverflowPair(_)
            | Self::DynTrait { .. }
            | Self::DynMetadata { .. } => {}
        }
    }

    pub fn ast_nodes(&self) -> usize {
        match self {
            Self::Bool
            | Self::Char
            | Self::Ordering
            | Self::Unit
            | Self::Never
            | Self::Str
            | Self::OpaqueBoxedError
            | Self::OpaqueHandle(_)
            | Self::OpaquePanicLocation
            | Self::FmtFormatter
            | Self::Int(_)
            | Self::NonZero(_)
            | Self::Float { .. }
            | Self::Simd { .. }
            | Self::FnDef { .. }
            | Self::FnPtr { .. } => 1,
            Self::OverflowPair(_) => 3,
            Self::Enum(ety) => 1 + ety.discriminants.len(),
            Self::Tuple { fields } => 1 + fields.iter().map(Self::ast_nodes).sum::<usize>(),
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                1 + pointee.ast_nodes()
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::Option { elem }
            | Self::Vec { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem } => 1 + elem.ast_nodes(),
            Self::Struct(st) => {
                1 + st.fields().len() + st.fields().iter().map(Self::ast_nodes).sum::<usize>()
            }
            Self::Union(ut) => {
                1 + ut.fields().len() + ut.fields().iter().map(Self::ast_nodes).sum::<usize>()
            }
            Self::RecAdt { defn, .. } => 2 + defn.ast_nodes(),
            Self::RecSelf { .. } => 2,
            Self::DynTrait { .. } | Self::DynMetadata { .. } => 2,
            Self::AdtEnum(aty) => {
                1 + aty.layout().discriminants().len()
                    + aty.variants().iter().map(Self::ast_nodes).sum::<usize>()
            }
        }
    }
}

/// Byte entry in immutable `.rodata` constant memory
/// (`Trusted.MirAst.RodataByte`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum RodataByte {
    Uninit,
    Init { byte: u8 },
}

/// Constant literal payload matching `Trusted.MirAst.ConstLit` 1-to-1.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ConstLit {
    ZeroSized,
    Scalar {
        #[serde(serialize_with = "serialize_u128_decimal")]
        bits: u128,
    },
    RodataBytes {
        bytes: Vec<RodataByte>,
    },
    RodataRef {
        bytes: Vec<RodataByte>,
        align_log2: u32,
        offset_bytes: usize,
        slice_len: Option<usize>,
    },
    /// Constant function pointer (`GlobalAlloc::Function` at offset `0`)
    /// resolving to captured body `Program::bodies[callee]`.
    FnPtr {
        callee: usize,
    },
}

/// Validate that `with_retag` is admitted for destination type `dst_ty`.
///
/// `lean.rs` renders `Rvalue::Use` without its retag flag, so the flag may be
/// erased only when [`Ty::is_retag_noop`] holds for the destination type
/// (retagging `Use` on reference-bearing types uses
/// [`super::Rvalue::UseRetag`]).
pub fn check_use_retag(dst_ty: &Ty, with_retag: bool) -> Result<(), String> {
    admit_retag(dst_ty.is_retag_noop(), with_retag)
}

/// Refuse erasing a `WithRetag::Yes` that could change the assigned value.
pub(super) fn admit_retag(retag_noop: bool, with_retag: bool) -> Result<(), String> {
    if with_retag && !retag_noop {
        return Err("retagging Use rvalues on reference-bearing types are unsupported".into());
    }
    Ok(())
}

/// Validate that an unprojected `PlaceMention` is an operational no-op for
/// `local_ty`.
///
/// `lean.rs` renders an unprojected [`super::Statement::PlaceMention`] as
/// `Trusted.MirAst.StatementKind.nop`, which is sound only when the place has
/// no projections (enforced in `extract.rs`) and its local type is `Sized`
/// (`local_to_place` neither loads memory nor checks liveness; unsized
/// [`Ty::Slice`] returns `false` from [`Ty::is_sized`]).
pub fn check_place_mention(local_ty: &Ty) -> Result<(), String> {
    admit_place_mention(local_ty.is_sized())
}

/// Refuse rendering a `PlaceMention` of an unsized local as a no-op.
pub(super) fn admit_place_mention(is_sized: bool) -> Result<(), String> {
    if !is_sized {
        return Err("PlaceMention on unsized locals is unsupported".into());
    }
    Ok(())
}

/// The byte size that `Trusted.MirSemantics.layoutOfTyV2` gives each type
/// [`niche_scalar_ranges`] walks through, or `None` for any other type (so the
/// walk refuses where the Lean one might not).
pub(super) fn niche_walk_size(ty: &Ty) -> Option<usize> {
    match ty {
        Ty::Bool => Some(1),
        Ty::Int(ity) => Some(ity.width.bits() as usize / 8),
        Ty::Struct(sty) => Some(sty.layout().size()),
        Ty::AdtEnum(aty) => Some(aty.layout().size()),
        Ty::Vec { .. } => Some(3 * TargetLayout::current().pointer_bytes()),
        Ty::Ref { pointee, .. } => {
            let words = if pointee.is_sized() { 1 } else { 2 };
            Some(words * TargetLayout::current().pointer_bytes())
        }
        // A niche-free `Option<int>`: a tag as wide as the alignment of the
        // integer, then the integer.
        Ty::Option { elem } => match &**elem {
            Ty::Int(ity) => Some(option_int_tag_size(*ity) + ity.width.bits() as usize / 8),
            _ => None,
        },
        _ => None,
    }
}

/// The byte size of the tag of a niche-free `Option<int>`
/// (`Trusted.MirSemantics.optionTagBytesV2`).
fn option_int_tag_size(ity: IntTy) -> usize {
    1 << TargetLayout::current().int_align_log2(ity.width)
}

/// The values the `w` bytes at offset `off` of any valid value of `ty` can
/// hold, as closed ranges, mirroring
/// `Trusted.MirSemantics.nicheScalarRangesV2`: a `bool`'s byte, the tag of a
/// niche-free `Option<int>`, a `Vec`'s capacity word (at most `isize::MAX`,
/// at offset `0` in the model's word order, [`check_vec_layout`]), the data
/// pointer of a reference, or those of the struct field that contains the
/// span. For a nested two-variant niche enum the empty variant adds its one
/// encoded niche, with a recursively checked payload. `None` otherwise.
pub(super) fn niche_scalar_ranges(ty: &Ty, off: usize, w: usize) -> Option<Vec<(u128, u128)>> {
    match ty {
        Ty::Bool => (off == 0 && w == 1).then(|| vec![(0, 1)]),
        Ty::Option { elem } if matches!(&**elem, Ty::Int(_)) => {
            let Ty::Int(ity) = &**elem else { return None };
            (off == 0 && w == option_int_tag_size(*ity)).then(|| vec![(0, 1)])
        }
        Ty::Vec { .. } => (off == 0 && w == TargetLayout::current().pointer_bytes())
            .then(|| vec![(0, IntWidth::Isize.mask() >> 1)]),
        // A reference is never null, and its data pointer comes first.
        Ty::Ref { .. } => (off == 0 && w == TargetLayout::current().pointer_bytes())
            .then(|| vec![(1, IntWidth::Isize.mask())]),
        Ty::AdtEnum(aty) => {
            let layout = aty.layout();
            let AdtTagEncoding::Niche { untagged: 1, first: 0, last: 0, start } = layout.encoding
            else {
                return None;
            };
            let [Ty::Struct(empty), payload] = aty.variants() else { return None };
            if !empty.fields().is_empty() || layout.tag_span() != (off, w) {
                return None;
            }
            let mut ranges = niche_scalar_ranges(payload, off, w)?;
            ranges.push((start, start));
            Some(ranges)
        }
        Ty::Struct(sty) => {
            for (&o, field) in sty.layout().field_offsets().iter().zip(sty.fields()) {
                let size = niche_walk_size(field)?;
                if o <= off && off + w <= o + size {
                    return niche_scalar_ranges(field, off - o, w);
                }
                if !(off + w <= o || o + size <= off) {
                    return None;
                }
            }
            None
        }
        _ => None,
    }
}

/// Whether every value in `ranges`, as the tag of the niche enum `layout`
/// with niche variants `first..=last` starting at tag `start`, decodes as
/// the untagged variant: outside the niche values and inside the tag's valid
/// range, both wrapping (`Trusted.MirSemantics.nicheRangesUntaggedV2`).
pub(super) fn niche_ranges_untagged(
    layout: &AdtEnumLayout,
    first: u32,
    last: u32,
    start: u128,
    ranges: &[(u128, u128)],
) -> bool {
    let bits = layout.tag.width.bits();
    if bits >= 128 || last < first {
        return false;
    }
    let m = 1u128 << bits;
    let (valid_start, valid_end) = layout.tag_valid_range();
    let rel = |base: u128, x: u128| if base <= x { x - base } else { x + m - base };
    ranges.iter().all(|&(lo, hi)| {
        lo <= hi
            && hi < m
            && start < m
            && valid_start < m
            && valid_end < m
            && u128::from(last - first) < rel(start, lo)
            && rel(start, lo) + (hi - lo) < m
            && rel(valid_start, lo) + (hi - lo) <= rel(valid_start, valid_end)
    })
}

/// Whether field `fi` of variant `vi` of the payload enum `aty`, of type
/// `field_ty`, may be borrowed mutably although the enum is niche-encoded,
/// mirroring `Trusted.MirSemantics.adtNicheFieldUntaggedV2`: `vi` is the
/// untagged variant, and the field either lies outside the tag, is a thin
/// reference that is exactly the tag of a null-niche enum (a valid reference
/// is never null, as in `Option<&mut T>`), or contains all of the tag with
/// every value a valid `field_ty` can leave there decoding as that variant.
pub(super) fn niche_field_untagged(aty: &AdtEnumTy, vi: usize, fi: usize, field_ty: &Ty) -> bool {
    let layout = aty.layout();
    let AdtTagEncoding::Niche { untagged, first, last, start } = layout.encoding else {
        return false;
    };
    if vi != untagged as usize {
        return false;
    }
    let Some(payload) = aty.variant(vi) else {
        return false;
    };
    let (Some(&off), Some(field)) =
        (payload.layout().field_offsets().get(fi), payload.fields().get(fi))
    else {
        return false;
    };
    if field != field_ty {
        return false;
    }
    if let Ty::Ref { pointee, .. } = field_ty
        && pointee.is_sized()
        && layout.tag_span() == (off, TargetLayout::current().pointer_bytes())
        && layout.tag.width == IntWidth::Isize
        && start == 0
        && first == last
    {
        return true;
    }
    let Some(size) = niche_walk_size(field_ty) else {
        return false;
    };
    let (tag_off, tag_w) = layout.tag_span();
    if size == 0 || tag_w == 0 || off + size <= tag_off || tag_off + tag_w <= off {
        return true;
    }
    off <= tag_off
        && tag_off + tag_w <= off + size
        && niche_scalar_ranges(field_ty, tag_off - off, tag_w)
            .is_some_and(|ranges| niche_ranges_untagged(layout, first, last, start, &ranges))
}

/// Whether [`niche_field_untagged`] admits a mutable borrow of field `fi` (of
/// type `field_ty`) of variant `vi` of `aty` only because a reference is never
/// null (`Trusted.MirSemantics.nicheFieldOnlySequentialV2`): the tag is the
/// data pointer of a wide reference, or of a reference in a struct. Only the
/// sequential model borrows such a field mutably. Every model borrows a thin
/// reference whose pointer is the tag.
pub(super) fn niche_field_only_sequential(
    aty: &AdtEnumTy,
    vi: usize,
    fi: usize,
    field_ty: &Ty,
) -> bool {
    let layout = aty.layout();
    let Some(&off) = aty.variant(vi).and_then(|v| v.layout().field_offsets().get(fi)) else {
        return false;
    };
    let (tag_off, tag_w) = layout.tag_span();
    let ref_holds_tag = off <= tag_off
        && matches!(niche_scalar_ranges(field_ty, tag_off - off, tag_w).as_deref(), Some([(1, _)]));
    let is_thin_ref = matches!(field_ty, Ty::Ref { pointee, .. } if pointee.is_sized())
        && layout.tag.width == IntWidth::Isize;
    ref_holds_tag && !is_thin_ref
}

/// Check the self-recursive struct and payload enum types in `tys`, mirroring
/// `Trusted.MirSemantics.programRecTysAdmittedV2`: every type is well-formed
/// ([`Ty::rec_ty_wf`]), all binders with the same id have the same
/// definition, and no plain struct or payload enum reuses a binder's layout
/// id.
pub fn check_rec_tys<'a>(tys: impl IntoIterator<Item = &'a Ty>) -> Result<(), String> {
    // Each binder is compared with the first one of its id and each distinct
    // definition is walked once, so this is near-linear in the total size of
    // `tys` with repeated definitions counted once; checking every binder
    // occurrence separately does not finish on Starnix eBPF's verifier.
    let mut defs = BTreeMap::new();
    let mut plain = BTreeSet::new();
    for ty in tys {
        ty.walk_rec_admit(None, &mut defs, &mut plain)?;
    }
    Ok(())
}

/// Mirror `Trusted.MirSemantics.rodataAdtVariantDataOkV2`: return `true` when
/// `ty` is an owned payload enum (`Ty::AdtEnum` or `Ty::RecAdt` wrapping
/// `Ty::AdtEnum`) whose active variant decoded from provenance-free `bytes`
/// is heap-free owned data (zero heap handles and zero `RecSelf`, admitting
/// heap-free `Option` and nested payload-enum fields). The tag has the byte
/// order of the target.
pub(super) fn rodata_adt_variant_is_heap_free_owned(ty: &Ty, bytes: &[RodataByte]) -> bool {
    if !ty.is_owned_data() {
        return false;
    }
    let aty = match ty {
        Ty::AdtEnum(aty) => aty,
        Ty::RecAdt { defn, .. } => match &**defn {
            Ty::AdtEnum(aty) => aty,
            _ => return false,
        },
        _ => return false,
    };
    let layout = aty.layout();
    if layout.size() == 0 || bytes.len() != layout.size() {
        return false;
    }
    let variant_idx: Option<usize> = match layout.encoding() {
        AdtTagEncoding::Empty => None,
        AdtTagEncoding::Single => usize::try_from(layout.tag_valid_range().0).ok(),
        enc => {
            let tag_size = (layout.tag().width.bits() / 8) as usize;
            let end = match layout.tag_offset().checked_add(tag_size) {
                Some(e) if e <= bytes.len() => e,
                _ => return false,
            };
            let mut tag_bytes = Vec::with_capacity(tag_size);
            for b in &bytes[layout.tag_offset()..end] {
                let RodataByte::Init { byte } = b else {
                    return false;
                };
                tag_bytes.push(*byte);
            }
            let tag = super::TargetEndian::current().decode_uint(&tag_bytes);
            let (start_v, end_v) = layout.tag_valid_range();
            let in_range = if start_v <= end_v {
                tag >= start_v && tag <= end_v
            } else {
                tag >= start_v || tag <= end_v
            };
            match enc {
                AdtTagEncoding::Niche { untagged, first, last, start } => {
                    let mask = layout.tag().width.mask();
                    let rel = tag.wrapping_sub(start) & mask;
                    let span = (last as u128).saturating_sub(first as u128);
                    if rel <= span {
                        let cand = (first as u128) + rel;
                        if cand == untagged as u128 { None } else { usize::try_from(cand).ok() }
                    } else if in_range {
                        Some(untagged as usize)
                    } else {
                        None
                    }
                }
                AdtTagEncoding::Direct => {
                    if !in_range {
                        None
                    } else {
                        let discr = tag_bits_to_discr_bits(layout.tag(), layout.discr().width, tag);
                        layout.discriminants().iter().position(|&d| d == discr)
                    }
                }
                AdtTagEncoding::Empty | AdtTagEncoding::Single => unreachable!(),
            }
        }
    };
    variant_idx.and_then(|idx| aty.variant(idx)).is_some_and(|sty| {
        sty.fields().iter().all(|f| f.is_owned_data() && !f.has_heap_handle_v2())
    })
}

/// Whether `elem` may be the element type of a `.rodata` slice constant: an
/// integer or a struct of plain Profile v2 data (such as the
/// `&'static [Value]` tables of zlib-rs's `StaticTreeDesc`), whose bytes
/// `Trusted.MirSemantics.refValidInMem` validates element by element.
fn rodata_slice_elem_ok(elem: &Ty) -> bool {
    match elem {
        Ty::Int(_) => true,
        Ty::Struct(_) => elem.is_supported_v2_data(),
        _ => false,
    }
}

/// Check that `span_bytes` bytes at `offset_bytes` lie within a `.rodata`
/// allocation of `alloc_len` bytes aligned to `2^alloc_align_log2`, at an
/// offset aligned to `2^elem_align_log2`.
fn check_rodata_ref_span(
    alloc_len: usize,
    alloc_align_log2: u32,
    offset_bytes: usize,
    span_bytes: usize,
    elem_align_log2: u32,
) -> Result<(), String> {
    let end = offset_bytes
        .checked_add(span_bytes)
        .ok_or_else(|| "rodata slice offset overflow".to_string())?;
    if end > alloc_len {
        return Err(format!(
            "rodata slice range [{offset_bytes}..{end}) exceeds rodata size {alloc_len}"
        ));
    }
    let align_bytes = 1usize.checked_shl(elem_align_log2).unwrap_or(usize::MAX);
    if alloc_align_log2 < elem_align_log2 || offset_bytes % align_bytes != 0 {
        return Err("rodata slice reference is misaligned".into());
    }
    Ok(())
}

/// Validate a typed constant literal against `evalConstLit` / Profile v2
/// `.rodata` invariants.
pub fn validate_constant(ty: &Ty, lit: &ConstLit) -> Result<(), String> {
    match (ty, lit) {
        (Ty::Unit, ConstLit::ZeroSized) => Ok(()),
        (
            Ty::Unit,
            ConstLit::Scalar { .. }
            | ConstLit::RodataBytes { .. }
            | ConstLit::RodataRef { .. }
            | ConstLit::FnPtr { .. },
        ) => Err("zero-sized constant must use ZeroSized literal".into()),
        (Ty::Never, ConstLit::ZeroSized) => {
            Err("ZeroSized constant requires unit or zero-sized enum type".into())
        }
        (Ty::Never, _) => Err("the never type has no constants".into()),
        (Ty::OverflowPair(_), _) => Err("overflow-pair tuple constants are unsupported".into()),
        (Ty::Bool, ConstLit::Scalar { bits }) => {
            // `Scalar::to_bool` maps `0` and `1` to `false` and `true` and
            // raises `InvalidBool` for every other byte.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/value.rs#L344-L351
            if *bits <= 1 { Ok(()) } else { Err("invalid Boolean constant".into()) }
        }
        (Ty::Bool, _) => Err("boolean constant must use Scalar literal".into()),
        (Ty::Char, ConstLit::Scalar { bits }) => {
            if is_unicode_scalar(*bits) {
                Ok(())
            } else {
                Err(format!("invalid char constant {bits:#x}: outside Unicode scalar range"))
            }
        }
        (Ty::Char, _) => Err("char constant must use Scalar literal".into()),
        (Ty::Ordering, ConstLit::Scalar { bits }) => {
            // `core::cmp::Ordering` is `#[repr(i8)]` whose "three variants
            // `Less`/`Equal`/`Greater` remain `-1_i8`/`0_i8`/`+1_i8`
            // respectively" (`0xff`, `0`, `1` as 8-bit unsigned tags).
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L400-L415
            if matches!(*bits, 0 | 1 | 0xff) {
                Ok(())
            } else {
                Err(format!("invalid Ordering tag constant {bits:#x}"))
            }
        }
        (Ty::Ordering, _) => Err("Ordering constant must use Scalar literal".into()),
        (Ty::Int(ity), ConstLit::Scalar { bits }) => {
            if *bits > ity.width.mask() {
                return Err(format!(
                    "scalar constant {bits:#x} exceeds {}-bit width",
                    ity.width.bits()
                ));
            }
            Ok(())
        }
        (Ty::Int(_), _) => Err("integer constant must use Scalar literal".into()),
        (Ty::NonZero(ity), ConstLit::Scalar { bits }) => {
            if *bits > ity.width.mask() {
                return Err(format!(
                    "scalar constant {bits:#x} exceeds {}-bit width",
                    ity.width.bits()
                ));
            }
            if *bits == 0 {
                return Err("NonZero constant must be non-zero".into());
            }
            Ok(())
        }
        (Ty::NonZero(_), _) => Err("NonZero constant must use Scalar literal".into()),
        // A float constant is its exact IEEE 754 bit pattern; every pattern
        // (including every NaN payload) is a valid value.
        (Ty::Float { width }, ConstLit::Scalar { bits }) => {
            if *bits > width.bits_width().mask() {
                return Err(format!(
                    "scalar constant {bits:#x} exceeds {}-bit width",
                    width.bits_width().bits()
                ));
            }
            Ok(())
        }
        (Ty::Float { .. }, _) => Err("float constant must use Scalar literal".into()),
        (
            Ty::Simd { elem, lanes, align_log2 },
            ConstLit::RodataBytes { bytes },
        ) => {
            if !simd_admitted(*elem, *lanes, *align_log2) {
                return Err(format!("unadmitted SIMD constant type {ty:?}"));
            }
            let expected_size = lanes * elem.byte_size();
            if bytes.len() != expected_size {
                return Err(format!(
                    "SIMD constant byte length {} disagrees with layout size {expected_size}",
                    bytes.len()
                ));
            }
            Ok(())
        }
        (Ty::Simd { .. }, _) => Err("SIMD constant must use RodataBytes literal".into()),
        // A `FnDef` value is a zero-sized nominal item
        // (`ConstValue::ZeroSized`).
        (Ty::FnDef { .. }, ConstLit::ZeroSized) => Ok(()),
        (Ty::FnDef { .. }, _) => Err("fn item constant must use ZeroSized literal".into()),
        // A `FnPtr` constant is an opaque non-null pointer-sized scalar; null
        // (`0`) is invalid under Rust's function-pointer validity invariant.
        (Ty::FnPtr { .. }, ConstLit::Scalar { bits }) => {
            if *bits == 0 {
                return Err("null fn pointer constant is invalid".into());
            }
            if *bits > IntWidth::Isize.mask() {
                return Err(format!(
                    "scalar constant {bits:#x} exceeds {}-bit fn pointer width",
                    IntWidth::Isize.bits()
                ));
            }
            Ok(())
        }
        (Ty::FnPtr { .. }, ConstLit::FnPtr { .. }) => Ok(()),
        (Ty::FnPtr { .. }, _) => {
            Err("fn pointer constant must use Scalar or FnPtr literal".into())
        }
        // A zero-sized struct value is the compiler's `ZeroSized` constant
        // ("Only for ZSTs."), and every other struct constant is a by-value
        // byte image of its full layout size, padding included.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L38-L39
        (Ty::Struct(sty), ConstLit::ZeroSized) => {
            if sty.layout().size() == 0 {
                Ok(())
            } else {
                Err("ZeroSized constant requires a zero-sized struct type".into())
            }
        }
        // A struct owning a `Vec`/`Box` buffer would decode `rustc`'s byte
        // image under the model-internal handle encoding, so its constants
        // are refused (`Trusted.MirSemantics.evalOperandToSlotV2`).
        (Ty::Struct(_), ConstLit::RodataBytes { .. }) if !ty.is_supported_v2_data() => {
            Err("constant of a struct owning a heap buffer is unsupported".into())
        }
        (Ty::Struct(sty), ConstLit::RodataBytes { bytes }) => {
            let size = sty.layout().size();
            if size == 0 {
                return Err("zero-sized struct constant must use ZeroSized literal".into());
            }
            if bytes.len() != size {
                return Err(format!(
                    "struct constant byte length {} disagrees with layout size {size}",
                    bytes.len()
                ));
            }
            Ok(())
        }
        (Ty::Struct(_), _) => {
            Err("struct constant must use ZeroSized or RodataBytes literal".into())
        }
        (Ty::Union(uty), ConstLit::ZeroSized) => {
            if uty.layout().size() == 0 {
                Ok(())
            } else {
                Err("ZeroSized constant requires a zero-sized union type".into())
            }
        }
        (Ty::Union(_), ConstLit::RodataBytes { .. }) if !ty.is_supported_v2_data() => {
            Err("constant of a union outside the Profile v2 data fragment is unsupported".into())
        }
        (Ty::Union(uty), ConstLit::RodataBytes { bytes }) => {
            let size = uty.layout().size();
            if size == 0 {
                return Err("zero-sized union constant must use ZeroSized literal".into());
            }
            if bytes.len() != size {
                return Err(format!(
                    "union constant byte length {} disagrees with layout size {size}",
                    bytes.len()
                ));
            }
            Ok(())
        }
        (Ty::Union(_), _) => Err("union constant must use ZeroSized or RodataBytes literal".into()),
        // A zero-sized payload enum constant uses `ZeroSized`; every other
        // payload enum constant is its provenance-free byte image, decoded at
        // its type (`Trusted.MirSemantics.evalOperandToSlotV2`). A heap-owning
        // payload enum or recursive payload enum (`RecAdt(AdtEnum)`) is
        // admitted only when its active variant carries no heap handles or
        // `RecSelf` (`rodata_adt_variant_is_heap_free_owned`).
        (Ty::AdtEnum(aty), ConstLit::ZeroSized) => {
            if ty.has_heap_handle_v2() {
                return Err("constant of a payload enum owning a heap buffer is unsupported".into());
            }
            if aty.layout().encoding() == AdtTagEncoding::Empty {
                return Err("uninhabited payload enum has no constants".into());
            }
            if aty.layout().size() == 0 {
                Ok(())
            } else {
                Err("ZeroSized constant requires a zero-sized payload enum type".into())
            }
        }
        (Ty::AdtEnum(aty), ConstLit::RodataBytes { bytes }) => {
            let size = aty.layout().size();
            if size == 0 {
                return Err("zero-sized payload enum constant must use ZeroSized literal".into());
            }
            if bytes.len() != size {
                return Err(format!(
                    "payload enum constant byte length {} disagrees with layout size {size}",
                    bytes.len()
                ));
            }
            if !rodata_adt_variant_is_heap_free_owned(ty, bytes) {
                return Err("payload enum constant must select a heap-free owned variant".into());
            }
            Ok(())
        }
        (Ty::AdtEnum(_), _) => {
            Err("payload enum constant must use ZeroSized or RodataBytes literal".into())
        }
        (Ty::RecAdt { defn, .. }, ConstLit::RodataBytes { bytes })
            if matches!(&**defn, Ty::AdtEnum(_)) =>
        {
            if !rodata_adt_variant_is_heap_free_owned(ty, bytes) {
                return Err(
                    "recursive payload enum constant must select a heap-free variant".into()
                );
            }
            Ok(())
        }
        (Ty::RecAdt { .. } | Ty::RecSelf { .. }, _) => {
            Err("recursive struct constants are unsupported".into())
        }
        (Ty::Array { elem, .. }, ConstLit::RodataBytes { bytes }) => {
            if !elem.is_supported_v2_data() {
                return Err(format!("unsupported element type {elem:?} in array constant"));
            }
            let Some((expected_size, _)) = ty.v2_layout() else {
                return Err(format!("array constant type {ty:?} lacks layout"));
            };
            if bytes.len() != expected_size {
                return Err(format!(
                    "array constant byte length {} disagrees with layout size {expected_size}",
                    bytes.len()
                ));
            }
            Ok(())
        }
        (
            Ty::Ref { mutability: Mutability::Mut, pointee },
            ConstLit::RodataRef { bytes, align_log2, offset_bytes, slice_len },
        ) => match (&**pointee, slice_len) {
            // The promoted `&mut []` (`rustc_mir_transform::promote_consts`:
            // "`&mut []` is allowed") as `&mut [T; 0]` and, unsized, as
            // `&mut [T]` of length zero, mirroring the zero-sized arms of
            // `Trusted.MirSemantics.evalRodataRefConstV2`. A zero-byte
            // mutable reference may point into read-only memory because it
            // can neither read nor write a byte; every other mutable
            // constant reference stays refused.
            (Ty::Array { elem, len: 0 }, None) => {
                if !pointee.is_supported_v2_data() {
                    return Err(format!("unsupported element type {elem:?} in `&mut []`"));
                }
                let Some((0, pt_align_log2)) = pointee.v2_layout() else {
                    return Err(format!("`&mut []` pointee {pointee:?} is not zero-sized"));
                };
                check_rodata_ref_span(bytes.len(), *align_log2, *offset_bytes, 0, pt_align_log2)
            }
            (Ty::Slice { elem }, Some(0)) if rodata_slice_elem_ok(elem) => {
                let Some((_, elem_align_log2)) = elem.v2_layout() else {
                    return Err(format!("slice element type {elem:?} lacks layout"));
                };
                check_rodata_ref_span(bytes.len(), *align_log2, *offset_bytes, 0, elem_align_log2)
            }
            _ => Err(format!(
                "mutable constant reference {pointee:?} / slice_len {slice_len:?} must be a \
                 zero-sized promoted `&mut []`"
            )),
        },
        (
            Ty::Ref { mutability: Mutability::Shared, pointee }
            | Ty::RawPtr { mutability: Mutability::Shared, pointee },
            ConstLit::RodataRef { bytes, align_log2, offset_bytes, slice_len },
        ) => match (&**pointee, slice_len) {
            (Ty::Slice { elem }, Some(len)) if rodata_slice_elem_ok(elem) => {
                let Some((elem_size, elem_align_log2)) = elem.v2_layout() else {
                    return Err(format!("slice element type {elem:?} lacks layout"));
                };
                let slice_bytes = len
                    .checked_mul(elem_size)
                    .ok_or_else(|| "rodata slice byte size overflow".to_string())?;
                check_rodata_ref_span(
                    bytes.len(),
                    *align_log2,
                    *offset_bytes,
                    slice_bytes,
                    elem_align_log2,
                )
            }
            (Ty::Str, Some(len))
                if matches!(ty, Ty::Ref { mutability: Mutability::Shared, .. }) =>
            {
                let too_long = |n: usize| n as u64 > TargetLayout::current().isize_max();
                if too_long(bytes.len()) || *align_log2 > 29 || too_long(*len) {
                    return Err(
                        "rodata str allocation or length exceeds size or alignment limit".into()
                    );
                }
                let end = offset_bytes
                    .checked_add(*len)
                    .ok_or_else(|| "rodata str offset overflow".to_string())?;
                if end > bytes.len() {
                    return Err(format!(
                        "rodata str range [{offset_bytes}..{end}) exceeds rodata size {}",
                        bytes.len()
                    ));
                }
                let mut raw_bytes = Vec::with_capacity(*len);
                for byte in &bytes[*offset_bytes..end] {
                    match byte {
                        RodataByte::Init { byte } => raw_bytes.push(*byte),
                        RodataByte::Uninit => {
                            return Err("uninitialized byte in rodata &str constant".into());
                        }
                    }
                }
                std::str::from_utf8(&raw_bytes)
                    .map_err(|_| "non-UTF-8 rodata &str constant is unsupported".to_string())?;
                Ok(())
            }
            (pt, None) => {
                let Some((pt_size, pt_align_log2)) = pt.v2_layout() else {
                    return Err(format!("rodata pointee type {pt:?} lacks layout"));
                };
                let end = offset_bytes
                    .checked_add(pt_size)
                    .ok_or_else(|| "rodata pointer offset overflow".to_string())?;
                if end > bytes.len() {
                    return Err(format!(
                        "rodata pointer range [{offset_bytes}..{end}) exceeds rodata size {}",
                        bytes.len()
                    ));
                }
                let is_ref = matches!(ty, Ty::Ref { .. });
                let ok_adt =
                    is_ref && rodata_adt_variant_is_heap_free_owned(pt, &bytes[*offset_bytes..end]);
                if !pt.is_supported_v2_data() && !ok_adt {
                    return Err(format!(
                        "unsupported rodata reference pointee {pointee:?} \
                         / slice_len {slice_len:?}"
                    ));
                }
                let align_bytes = 1usize.checked_shl(pt_align_log2).unwrap_or(usize::MAX);
                if *align_log2 < pt_align_log2 || *offset_bytes % align_bytes != 0 {
                    return Err("rodata pointer is misaligned".into());
                }
                Ok(())
            }
            _ => Err(format!(
                "unsupported rodata reference pointee {pointee:?} / slice_len {slice_len:?}"
            )),
        },
        (
            Ty::Array { .. }
            | Ty::Tuple { .. }
            | Ty::Ref { .. }
            | Ty::RawPtr { .. }
            | Ty::Slice { .. }
            | Ty::Str
            | Ty::OpaqueBoxedError
            | Ty::OpaqueHandle(_)
            | Ty::OpaquePanicLocation
            | Ty::FmtFormatter
            | Ty::Vec { .. }
            | Ty::Box { .. }
            | Ty::RangeTo { .. }
            | Ty::RangeFrom { .. }
            | Ty::Range { .. }
            | Ty::Option { .. }
            | Ty::DynTrait { .. }
            | Ty::DynMetadata { .. }
            | Ty::UnsafeCell { .. }
            | Ty::Atomic { .. },
            _,
        ) => Err(format!("constants of compound/pointer type {ty:?} are unsupported")),
        (Ty::Enum(ety), lit) => match (ety.tag_repr, lit) {
            (EnumTagRepr::ZeroSized, ConstLit::ZeroSized) => Ok(()),
            (EnumTagRepr::ZeroSized, _) => {
                Err("zero-sized constant must use ZeroSized literal".into())
            }
            (EnumTagRepr::Scalar(_), ConstLit::ZeroSized) => {
                Err("ZeroSized constant requires unit or zero-sized enum type".into())
            }
            (EnumTagRepr::Scalar(tag), ConstLit::Scalar { bits }) => {
                if *bits > tag.width.mask() {
                    return Err(format!(
                        "enum tag constant {bits:#x} exceeds {}-bit tag width",
                        tag.width.bits()
                    ));
                }
                let discr = tag_bits_to_discr_bits(tag, ety.discr().width, *bits);
                if !ety.discriminants.contains(&discr) {
                    return Err(format!(
                        "enum tag constant {bits:#x} does not match any declared variant"
                    ));
                }
                Ok(())
            }
            (EnumTagRepr::Scalar(_), _) => {
                Err("scalar enum constant must use Scalar literal".into())
            }
        },
    }
}

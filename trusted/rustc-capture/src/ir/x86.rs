// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! x86 CPU features, the sets of them that functions require, the ones that a
//! body has where it makes a call, and the signatures of intrinsics. Mirrors
//! `Trusted.MirAst.X86`, `Trusted.MirSemantics.X86Dispatch`, and
//! `Trusted.MirSemantics.X86Ops`, which explain the rules. The checks here give
//! the user an error at capture time. Lean decides.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Serialize, Serializer};

use super::{
    body::Body,
    rvalues::{Operand, Place, Rvalue, Statement},
    serialize::CaptureTarget,
    terminators::{CoreCallOp, Terminator, UnwindAction},
    types::{ConstLit, IntTy, IntWidth, Mutability, SimdElemTy, Ty},
};

macro_rules! x86_features {
    ($($feature:ident $name:literal [$($implied:ident)*];)*) => {
        /// `Trusted.MirAst.X86Feature`.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
        #[allow(non_camel_case_types)]
        pub enum X86Feature {
            $($feature,)*
        }

        impl X86Feature {
            pub const ALL: &'static [Self] = &[$(Self::$feature,)*];

            /// The name in `rustc` and `std_detect`.
            pub const fn as_str(self) -> &'static str {
                match self {
                    $(Self::$feature => $name,)*
                }
            }

            /// `Trusted.MirAst.X86Feature.implied`.
            pub(crate) const fn implied(self) -> &'static [Self] {
                match self {
                    $(Self::$feature => &[$(Self::$implied),*],)*
                }
            }
        }
    };
}

// The rows of the pinned `X86_FEATURES`, without the ones that no function can
// enable, and then the features that only `std_detect` knows.
// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/target_features.rs#L406-L537
x86_features! {
    Adx "adx" [];
    Aes "aes" [Sse2];
    AmxAvx512 "amx-avx512" [AmxTile];
    AmxBf16 "amx-bf16" [AmxTile];
    AmxComplex "amx-complex" [AmxTile];
    AmxFp8 "amx-fp8" [AmxTile];
    AmxFp16 "amx-fp16" [AmxTile];
    AmxInt8 "amx-int8" [AmxTile];
    AmxMovrs "amx-movrs" [AmxTile];
    AmxTf32 "amx-tf32" [AmxTile];
    AmxTile "amx-tile" [];
    Apxf "apxf" [];
    Avx "avx" [Sse4_2];
    Avx2 "avx2" [Avx];
    Avx10_1 "avx10.1" [
        Avx512bf16 Avx512bitalg Avx512bw Avx512cd Avx512dq Avx512f Avx512fp16 Avx512ifma
        Avx512vbmi Avx512vbmi2 Avx512vl Avx512vnni Avx512vpopcntdq
    ];
    Avx10_2 "avx10.2" [Avx10_1 Avxvnni Avxvnniint8 Avxvnniint16];
    Avx512bf16 "avx512bf16" [Avx512bw];
    Avx512bitalg "avx512bitalg" [Avx512bw];
    Avx512bw "avx512bw" [Avx512f];
    Avx512cd "avx512cd" [Avx512f];
    Avx512dq "avx512dq" [Avx512f];
    Avx512f "avx512f" [Avx2 Fma F16c];
    Avx512fp16 "avx512fp16" [Avx512bw];
    Avx512ifma "avx512ifma" [Avx512f];
    Avx512vbmi "avx512vbmi" [Avx512bw];
    Avx512vbmi2 "avx512vbmi2" [Avx512bw];
    Avx512vl "avx512vl" [Avx512f];
    Avx512vnni "avx512vnni" [Avx512f];
    Avx512vp2intersect "avx512vp2intersect" [Avx512f];
    Avx512vpopcntdq "avx512vpopcntdq" [Avx512f];
    Avxifma "avxifma" [Avx2];
    Avxneconvert "avxneconvert" [Avx2];
    Avxvnni "avxvnni" [Avx2];
    Avxvnniint8 "avxvnniint8" [Avx2];
    Avxvnniint16 "avxvnniint16" [Avx2];
    Bmi1 "bmi1" [];
    Bmi2 "bmi2" [];
    Clflushopt "clflushopt" [];
    Cmpxchg16b "cmpxchg16b" [];
    Ermsb "ermsb" [];
    F16c "f16c" [Avx];
    Fma "fma" [Avx];
    Fma4 "fma4" [Avx Sse4a];
    Fxsr "fxsr" [];
    Gfni "gfni" [Sse2];
    Kl "kl" [Sse2];
    Lahfsahf "lahfsahf" [];
    Lzcnt "lzcnt" [];
    Movbe "movbe" [];
    Movrs "movrs" [];
    Pclmulqdq "pclmulqdq" [Sse2];
    Popcnt "popcnt" [];
    Prfchw "prfchw" [];
    Rdrand "rdrand" [];
    Rdseed "rdseed" [];
    Rtm "rtm" [];
    Sha "sha" [Sse2];
    Sha512 "sha512" [Avx2];
    Sm3 "sm3" [Avx];
    Sm4 "sm4" [Avx2];
    Sse "sse" [];
    Sse2 "sse2" [Sse];
    Sse3 "sse3" [Sse2];
    Sse4_1 "sse4.1" [Ssse3];
    Sse4_2 "sse4.2" [Sse4_1];
    Sse4a "sse4a" [Sse3];
    Ssse3 "ssse3" [Sse3];
    Tbm "tbm" [];
    Vaes "vaes" [Avx2 Aes];
    Vpclmulqdq "vpclmulqdq" [Avx Pclmulqdq];
    Widekl "widekl" [Kl];
    X87 "x87" [];
    Xop "xop" [Fma4 Avx Sse4a];
    Xsave "xsave" [];
    Xsavec "xsavec" [Xsave];
    Xsaveopt "xsaveopt" [Xsave];
    Xsaves "xsaves" [Xsave];
    Avx512er "avx512er" [];
    Avx512pf "avx512pf" [];
    Mmx "mmx" [];
    Tsc "tsc" [];
}

impl X86Feature {
    pub(crate) fn from_name(name: &str) -> Option<Self> {
        Self::ALL.iter().copied().find(|feature| feature.as_str() == name)
    }

    /// The constructor of `Trusted.MirAst.X86Feature`, which is also the name
    /// of the detector function in `std_detect`.
    pub(crate) fn lean_ctor(self) -> String {
        self.as_str().replace(['.', '-'], "_")
    }

    /// The feature of the `std_detect` function `name`.
    pub(crate) fn from_detector(name: &str) -> Option<Self> {
        Self::ALL.iter().copied().find(|feature| feature.lean_ctor() == name)
    }

    /// The whole `-Ctarget-feature` value of a build. Empty is the default.
    pub(crate) fn build_flag(build: Option<Self>) -> String {
        build.map_or_else(String::new, |feature| format!("+{}", feature.as_str()))
    }

    // RUSTC-WORKAROUND(#127): six detectors do not check all that they imply.
    /// `Trusted.MirSemantics.x86Unchecked`.
    pub(super) const fn unchecked(self) -> &'static [Self] {
        match self {
            Self::F16c | Self::Vpclmulqdq => &[Self::Avx],
            Self::Vaes => &[Self::Avx2],
            Self::Xop => &[Self::Avx, Self::Fma4],
            Self::Avx10_2 => &[Self::Avxvnniint16],
            Self::Widekl => &[Self::Kl],
            _ => &[],
        }
    }

    /// Whether the detector reads from XCR0 if the operating system saves the
    /// registers of AVX-512, AMX or APX. On macOS that can differ between
    /// threads, for the reason given at `Trusted.MirSemantics.onX86Machine`.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/os/x86.rs#L197-L228
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/os/x86.rs#L279-L311
    pub(super) fn depends_on_thread(self) -> bool {
        let name = self.as_str();
        ["avx512", "avx10.", "amx-", "apxf"].iter().any(|prefix| name.starts_with(prefix))
    }

    /// `Trusted.MirSemantics.x86Reports`. A call relies on this only for the
    /// detector of a feature that its callee needs ([`CpuFacts::missing`]).
    pub(super) fn reports(self, feature: Self) -> bool {
        let checked = self.implied().iter().copied().filter(|f| !self.unchecked().contains(f));
        self == feature || x86_closure(checked).contains(&feature)
    }
}

impl Serialize for X86Feature {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

/// `Trusted.MirAst.X86Requirement`.
pub type X86Requirement = BTreeSet<X86Feature>;

impl CaptureTarget {
    /// The features of every function of a program for this target
    /// ([`Self::x86_baseline`]), the closure of
    /// `Trusted.MirSemantics.x86Baseline`. Empty for an architecture other
    /// than x86.
    pub(crate) fn x86_features(self) -> X86Requirement {
        let names = self.x86_baseline().unwrap_or_default();
        names.iter().filter_map(|name| X86Feature::from_name(name)).collect()
    }
}

/// `Trusted.MirAst.x86Closure`.
pub(crate) fn x86_closure(roots: impl IntoIterator<Item = X86Feature>) -> X86Requirement {
    let mut all = X86Requirement::new();
    let mut pending: Vec<_> = roots.into_iter().collect();
    while let Some(feature) = pending.pop() {
        if all.insert(feature) {
            pending.extend(feature.implied());
        }
    }
    all
}

/// The first feature that `required` stands for and that `lacks` reports. The
/// features that the source names come before those that they imply.
fn first_missing(
    required: &X86Requirement,
    mut lacks: impl FnMut(X86Feature) -> bool,
) -> Option<X86Feature> {
    let implied = x86_closure(required.iter().copied());
    required.iter().chain(&implied).copied().find(|&feature| lacks(feature))
}

/// A feature that `required` stands for and that a CPU with the features
/// `available`, which are closed under implication, may lack.
pub(crate) fn x86_missing(
    available: &X86Requirement,
    required: &X86Requirement,
) -> Option<X86Feature> {
    first_missing(required, |feature| !available.contains(&feature))
}

/// What the calls of one body can rely on.
pub(super) struct CpuFacts<'a> {
    body: &'a Body,
    /// The features of the target, of the build and of the body, with all that
    /// these imply (`Trusted.MirSemantics.x86Available`).
    available: X86Requirement,
    /// The result of [`reach_without`] for each set of detectors asked about so
    /// far.
    entered: BTreeMap<X86Requirement, Option<BTreeSet<u32>>>,
}

impl<'a> CpuFacts<'a> {
    pub(super) fn new(body: &'a Body, target: CaptureTarget, build: Option<X86Feature>) -> Self {
        let own = body.target_feature.iter().copied();
        let roots = target.x86_features().into_iter().chain(build).chain(own);
        Self { body, available: x86_closure(roots), entered: BTreeMap::new() }
    }

    /// A feature that `required` stands for and that a call may lack
    /// (`Trusted.MirSemantics.coversX86`). A direct call names its `block` and
    /// can then also rely on the detectors for features that it needs
    /// (`Trusted.MirSemantics.x86CallCovered`).
    pub(super) fn missing(
        &mut self,
        required: &X86Requirement,
        block: Option<usize>,
    ) -> Option<X86Feature> {
        let Some(block) = block.and_then(|b| u32::try_from(b).ok()) else {
            return x86_missing(&self.available, required);
        };
        let needed = x86_closure(required.iter().copied());
        first_missing(required, |feature| {
            if self.available.contains(&feature) {
                return false;
            }
            let detectors = needed.iter().copied().filter(|d| d.reports(feature)).collect();
            let entered = self.entered.entry(detectors);
            let entered = entered.or_insert_with_key(|ds| reach_without(ds, self.body));
            entered.as_ref().is_none_or(|blocks| blocks.contains(&block))
        })
    }
}

/// The locals that hold `false` at some point, and those that the body borrows.
#[derive(Clone)]
struct FalseLocals<'a> {
    locals: BTreeSet<u32>,
    borrowed: &'a BTreeSet<u32>,
}

impl FalseLocals<'_> {
    /// `Trusted.MirSemantics.writeFalse`.
    fn write(&mut self, local: u32, is_false: bool) {
        self.locals.remove(&local);
        if is_false {
            self.locals.insert(local);
        }
    }

    /// `Trusted.MirSemantics.notBorrowed`: a write through a pointer can change
    /// every borrowed local.
    fn forget_borrowed(&mut self) {
        self.locals.retain(|local| !self.borrowed.contains(local));
    }

    /// `Trusted.MirSemantics.writeUnknown`.
    fn write_unknown(&mut self, place: &Place) {
        self.write(place.local, false);
        if !place.projection.is_empty() {
            self.forget_borrowed();
        }
    }

    /// `Trusted.MirSemantics.readsFalse`.
    fn reads_false(&self, operand: &Operand) -> bool {
        match operand {
            Operand::Copy { local } | Operand::Move { local } => self.locals.contains(local),
            Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits } } => *bits == 0,
            Operand::Constant { .. } | Operand::CopyPlace { .. } | Operand::MovePlace { .. } => {
                false
            }
        }
    }

    /// `Trusted.MirSemantics.falseAfter`.
    fn step(&mut self, statement: &Statement) {
        match statement {
            Statement::Assign { local, value: Rvalue::Use { operand, .. } } => {
                let is_false = self.reads_false(operand);
                self.write(*local, is_false);
            }
            Statement::Assign { local, .. } => self.write(*local, false),
            Statement::AssignPlace { place, .. } | Statement::SetDiscriminant { place, .. } => {
                self.write_unknown(place);
            }
            Statement::IntrinsicCopyNonoverlapping { .. } => self.forget_borrowed(),
            Statement::StorageLive { .. }
            | Statement::StorageDead { .. }
            | Statement::PlaceMention { .. }
            | Statement::PlaceMentionPlace { .. }
            | Statement::IntrinsicAssume { .. }
            | Statement::Nop => {}
        }
    }
}

/// `Trusted.MirSemantics.borrowedLocals`.
fn borrowed_locals(body: &Body) -> BTreeSet<u32> {
    let borrowed = |statement: &Statement| match statement {
        Statement::Assign { value, .. } | Statement::AssignPlace { value, .. } => match value {
            Rvalue::Ref { place, .. }
            | Rvalue::AddressOf { place, .. }
            | Rvalue::FakeAddressOf { place } => Some(place.local),
            _ => None,
        },
        _ => None,
    };
    body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(borrowed).collect()
}

/// `Trusted.MirSemantics.edgesWithout`.
fn edges_without<'a>(
    detectors: &X86Requirement,
    known: FalseLocals<'a>,
    terminator: &Terminator,
) -> Vec<(u32, FalseLocals<'a>)> {
    let edges = |next: Option<u32>, returned, unwind: &UnwindAction, unwound| {
        let mut edges: Vec<_> = next.map(|block| (block, returned)).into_iter().collect();
        if let UnwindAction::Cleanup { block } = unwind {
            edges.push((*block, unwound));
        }
        edges
    };
    let call = |dst: u32, next: Option<u32>, unwind: &UnwindAction| {
        let mut known = known.clone();
        known.write(dst, false);
        known.forget_borrowed();
        edges(next, known.clone(), unwind, known)
    };
    match terminator {
        Terminator::Goto { block } => vec![(*block, known)],
        Terminator::SwitchInt { operand, targets, otherwise } => match targets[..] {
            [(0, no)] if known.reads_false(operand) => vec![(no, known)],
            _ => targets
                .iter()
                .map(|(_, block)| *block)
                .chain([*otherwise])
                .map(|block| (block, known.clone()))
                .collect(),
        },
        Terminator::Assert { target, unwind, .. } => {
            edges(Some(*target), known.clone(), unwind, known)
        }
        Terminator::Drop { target, unwind, .. } => {
            let mut known = known;
            known.forget_borrowed();
            edges(Some(*target), known.clone(), unwind, known)
        }
        Terminator::CoreCall {
            op: CoreCallOp::X86Detect { feature }, dst, target, unwind, ..
        } => {
            let mut unwound = known;
            unwound.write_unknown(dst);
            let mut returned = unwound.clone();
            if dst.projection.is_empty() && detectors.contains(feature) {
                returned.write(dst.local, true);
            }
            edges(*target, returned, unwind, unwound)
        }
        Terminator::CoreCall { dst, target, unwind, .. }
        | Terminator::OsSync { dst, target, unwind, .. } => call(dst.local, *target, unwind),
        Terminator::Call { dst, target, unwind, .. }
        | Terminator::CallNe { dst, target, unwind, .. }
        | Terminator::CallVia { dst, target, unwind, .. }
        | Terminator::VtableCall { dst, target, unwind, .. }
        | Terminator::CallIndirect { dst, target, unwind, .. }
        | Terminator::SysrootCall { dst, target, unwind, .. } => call(*dst, *target, unwind),
        Terminator::Ret
        | Terminator::Unreachable
        | Terminator::UnwindResume
        | Terminator::Unsupported => Vec::new(),
    }
}

/// The blocks of `body` that control can enter if all `detectors` answer
/// `false` (`Trusted.MirSemantics.reachWithout`), or `None` if one of them does
/// not exist. Each new visit of a block has fewer `false` locals than the last,
/// so the search ends.
fn reach_without(detectors: &X86Requirement, body: &Body) -> Option<BTreeSet<u32>> {
    let borrowed = borrowed_locals(body);
    let mut seen: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    let entry = FalseLocals { locals: BTreeSet::new(), borrowed: &borrowed };
    let mut pending = vec![(0, entry)];
    while let Some((block, mut known)) = pending.pop() {
        if let Some(before) = seen.get(&block) {
            if before.is_subset(&known.locals) {
                continue;
            }
            known.locals = &known.locals & before;
        }
        seen.insert(block, known.locals.clone());
        let bb = body.blocks.get(block as usize)?;
        bb.statements.iter().for_each(|statement| known.step(statement));
        pending.extend(edges_without(detectors, known, &bb.terminator));
    }
    Some(seen.into_keys().collect())
}

/// `Trusted.MirAst.X86Vector`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum X86Vector {
    M128i,
    M256i,
    M512i,
}

impl X86Vector {
    /// `Trusted.MirSemantics.x86VectorTy`.
    pub(crate) const fn ty(self) -> Ty {
        let (lanes, align_log2) = match self {
            Self::M128i => (2, 4),
            Self::M256i => (4, 5),
            Self::M512i => (8, 6),
        };
        let elem = SimdElemTy::Int(IntTy { width: IntWidth::I64, signed: true });
        Ty::Simd { elem, lanes, align_log2 }
    }

    const fn lean(self) -> &'static str {
        match self {
            Self::M128i => ".m128i",
            Self::M256i => ".m256i",
            Self::M512i => ".m512i",
        }
    }
}

/// `Trusted.MirAst.X86Op`. The serialized kind is the name of the intrinsic,
/// but the versions of one for several vector types share a kind.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum X86Op {
    Set1Epi8 { vector: X86Vector },
    ShuffleEpi8 { vector: X86Vector },
    Mm256AndnotSi256,
    Mm256CmpeqEpi8,
    Mm512BroadcastI32x4,
    Mm512MaskzMovEpi8,
    Mm512Gf2p8affineEpi64Epi8 { imm: usize },
    Mm512MaskzLoaduEpi8,
    Mm512MaskStoreuEpi8,
    Bextr2U32,
}

impl X86Op {
    /// The term of `Trusted.MirAst.X86Op`.
    pub(crate) fn lean(&self) -> String {
        match self {
            Self::Set1Epi8 { vector } => format!("(.set1Epi8 {})", vector.lean()),
            Self::ShuffleEpi8 { vector } => format!("(.shuffleEpi8 {})", vector.lean()),
            Self::Mm256AndnotSi256 => ".mm256AndnotSi256".into(),
            Self::Mm256CmpeqEpi8 => ".mm256CmpeqEpi8".into(),
            Self::Mm512BroadcastI32x4 => ".mm512BroadcastI32x4".into(),
            Self::Mm512MaskzMovEpi8 => ".mm512MaskzMovEpi8".into(),
            Self::Mm512Gf2p8affineEpi64Epi8 { imm } => {
                format!("(.mm512Gf2p8affineEpi64Epi8 {imm})")
            }
            Self::Mm512MaskzLoaduEpi8 => ".mm512MaskzLoaduEpi8".into(),
            Self::Mm512MaskStoreuEpi8 => ".mm512MaskStoreuEpi8".into(),
            Self::Bextr2U32 => ".bextr2U32".into(),
        }
    }

    /// `Trusted.MirSemantics.x86Signature`.
    fn signature(&self) -> (Vec<Ty>, Ty) {
        let int = |width, signed| Ty::Int(IntTy { width, signed });
        let byte_ptr =
            |mutability| Ty::RawPtr { mutability, pointee: Box::new(int(IntWidth::I8, true)) };
        let mask = int(IntWidth::I64, false);
        let u32_ty = int(IntWidth::I32, false);
        let (xmm, ymm, zmm) = (X86Vector::M128i.ty(), X86Vector::M256i.ty(), X86Vector::M512i.ty());
        match self {
            Self::Set1Epi8 { vector } => (vec![int(IntWidth::I8, true)], vector.ty()),
            Self::ShuffleEpi8 { vector } => (vec![vector.ty(), vector.ty()], vector.ty()),
            Self::Mm256AndnotSi256 | Self::Mm256CmpeqEpi8 => (vec![ymm.clone(), ymm.clone()], ymm),
            Self::Mm512BroadcastI32x4 => (vec![xmm], zmm),
            Self::Mm512MaskzMovEpi8 => (vec![mask, zmm.clone()], zmm),
            Self::Mm512Gf2p8affineEpi64Epi8 { .. } => (vec![zmm.clone(), zmm.clone()], zmm),
            Self::Mm512MaskzLoaduEpi8 => (vec![mask, byte_ptr(Mutability::Shared)], zmm),
            Self::Mm512MaskStoreuEpi8 => (vec![byte_ptr(Mutability::Mut), mask, zmm], Ty::Unit),
            Self::Bextr2U32 => (vec![u32_ty.clone(), u32_ty.clone()], u32_ty),
        }
    }

    /// The static part of `Trusted.MirSemantics.x86OpAdmitted`.
    pub(super) fn admits(&self, args: &[Ty], dst: &Ty) -> bool {
        let (arg_tys, dst_ty) = self.signature();
        let imm_ok = !matches!(self, Self::Mm512Gf2p8affineEpi64Epi8 { imm } if *imm >= 256);
        args == arg_tys && *dst == dst_ty && imm_ok
    }

    /// `Trusted.MirSemantics.x86OpAccessesMemory`.
    pub(crate) const fn accesses_memory(&self) -> bool {
        matches!(self, Self::Mm512MaskzLoaduEpi8 | Self::Mm512MaskStoreuEpi8)
    }
}

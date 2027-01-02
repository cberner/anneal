// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Iterators whose state is private to the contracts of their operations: the
//! operations on one, and the uses that would show how the model represents it.
//!
//! The state is a struct of logical fields ([`Ty::slice_iterator_fields`]),
//! such as the slice that is left, and not the pointers that the library keeps,
//! "`ptr: NonNull<T>`" and "`end_or_len: *const T`" in a `slice::Iter`. The two
//! agree as long as only the contracts of the iterator look inside.
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/iter.rs#L67-L78
//!
//! The library's own methods run on the fields of any other `Enumerate`
//! ([`Ty::is_enumerate`]). Its count is "the current position of the
//! iterator", and the loops that replace some of the methods rely on that
//! (`crate::extract::expand`). So no parameter has one, and no body makes one
//! with another count than 0 or gets to its bytes.
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/enumerate.rs#L18-L27
//!
//! A caller can make every state of the other adapters. `skip` and `take` get
//! any number, and `Chain`, `Fuse`, and `Flatten` consist of iterators in
//! progress and of `None` for those that are used up. Only a `FlatMap` could
//! also have inner iterators that its closure never returns. A claim about a
//! function that takes one covers these, too, and no loop replaces its methods.

use serde::Serialize;

use super::{
    AliasingMode, Block, Body, ConstLit, CoreCallOp, IntTy, IntWidth, Mutability, Operand, Place,
    PlaceElem, Rvalue, Statement, Terminator, Ty,
};

/// An operation on `core::slice::Iter`, `core::slice::IterMut`,
/// `core::array::IntoIter`, `alloc::vec::IntoIter`, or `alloc::vec::Drain` that
/// has no [`CoreCallOp`] of its own (`Trusted.MirAst.IteratorOp`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum IteratorOp {
    /// `Iterator::size_hint` of any iterator with private state.
    SizeHint,
    /// `DoubleEndedIterator::next_back` of a slice iterator.
    SliceNextBack,
    /// `Iterator::nth` of a slice iterator.
    SliceNth,
    /// `<[T; N] as IntoIterator>::into_iter`.
    ArrayIntoIter,
    /// `Iterator::next` of an `array::IntoIter`.
    ArrayNext,
    /// `<Vec<T> as IntoIterator>::into_iter`.
    VecIntoIter,
    /// `Iterator::next` of a `vec::IntoIter`.
    VecNext,
    /// `Vec::drain` with a `Range<usize>`.
    VecDrain,
    /// `Iterator::next` of a `vec::Drain`.
    DrainNext,
    /// `Drop::drop` of a `vec::Drain`.
    DrainDrop,
}

impl IteratorOp {
    pub(crate) fn lean_name(self) -> &'static str {
        match self {
            Self::SizeHint => "sizeHint",
            Self::SliceNextBack => "sliceNextBack",
            Self::SliceNth => "sliceNth",
            Self::ArrayIntoIter => "arrayIntoIter",
            Self::ArrayNext => "arrayNext",
            Self::VecIntoIter => "vecIntoIter",
            Self::VecNext => "vecNext",
            Self::VecDrain => "vecDrain",
            Self::DrainNext => "drainNext",
            Self::DrainDrop => "drainDrop",
        }
    }

    /// Whether a call takes arguments of types `args` and returns a `dst`
    /// (`Trusted.MirSemantics.execIteratorOp`).
    pub(super) fn signature(self, args: &[Ty], dst: &Ty) -> bool {
        let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
        match (self, args) {
            (Self::SizeHint, [Ty::Ref { mutability: Mutability::Shared, pointee }]) => {
                // The slice in a `Windows` does not say how many it has left. A
                // tuple of owned data is a struct with `rustc`'s layout.
                pointee.slice_iterator_fields().is_some_and(|f| !matches!(f, [_, Ty::NonZero(_)]))
                    && matches!(dst, Ty::Struct(sty) if matches!(sty.fields(),
                        [lower, Ty::Option { elem: upper }]
                            if *lower == usize_ty && **upper == usize_ty))
            }
            (
                Self::SliceNextBack | Self::SliceNth,
                [Ty::Ref { mutability: Mutability::Mut, pointee }, rest @ ..],
            ) => {
                let Some([Ty::Ref { mutability, pointee: slice }]) = pointee.slice_cursor_fields()
                else {
                    return false;
                };
                let Ty::Slice { elem } = &**slice else { return false };
                let count = if self == Self::SliceNth { &[usize_ty][..] } else { &[] };
                rest == count
                    && matches!(dst, Ty::Option { elem: item } if matches!(&**item,
                        Ty::Ref { mutability: item_mut, pointee }
                            if item_mut == mutability && pointee == elem))
            }
            (Self::ArrayIntoIter, [Ty::Array { elem, len }]) => {
                dst.array_iterator_items() == Some((&**elem, *len))
            }
            (Self::ArrayNext, [Ty::Ref { mutability: Mutability::Mut, pointee }]) => {
                pointee.array_iterator_items().is_some_and(|(item, _)| dst.is_option_of(item))
            }
            (Self::VecIntoIter, [Ty::Vec { elem }]) => dst.vec_iterator_item() == Some(&**elem),
            (Self::VecNext, [Ty::Ref { mutability: Mutability::Mut, pointee }]) => {
                pointee.vec_iterator_item().is_some_and(|item| dst.is_option_of(item))
            }
            (
                Self::VecDrain,
                [Ty::Ref { mutability: Mutability::Mut, pointee }, Ty::Range { elem: index }],
            ) => {
                **index == usize_ty
                    && matches!(&**pointee, Ty::Vec { elem }
                        if dst.drain_item() == Some(&**elem))
            }
            (Self::DrainNext, [Ty::Ref { mutability: Mutability::Mut, pointee }]) => {
                pointee.drain_item().is_some_and(|item| dst.is_option_of(item))
            }
            (Self::DrainDrop, [Ty::Ref { mutability: Mutability::Mut, pointee }]) => {
                pointee.drain_item().is_some() && *dst == Ty::Unit
            }
            _ => false,
        }
    }
}

impl Ty {
    /// Whether this is `Option<item>`, as a type of its own or as a payload
    /// enum (`Trusted.MirSemantics.optionItemV2`).
    fn is_option_of(&self, item: &Self) -> bool {
        let payload = match self {
            Self::Option { elem } => Some(&**elem),
            _ => self.adt_option_payload(),
        };
        payload == Some(item)
    }

    /// Whether this is the private state of an iterator that moves its items
    /// out of an array or the buffer of a `Vec`
    /// (`Trusted.MirSemantics.isOwningIteratorV2`).
    pub(super) fn is_owning_iterator(&self) -> bool {
        self.array_iterator_items().is_some()
            || self.vec_iterator_item().is_some()
            || self.drain_item().is_some()
            || self.is_frame_cursor()
    }

    /// Whether this is an `Enumerate` or the private state of a `ChunksExact`,
    /// which have a number that the library keeps
    /// (`Trusted.MirSemantics.isCountingIteratorV2`).
    pub(super) fn is_counting_iterator(&self) -> bool {
        self.is_enumerate()
            || matches!(
                self.slice_iterator_fields(),
                Some([Self::Ref { .. }, Self::Int(_)] | [Self::Ref { .. }, Self::Int(_), _])
            )
    }

    /// Whether a value of this type holds the private state of an iterator or
    /// an `Enumerate`, or a pointer in it leads to one
    /// (`Trusted.MirSemantics.holdsIteratorStateV2`).
    pub(crate) fn contains_iterator(&self) -> bool {
        self.has_struct(&|ty| ty.slice_iterator_fields().is_some() || ty.is_enumerate())
    }

    /// Whether `test` holds for a struct type in this type, or in one that a
    /// pointer in it leads to (`Trusted.MirSemantics.tyHasStructV2`).
    pub(super) fn has_struct(&self, test: &impl Fn(&Self) -> bool) -> bool {
        let any = |tys: &[Self]| tys.iter().any(|ty| ty.has_struct(test));
        match self {
            Self::Struct(sty) => test(self) || any(sty.fields()),
            Self::Union(uty) => any(uty.fields()),
            Self::AdtEnum(aty) => any(aty.variants()),
            Self::Tuple { fields } => any(fields),
            Self::Ref { pointee, .. } | Self::RawPtr { pointee, .. } | Self::Box { pointee } => {
                pointee.has_struct(test)
            }
            Self::Slice { elem }
            | Self::Array { elem, .. }
            | Self::Vec { elem }
            | Self::Option { elem }
            | Self::RangeTo { elem }
            | Self::RangeFrom { elem }
            | Self::Range { elem }
            | Self::UnsafeCell { inner: elem }
            | Self::Atomic { inner: elem }
            | Self::RecAdt { defn: elem, .. } => elem.has_struct(test),
            _ => false,
        }
    }
}

impl Body {
    /// Refuses a parameter with an `Enumerate` or the state of a `ChunksExact`,
    /// also in another type or behind a pointer. The checks of arguments admit
    /// every count and width, so a claim about the function would cover states
    /// that no caller has (`Trusted.MirSemantics.bodyIteratorsOpaqueV2`).
    pub(crate) fn check_iterator_parameters(&self) -> Result<(), String> {
        if self.aliasing_mode != AliasingMode::NoAliasingV2 {
            return Ok(());
        }
        let params = &self.local_tys[1..=self.arg_count];
        match params.iter().zip(1..).find(|(ty, _)| ty.has_struct(&Ty::is_counting_iterator)) {
            Some((ty, idx)) => Err(format!(
                "parameter _{idx} of type {ty:?} holds an `Enumerate` or a `ChunksExact`, whose \
                 count or width the checks of arguments do not limit"
            )),
            None => Ok(()),
        }
    }
}

/// The type of `place`, or an error if it is a part of the private state of an
/// iterator or of a union that holds one
/// (`Trusted.MirSemantics.opaquePlaceTyV2`). One field of the union would show
/// the state in another one, or take other bytes for a state.
pub(super) fn place_ty(local_tys: &[Ty], place: &Place) -> Result<Ty, String> {
    let unknown = || format!("no type for the place {place:?}");
    let mut cur = local_tys.get(place.local as usize).ok_or_else(unknown)?.clone();
    for elem in &place.projection {
        if cur.slice_iterator_fields().is_some() {
            return Err("access to the private state of an iterator".into());
        }
        if matches!(cur, Ty::Union(_)) && cur.contains_iterator() {
            return Err("access to a union that holds the private state of an iterator".into());
        }
        cur = match (elem, cur) {
            (PlaceElem::Deref, Ty::Ref { pointee, .. } | Ty::RawPtr { pointee, .. }) => *pointee,
            (PlaceElem::Deref, Ty::Box { pointee }) => *pointee,
            (PlaceElem::Field { ty, .. }, _) => ty.clone(),
            (
                PlaceElem::ConstantIndex { .. } | PlaceElem::Index { .. },
                Ty::Array { elem, .. } | Ty::Slice { elem },
            ) => *elem,
            (PlaceElem::Subslice { .. }, Ty::Array { elem, .. } | Ty::Slice { elem }) => {
                Ty::Slice { elem }
            }
            (PlaceElem::Downcast { .. }, cur) => cur,
            _ => return Err(unknown()),
        };
    }
    Ok(cur)
}

pub(super) fn operand_ty(local_tys: &[Ty], op: &Operand) -> Result<Ty, String> {
    match op {
        Operand::Copy { local } | Operand::Move { local } => {
            place_ty(local_tys, &Place { local: *local, projection: Vec::new() })
        }
        Operand::CopyPlace { place } | Operand::MovePlace { place } => place_ty(local_tys, place),
        // `Body::check_operations` refuses one that holds an iterator.
        Operand::Constant { ty, .. } => Ok(ty.clone()),
    }
}

/// Refuses an rvalue that reads or builds the private state of an iterator
/// (`Trusted.MirSemantics.rvalueIteratorsOpaqueV2`).
fn check_rvalue(local_tys: &[Ty], value: &Rvalue) -> Result<(), String> {
    let place = |place| place_ty(local_tys, place);
    let operand = |op| operand_ty(local_tys, op);
    let opaque = |ty: &Ty| {
        if ty.contains_iterator() {
            return Err(format!(
                "the bytes of {ty:?}, which holds the private state of an iterator"
            ));
        }
        Ok(())
    };
    match value {
        Rvalue::Use { operand: op, .. }
        | Rvalue::UseRetag { operand: op }
        | Rvalue::Unary { operand: op, .. }
        | Rvalue::Repeat { operand: op, .. }
        | Rvalue::AggregateRangeTo { end: op, .. }
        | Rvalue::AggregateRangeFrom { start: op, .. } => operand(op).map(drop),
        Rvalue::Binary { left, right, .. }
        | Rvalue::AggregateRange { start: left, end: right, .. } => {
            operand(left)?;
            operand(right).map(drop)
        }
        Rvalue::Cast { operand: op, ty, .. } | Rvalue::ReifyFnPtr { operand: op, ty, .. } => {
            opaque(&operand(op)?)?;
            opaque(ty)
        }
        Rvalue::Discriminant { place: p } | Rvalue::Ref { place: p, .. } => place(p).map(drop),
        Rvalue::AddressOf { place: p, .. } | Rvalue::FakeAddressOf { place: p } => {
            opaque(&place(p)?)
        }
        Rvalue::AggregateStruct { ty, .. } if ty.slice_iterator_fields().is_some() => {
            Err("an iterator built from its private state".into())
        }
        // "`Enumerate { iter, count: 0 }`"
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/adapters/enumerate.rs#L23-L25
        Rvalue::AggregateStruct { ty, fields }
            if ty.is_enumerate()
                && !matches!(&fields[..], [_, Operand::Constant { lit, .. }]
                    if *lit == ConstLit::Scalar { bits: 0 }) =>
        {
            Err("an `Enumerate` built with another count than 0".into())
        }
        Rvalue::AggregateTuple { fields }
        | Rvalue::AggregateArray { elems: fields, .. }
        | Rvalue::AggregateStruct { fields, .. }
        | Rvalue::AggregateAdtEnum { fields, .. } => {
            fields.iter().try_for_each(|op| operand(op).map(drop))
        }
        Rvalue::AggregateUnion { union_ty, val, .. } => {
            opaque(union_ty)?;
            opaque(&operand(val)?)
        }
        Rvalue::AggregateRawPtr { pointee_ty, data_ptr, meta, .. } => {
            opaque(pointee_ty)?;
            opaque(&operand(data_ptr)?)?;
            opaque(&operand(meta)?)
        }
        Rvalue::AggregateOption { payload, .. } => {
            payload.iter().try_for_each(|op| operand(op).map(drop))
        }
        Rvalue::AggregateOrdering { .. } => Ok(()),
    }
}

pub(super) fn check_statement(local_tys: &[Ty], stmt: &Statement) -> Result<(), String> {
    match stmt {
        Statement::Assign { value, .. } => check_rvalue(local_tys, value),
        Statement::AssignPlace { place, value } => {
            place_ty(local_tys, place)?;
            check_rvalue(local_tys, value)
        }
        Statement::PlaceMentionPlace { place } | Statement::SetDiscriminant { place, .. } => {
            place_ty(local_tys, place).map(drop)
        }
        Statement::IntrinsicAssume { cond } => operand_ty(local_tys, cond).map(drop),
        Statement::IntrinsicCopyNonoverlapping { elem, src, dst, count } => {
            if elem.contains_iterator() {
                return Err(format!(
                    "an untyped copy of {elem:?}, which holds the private state of an iterator"
                ));
            }
            [src, dst, count].iter().try_for_each(|op| operand_ty(local_tys, op).map(drop))
        }
        Statement::StorageLive { .. }
        | Statement::StorageDead { .. }
        | Statement::PlaceMention { .. }
        | Statement::Nop => Ok(()),
    }
}

/// Whether the contract of `op` is an operation of an iterator with private
/// state, or moves a value of any type as a whole
/// (`Trusted.MirSemantics.coreCallTakesIteratorV2`).
fn takes_iterator(op: &CoreCallOp) -> bool {
    matches!(
        op,
        CoreCallOp::SliceIter
            | CoreCallOp::SliceIntoIter
            | CoreCallOp::SliceEnumerate
            | CoreCallOp::SliceZip
            | CoreCallOp::SliceChunksExact
            | CoreCallOp::SliceWindows
            | CoreCallOp::SliceNext
            | CoreCallOp::SliceTake
            | CoreCallOp::SliceMap
            | CoreCallOp::IterChain
            | CoreCallOp::SliceTakeWhile
            | CoreCallOp::VecIntoIter
            | CoreCallOp::VecIntoIterRev
            | CoreCallOp::VecIntoIterNextBack
            | CoreCallOp::VecIntoIterNext
            | CoreCallOp::VecCollectOwned
            | CoreCallOp::Iterator { .. }
            | CoreCallOp::MemReplace { .. }
            | CoreCallOp::MemSwap { .. }
            | CoreCallOp::OptionTake { .. }
            | CoreCallOp::OptionUnwrap { .. }
    )
}

pub(super) fn check_terminator(local_tys: &[Ty], block: &Block) -> Result<(), String> {
    let all = |ops: &[Operand]| {
        ops.iter().map(|op| operand_ty(local_tys, op)).collect::<Result<Vec<_>, _>>()
    };
    match &block.terminator {
        Terminator::CoreCall { op, args, dst, .. } => {
            let mut tys = all(args)?;
            tys.push(place_ty(local_tys, dst)?);
            match tys.iter().find(|ty| ty.contains_iterator()) {
                Some(ty) if !takes_iterator(op) => Err(format!(
                    "{op:?} on a value of type {ty:?}, which holds the private state of an \
                     iterator"
                )),
                _ => Ok(()),
            }
        }
        Terminator::SwitchInt { operand, .. } | Terminator::Assert { cond: operand, .. } => {
            operand_ty(local_tys, operand).map(drop)
        }
        // Every other call stores its result in a whole local.
        Terminator::Call { args, .. }
        | Terminator::SysrootCall { args, .. }
        | Terminator::CallNe { args, .. }
        | Terminator::CallVia { args, .. }
        | Terminator::VtableCall { args, .. }
        | Terminator::OsSync { args, .. } => all(args).map(drop),
        Terminator::CallIndirect { func, args, .. } => {
            operand_ty(local_tys, func)?;
            all(args).map(drop)
        }
        Terminator::Drop { place, .. } => place_ty(local_tys, place).map(drop),
        Terminator::Goto { .. }
        | Terminator::Ret
        | Terminator::Unreachable
        | Terminator::UnwindResume
        | Terminator::Unsupported => Ok(()),
    }
}

// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Clones and comparisons that call the impl of the elements.
//!
//! `CoreCallOp::Structural` clones and compares the parts of a value without
//! calling their impls, so it only covers impls that are derived or belong to
//! the library. Over a part with any other impl, capture runs what `clone` and
//! `==` of a `Vec`, a slice, an `Option`, or a `Result` do: they call that
//! impl. So does `cmp` of an `Option` or a `Result`. The functions that only
//! pass the call on run their own bodies ([`forwards_comparison`]). The loops
//! over a `Vec` or a slice use raw pointers and uninitialized memory, so
//! [`Elements::body`] builds their MIR again from methods that have a contract.
//! Capture refuses every other `clone` or comparison of a library type over
//! such a part, for example `cmp` of a `Vec` or `clone` of an array.

use rustc_hir::LangItem;
use rustc_middle::{
    mir,
    ty::{self, TyCtxt, TypingEnv, fast_reject::SimplifiedType},
};
use rustc_span::{DUMMY_SP, def_id::DefId, sym};

use super::{
    super::calls::{core_or_alloc_def_path, implements_trivial_clone},
    Result,
    build::Builder,
    collect::{core_trait, method_of, named, vec_elem},
};

/// Functions that compare two values only by a comparison of others:
///
/// - For references, "`PartialEq::eq(*self, *other)`",
///   "`PartialEq::ne(*self, *other)`", or "`Ord::cmp(*self, *other)`".
/// - "`!self.eq(other)`", which the trait provides as `ne`.
///
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L2117-L2129
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L2175-L2183
pub(super) const FORWARDS: [&str; 4] = [
    ORD_OF_REFS,
    "core::cmp::impls::<impl core::cmp::PartialEq<&B> for &A>::eq",
    "core::cmp::impls::<impl core::cmp::PartialEq<&B> for &A>::ne",
    "core::cmp::PartialEq::ne",
];
const ORD_OF_REFS: &str = "core::cmp::impls::<impl core::cmp::Ord for &A>::cmp";

/// Whether capture runs the function `path`, one of [`FORWARDS`].
///
/// For equality the left value must have a type of the library, because capture
/// has its own rules for a type of the crate, whose impl is a captured body.
/// The right type does not matter, because the call that remains names the impl
/// for both.
pub(super) fn forwards_comparison(
    tcx: TyCtxt<'_>,
    path: &str,
    args: ty::GenericArgsRef<'_>,
) -> bool {
    let of_library = |t: ty::Ty<'_>| match *t.peel_refs().kind() {
        ty::Slice(_) => true,
        ty::Adt(adt, _) => matches!(
            core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some("alloc::vec::Vec" | "core::option::Option" | "core::result::Result")
        ),
        _ => false,
    };
    path == ORD_OF_REFS || FORWARDS.contains(&path) && of_library(args.type_at(0))
}

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Elements {
    /// `Clone::clone` of a `Vec<T>`, `<[T]>::to_vec`, and `Vec::from(&[T])`,
    /// which all end in this loop:
    ///
    /// > let mut vec = Vec::with_capacity_in(s.len(), alloc);
    /// > let mut guard = DropGuard { vec: &mut vec, num_init: 0 };
    /// > let slots = guard.vec.spare_capacity_mut();
    /// > ...
    /// > for (i, b) in s.iter().enumerate().take(slots.len()) {
    /// >     guard.num_init = i;
    /// >     slots[i].write(b.clone());
    /// > }
    ///
    /// The body is `s.iter().cloned().collect()`, which also starts with room
    /// for `s.len()` elements and clones them in order. If a `clone` panics,
    /// both drop the clones that were made and then the buffer.
    ///
    /// For a `TrivialClone` type, the library copies the bytes of all elements
    /// instead, padding included, so capture refuses this body.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/slice.rs#L396-L461
    Clone,
    /// `eq` or `ne` of a `Vec` and a `Vec`, a `[T]`, or a `&[T]`, which is
    /// "self[..] == other[..]" or "self[..] != other[..]".
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/partial_eq.rs#L6-L28
    CompareVecs { ne: bool },
    /// `eq` of two slices. If both have the same length `len`, the library
    /// calls `equal_same_length` with pointers to them, and otherwise the
    /// result is `false`. That function is:
    ///
    /// > let mut idx = 0;
    /// > while idx < len {
    /// >     // SAFETY: idx < len, so both are in-bounds and readable
    /// >     if unsafe { *lhs.add(idx) != *rhs.add(idx) } {
    /// >         return false;
    /// >     }
    /// >     idx += 1;
    /// > }
    /// >
    /// > true
    ///
    /// For a `BytewiseEq` type, the library compares all bytes at once. That
    /// has the same result, because the trait requires that
    /// "`<Self as PartialEq<Rhs>>::{eq,ne}` are equivalent to comparing the
    /// bytes".
    ///
    /// The body indexes the slices, for which the model needs their allocation.
    /// A slice of zero-sized elements may have none, and that of a `Vec` has
    /// none. So a comparison of two such slices captures, but the model refuses
    /// a run that gets to an element.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/cmp.rs#L12-L29
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/cmp.rs#L114-L160
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp/bytewise.rs#L13-L23
    CompareSlices,
}

impl Elements {
    pub(super) fn of(path: &str) -> Option<Self> {
        Some(match path {
            "<alloc::vec::Vec<T, A> as core::clone::Clone>::clone"
            | "<alloc::vec::Vec<T> as core::convert::From<&[T]>>::from"
            | "alloc::slice::<impl [T]>::to_vec" => Self::Clone,
            "core::slice::cmp::<impl core::cmp::PartialEq<[U]> for [T]>::eq" => Self::CompareSlices,
            _ => {
                let (of, method) = path.rsplit_once(">::")?;
                of.strip_prefix("alloc::vec::partial_eq::<impl core::cmp::PartialEq<")?;
                match method {
                    "eq" => Self::CompareVecs { ne: false },
                    "ne" => Self::CompareVecs { ne: true },
                    _ => return None,
                }
            }
        })
    }

    /// The MIR of the function `method` with the generic arguments `args`.
    // RUSTC-WORKAROUND(#177): no interface says how a `Vec` clones its items,
    // or how two slices compare them.
    pub(super) fn body<'tcx>(
        self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        method: DefId,
        args: ty::GenericArgsRef<'tcx>,
    ) -> Result<mir::Body<'tcx>> {
        let mut b = Builder::new(tcx, typing_env, method, args)?;
        match (self, &*b.params()) {
            (Self::Clone, &[source]) => clone_elements(&mut b, source)?,
            (Self::CompareVecs { ne }, &[lhs, rhs]) => compare_vecs(&mut b, lhs, rhs, ne)?,
            (Self::CompareSlices, &[lhs, rhs]) => compare_slices(&mut b, lhs, rhs)?,
            _ => return Err("it has other parameters".into()),
        }
        Ok(b.finish())
    }
}

fn clone_elements<'tcx>(b: &mut Builder<'tcx>, source: mir::Local) -> Result<()> {
    let tcx = b.tcx;
    let vec = b.ty(mir::RETURN_PLACE);
    let (_, elem) = vec_elem(tcx, vec)?;
    let trivial_clone = tcx.require_lang_item(LangItem::TrivialClone, DUMMY_SP);
    if implements_trivial_clone(tcx, trivial_clone, elem) {
        return Err(format!("it clones {elem:?} values by copying their bytes"));
    }
    let by_ref = b.ty(source).into();
    let into_iter = tcx.require_lang_item(LangItem::IntoIterIntoIter, DUMMY_SP);
    let iter = b.local(b.output(into_iter, &[by_ref])?);
    b.call(into_iter, &[by_ref], vec![b.mov(source)], iter);

    let iterator = core_trait(tcx, "core::iter::traits::iterator::Iterator")?;
    let cloned = named(tcx, iterator, "cloned").ok_or("no `Iterator::cloned`")?;
    let args = [b.ty(iter).into(), tcx.lifetimes.re_erased.into(), elem.into()];
    let clones = b.local(b.output(cloned, &args)?);
    b.call(cloned, &args, vec![b.mov(iter)], clones);

    let from_iterator = core_trait(tcx, "core::iter::traits::collect::FromIterator")?;
    let from_iter = named(tcx, from_iterator, "from_iter").ok_or("no `FromIterator::from_iter`")?;
    let args = [vec.into(), elem.into(), b.ty(clones).into()];
    b.call(from_iter, &args, vec![b.mov(clones)], mir::RETURN_PLACE);
    b.ret();
    Ok(())
}

fn compare_vecs<'tcx>(
    b: &mut Builder<'tcx>,
    lhs: mir::Local,
    rhs: mir::Local,
    ne: bool,
) -> Result<()> {
    let sides = [as_slice(b, lhs)?, as_slice(b, rhs)?];
    let method = if ne { sym::cmp_partialeq_ne } else { sym::cmp_partialeq_eq };
    let method = b.tcx.get_diagnostic_item(method).ok_or("no such method of `PartialEq`")?;
    let args = [pointee(b, sides[0])?.into(), pointee(b, sides[1])?.into()];
    b.call(method, &args, sides.map(|side| b.mov(side)).into(), mir::RETURN_PLACE);
    b.ret();
    Ok(())
}

/// The type of the value that the reference `side` points to.
fn pointee<'tcx>(b: &Builder<'tcx>, side: mir::Local) -> Result<ty::Ty<'tcx>> {
    b.ty(side).builtin_deref(false).ok_or_else(|| "it compares no references".into())
}

/// The slice that `side`, a reference to a `Vec`, a slice, or a `&[T]`, is
/// compared as.
fn as_slice<'tcx>(b: &mut Builder<'tcx>, side: mir::Local) -> Result<mir::Local> {
    let tcx = b.tcx;
    let of = pointee(b, side)?;
    match *of.kind() {
        ty::Slice(_) => return Ok(side),
        ty::Ref(_, to, ty::Mutability::Not) if to.is_slice() => {
            return Ok(b.value(mir::Operand::Copy(tcx.mk_place_deref(side.into()))));
        }
        _ => {}
    }
    let (_, elem) = vec_elem(tcx, of)?;
    let deref = named(tcx, tcx.require_lang_item(LangItem::Deref, DUMMY_SP), "deref");
    let slice = ty::Ty::new_slice(tcx, elem);
    let slice = b.local(ty::Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, slice));
    b.call(deref.ok_or("no `Deref::deref`")?, &[of.into()], vec![b.mov(side)], slice);
    Ok(slice)
}

fn compare_slices<'tcx>(b: &mut Builder<'tcx>, lhs: mir::Local, rhs: mir::Local) -> Result<()> {
    let tcx = b.tcx;
    let elem = |side| match pointee(b, side)?.builtin_index() {
        Some(elem) => Ok(elem.into()),
        None => Err("it compares no slices".to_owned()),
    };
    let elems = [elem(lhs)?, elem(rhs)?];
    let len_of = method_of(tcx, tcx.incoherent_impls(SimplifiedType::Slice), "len")?;
    let not_equal = tcx.get_diagnostic_item(sym::cmp_partialeq_ne).ok_or("no `PartialEq::ne`")?;
    let result = mir::RETURN_PLACE;
    let [start, head, compare, next, differ, equal, done, unequal_lens] =
        std::array::from_fn(|_| b.reserve());

    let [len, other_len, idx] = std::array::from_fn(|_| b.local(tcx.types.usize));
    b.call(len_of, &elems[..1], vec![b.copy(lhs)], len);
    b.call(len_of, &elems[1..], vec![b.copy(rhs)], other_len);
    let same = b.local(tcx.types.bool);
    let lens = Box::new((b.copy(len), b.copy(other_len)));
    b.assign(same, mir::Rvalue::BinaryOp(mir::BinOp::Eq, lens));
    b.branch(same, start, unequal_lens);
    b.enter(unequal_lens);
    b.set(result, b.boolean(false));
    b.ret();

    b.enter(start);
    b.set(idx, b.usize(0));
    b.goto(head);

    b.enter(head);
    let first = b.next_local();
    let more = b.local(tcx.types.bool);
    let bounds = Box::new((b.copy(idx), b.copy(len)));
    b.assign(more, mir::Rvalue::BinaryOp(mir::BinOp::Lt, bounds));
    b.branch(more, compare, equal);

    b.enter(compare);
    let sides = [lhs, rhs].map(|side| {
        let elem = tcx.mk_place_index(tcx.mk_place_deref(side.into()), idx);
        b.reference(ty::Mutability::Not, elem)
    });
    let unequal = b.local(tcx.types.bool);
    b.call(not_equal, &elems, sides.map(|side| b.mov(side)).into(), unequal);
    b.branch(unequal, differ, next);

    b.enter(next);
    let sum = Box::new((b.copy(idx), b.usize(1)));
    b.assign(idx, mir::Rvalue::BinaryOp(mir::BinOp::Add, sum));
    b.goto(head);

    b.enter(differ);
    b.set(result, b.boolean(false));
    b.goto(done);
    b.enter(equal);
    b.set(result, b.boolean(true));
    b.goto(done);

    b.one_round(first, head, next, done);
    b.enter(done);
    b.ret();
    Ok(())
}

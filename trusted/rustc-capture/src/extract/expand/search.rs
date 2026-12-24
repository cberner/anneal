// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The methods of `Iterator` that stop at the first item their closure picks,
//! as loops over `next`.
//!
//! The trait writes these methods with `try_fold` and nested `ControlFlow`
//! values. The slice iterators override them by a plain loop:
//!
//! > // We override the default implementation, which uses `try_fold`,
//! > // because this simple implementation generates less LLVM IR and is
//! > // faster to compile.
//! > #[inline]
//! > fn find<P>(&mut self, mut predicate: P) -> Option<Self::Item>
//! > where
//! >     Self: Sized,
//! >     P: FnMut(&Self::Item) -> bool,
//! > {
//! >     while let Some(x) = self.next() {
//! >         if predicate(&x) {
//! >             return Some(x);
//! >         }
//! >     }
//! >     None
//! > }
//!
//! The sysroot ships that loop with `next` already inlined, down to the private
//! pointers of the iterator, so [`Search::body`] builds its MIR again. The
//! default does the same steps. Each of the methods "is short-circuiting; in
//! other words, it will stop processing as soon as" the closure decides, and
//! `try_fold` is by default
//! `while let Some(x) = self.next() { accum = f(accum, x)?; }`. An iterator
//! that overrides `try_fold` gets the loop only if that does the same, too
//! ([`Pass::is_loop`]).
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/iter/macros.rs#L305-L393
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/iterator.rs#L2484-L2497
//! https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/iter/traits/iterator.rs#L2791-L3157

use rustc_hir::LangItem;
use rustc_middle::{
    mir,
    ty::{self, TyCtxt, TypingEnv},
};
use rustc_span::{DUMMY_SP, def_id::DefId};

use super::{Result, build::Builder, is_slice_iter, loops::Pass};

#[derive(Clone, Copy, PartialEq)]
pub(super) enum Search {
    /// `if predicate(&x) { return Some(x); }`, then `None`.
    Find,
    /// `if let Some(y) = f(x) { return Some(y); }`, then `None`.
    FindMap,
    /// `if f(x) { return true; }`, then `false`.
    Any,
    /// `if !f(x) { return false; }`, then `true`.
    All,
    /// `if predicate(x) { return Some(i); } i += 1;`, then `None`. The library
    /// also has `assert_unchecked(i < n)`, where `n` is the length at the
    /// start. This always holds: "when `i >= n`, `self.next()` returns `None`
    /// and the loop breaks".
    Position,
}

impl Search {
    /// The search that the method `method` of `Iterator` makes on a `self_ty`,
    /// if a loop over `next` is one.
    ///
    /// The default of `position` counts with the overflow checks of the crate.
    /// Here it is a search only for a slice iterator, which cannot yield enough
    /// items to overflow the count. Any other iterator runs the default.
    pub(super) fn of<'tcx>(
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        method: DefId,
        self_ty: ty::Ty<'tcx>,
    ) -> Option<Self> {
        let search = match tcx.item_name(method).as_str() {
            "find" => Self::Find,
            "find_map" => Self::FindMap,
            "any" => Self::Any,
            "all" => Self::All,
            "position" if is_slice_iter(tcx, self_ty) => Self::Position,
            _ => return None,
        };
        Pass::SEARCH.is_loop(tcx, typing_env, self_ty).then_some(search)
    }

    /// The MIR of `method` with the generic arguments `args`, which are the
    /// iterator and the closure type (and, before the closure, the result type
    /// of `find_map`).
    pub(super) fn body<'tcx>(
        self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        method: DefId,
        args: ty::GenericArgsRef<'tcx>,
    ) -> Result<mir::Body<'tcx>> {
        let mut b = Builder::new(tcx, typing_env, method, args)?;
        let &[iter, closure] = &*b.params() else {
            return Err("it is not a search over one closure".into());
        };
        let result = mir::RETURN_PLACE;
        let next = tcx.require_lang_item(LangItem::IteratorNext, DUMMY_SP);
        let fn_mut = tcx.require_lang_item(LangItem::FnMut, DUMMY_SP);
        let call_mut = tcx.associated_item_def_ids(fn_mut)[0];

        let closure_ty = b.ty(closure);
        let polled = b.output(next, &[args[0]])?;
        let (_, item_ty) = b.option(polled)?;
        // The loop drops neither the items it passes over nor the closure.
        if item_ty.needs_drop(tcx, typing_env) || closure_ty.needs_drop(tcx, typing_env) {
            return Err("it searches with an item or a closure that has drop glue".into());
        }
        let count = b.local(tcx.types.usize);
        let [head, found, hit, miss, none, done] = std::array::from_fn(|_| b.reserve());
        b.set(count, b.usize(0));
        b.goto(head);

        b.enter(head);
        let first = b.next_local();
        let opt = b.local(polled);
        b.call(next, &[args[0]], vec![b.copy(iter)], opt);
        b.branch_option(opt, none, found);

        b.enter(found);
        let item = b.value(b.payload(opt)?);
        let argument = if self == Self::Find {
            let by_ref = b.reference(ty::Mutability::Not, item);
            b.copy(by_ref)
        } else {
            b.mov(item)
        };
        let tuple = b.tuple_local(vec![argument]);
        let callee = b.reference(ty::Mutability::Mut, closure);
        let pick = b.local(if self == Self::FindMap { b.ty(result) } else { tcx.types.bool });
        let operands = vec![b.mov(callee), b.mov(tuple)];
        b.call(call_mut, &[closure_ty.into(), b.ty(tuple).into()], operands, pick);
        match self {
            Self::FindMap => b.branch_option(pick, miss, hit),
            Self::All => b.branch(pick, miss, hit),
            _ => b.branch(pick, hit, miss),
        }

        b.enter(hit);
        match self {
            Self::Find => b.assign(result, b.variant(b.ty(result), Some(b.mov(item)))?),
            Self::FindMap => b.set(result, b.mov(pick)),
            Self::Any => b.set(result, b.boolean(true)),
            Self::All => b.set(result, b.boolean(false)),
            Self::Position => b.assign(result, b.variant(b.ty(result), Some(b.copy(count)))?),
        }
        b.goto(done);

        b.enter(miss);
        if self == Self::Position {
            let sum = Box::new((b.copy(count), b.usize(1)));
            b.assign(count, mir::Rvalue::BinaryOp(mir::BinOp::Add, sum));
        }
        b.goto(head);

        b.enter(none);
        match self {
            Self::Any => b.set(result, b.boolean(false)),
            Self::All => b.set(result, b.boolean(true)),
            _ => b.assign(result, b.variant(b.ty(result), None)?),
        }
        b.goto(done);

        b.one_round(first, head, miss, done);
        b.enter(done);
        b.ret();
        Ok(b.finish())
    }
}

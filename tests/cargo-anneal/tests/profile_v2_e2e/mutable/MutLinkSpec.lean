-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutMir

namespace MutCursor

-- Check the public and lifecycle entry points by fully resolved name,
-- then tie every instance in the call graph to the interpreter's code
-- and arity. The test pins the full export, including the other names,
-- the type of every local and the resolved target at each call site.
def roots (fixed : Bool) : List (Nat × Method × String) :=
  [(0, .dropCursor,
    if fixed then "<table::CursorMut<'_, u64, u64> as core::ops::Drop>::drop"
    else "<table::CursorMut<'_, &[u8], &[u8]> as core::ops::Drop>::drop"),
   (1, .finish,
    if fixed then "table::CursorMut::<'_, u64, u64>::finish"
    else "table::CursorMut::<'_, &[u8], &[u8]>::finish"),
   (13, .latch,
    if fixed then "table::CursorMut::<'_, u64, u64>::latch_error"
    else "table::CursorMut::<'_, &[u8], &[u8]>::latch_error"),
   (14, .usable,
    if fixed then "table::CursorMut::<'_, u64, u64>::check_usable"
    else "table::CursorMut::<'_, &[u8], &[u8]>::check_usable"),
   (15, .close,
    if fixed then "table::CursorMut::<'_, u64, u64>::close"
    else "table::CursorMut::<'_, &[u8], &[u8]>::close"),
   (16, .removePrev,
    if fixed then "table::CursorMut::<'_, u64, u64>::remove_prev"
    else "table::CursorMut::<'_, &[u8], &[u8]>::remove_prev"),
   (34, .removeNext,
    if fixed then "table::CursorMut::<'_, u64, u64>::remove_next"
    else "table::CursorMut::<'_, &[u8], &[u8]>::remove_next"),
   (40, .insertAfter,
    if fixed then "table::CursorMut::<'_, u64, u64>::insert_after::<'_, '_, u64, u64>"
    else "table::CursorMut::<'_, &[u8], &[u8]>::insert_after::<'_, '_, &[u8], &[u8]>"),
   (52, .insertBefore,
    if fixed then "table::CursorMut::<'_, u64, u64>::insert_before::<'_, '_, u64, u64>"
    else "table::CursorMut::<'_, &[u8], &[u8]>::insert_before::<'_, '_, &[u8], &[u8]>"),
   (57, .prev,
    if fixed then "table::CursorMut::<'_, u64, u64>::prev"
    else "table::CursorMut::<'_, &[u8], &[u8]>::prev"),
   (65, .next,
    if fixed then "table::CursorMut::<'_, u64, u64>::next"
    else "table::CursorMut::<'_, &[u8], &[u8]>::next"),
   (72, .peekPrev,
    if fixed then "table::CursorMut::<'_, u64, u64>::peek_prev"
    else "table::CursorMut::<'_, &[u8], &[u8]>::peek_prev"),
   (77, .peekNext,
    if fixed then "table::CursorMut::<'_, u64, u64>::peek_next"
    else "table::CursorMut::<'_, &[u8], &[u8]>::peek_next"),
   (82, .newCursor,
    if fixed then "table::CursorMut::<'_, u64, u64>::new"
    else "table::CursorMut::<'_, &[u8], &[u8]>::new"),
   (83, .upper,
    if fixed then "table::Table::<'_, u64, u64>::upper_bound_mut::<'_, u64>"
    else "table::Table::<'_, &[u8], &[u8]>::upper_bound_mut::<'_, &[u8]>"),
   (90, .lower,
    if fixed then "table::Table::<'_, u64, u64>::lower_bound_mut::<'_, u64>"
    else "table::Table::<'_, &[u8], &[u8]>::lower_bound_mut::<'_, &[u8]>")]

def Linked (xs : List Instance) (fixed : Bool) :=
  xs.length = 96 ∧
  (roots fixed).map (fun x => xs[x.1]?.map (fun i => (i.method, i.name))) =
    (roots fixed).map (fun x => some x.2) ∧
  xs.map Instance.arguments = xs.map (fun i => Mir.arity i.method) ∧
  xs.map Instance.blocks = xs.map (fun i => Mir.code i.method)

def Both := Linked Mir.words true ∧ Linked Mir.slices false

end MutCursor

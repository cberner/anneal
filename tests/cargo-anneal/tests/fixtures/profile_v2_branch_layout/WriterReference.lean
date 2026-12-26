-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterSteps
import CountRoots
import Anneal.MirWp.V2Memory.Core

namespace LeafSlice
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp TbTrace
open WriterHeap

variable {x : Heap} {t i k : Nat} {mode : Mutability} {tys : List MirTy}
  {ls : Slots} {ts : TbTrace.Tags}

private abbrev sliceTy := MirTy.slice (.int .i8 false)

-- Append stores copies in locals 177 through 180. Reduce each list update
-- one cons at a time so the kernel need not unfold a stack of nested matches.
theorem setLive {α : Type} {xs : List α} {old : α}
    (live : Trusted.MirSemantics.getElem? xs i = some old) (v : α) :
    Trusted.MirSemantics.setElem? xs i v = some (xs.set i v) := by
  induction xs generalizing i with
  | nil => cases live
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      rw [Trusted.MirSemantics.setElem?, ih live]
      rfl

theorem putLive {old : Option Val} {prev tv : TbTagVal} {v : Val}
    (live : Trusted.MirSemantics.getElem? ls i = some (.immediate old))
    (tagged : Trusted.MirSemantics.getElem? ts i = some prev) :
    put i ls ts v tv = some (ls.set i (slot v), ts.set i tv) := by
  rw [put, live, setLive live, setLive tagged]

-- Both the builder's page and append's shared arguments can be borrowed
-- with &*p. Invert slice validity to bound the Tree Borrows access, even
-- for an empty slice or a slice starting inside the allocation.
theorem refDeref {m : MemoryState} {id : Nat} {off len : UInt64}
    (valid : Valid m x) (active : (x.path id).active t)
    (slice : refValidInMem m mode (.slice (.int .i8 false))
      (.slicePtr ⟨some id, off, .isize⟩ len) = .ok ())
    (ty : Trusted.MirSemantics.getElem? tys i =
      some (.ref mode (.slice (.int .i8 false))))
    (val : Trusted.MirSemantics.getElem? ls i =
      some (slot (.slicePtr ⟨some id, off, .isize⟩ len)))
    (tv : Trusted.MirSemantics.getElem? ts i = some (tag t)) :
    WriterSteps.Reads x m {} k tys ls ts
      (.ref .shared (.slice (.int .i8 false)))
      (.ref .shared ⟨i, [.deref]⟩) (.slicePtr ⟨some id, off, .isize⟩ len)
      (tag x.next) (fun y => (y.path id).reader x.next) := by
  intro st eq
  subst m
  let ptr : PtrVal := ⟨some id, off, .isize⟩
  have raw : sliceFromRawPartsCheck st.mem false 1 0 ptr len =
      .ok (.slicePtr ptr len) := by
    have check := sliceCheck_of_refValidInMem slice
    cases mode with
    | shared => exact check
    | «mut» => exact sliceCheck_shared_of_mut check
  let ⟨a, found, alive, bound, _⟩ :=
    (sliceFromRawPartsCheck_u8_inv raw).2.2.2 id rfl
  have alloc : SharedHeap.Found st.mem id a.bytes.length :=
    ⟨a, (CountRoots.miriFindAllocation_eq _ _).trans found, alive, rfl⟩
  let ⟨y, step, ok, more, fresh⟩ := WriterHeap.borrow (ptr := ptr)
    (len := len.toNat * 1) rules valid alloc active rfl
    (by rw [Nat.mul_one]; exact bound)
  have good : refValidInMemTb (x.apply st).mem .shared sliceTy
      (.slicePtr ptr len) {} none [] = .ok () :=
    refValidInMem_of_sliceCheck (reqMut := .shared) raw
  change tbReborrowVal (x.apply st) none .default_ false (.ref .shared sliceTy)
    (.slicePtr ptr len) (tag t) {} none [] =
      .ok (y.apply st, tag x.next) at step
  refine ⟨y, ?_, ok, more, fresh⟩
  change evalRefRvalueTb {} k tys ls ts (x.apply st) (.ref .shared sliceTy)
    .shared ⟨i, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
  rw [ty, val, tv]
  cases mode <;>
    dsimp only [slot, readSlotValTb, Option.getD] <;>
    rw [good, step] <;> rfl

end LeafSlice

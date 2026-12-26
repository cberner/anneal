-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafMakeEntry
public import ReadAccessor

@[expose] public section

namespace Search.MakeEntry
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.LeafField (leaf)
open Insert (Make WidthsOk)

variable {cm : CallerMemory} {p : PtrVal} {len : UInt64} {fmt : Layout}
  {raw : Bytes} {s : StateTb} {t y : TbTagVal}

private theorem stays (plain : PlainSlice (entryMemoryWithCaller cm) (p,len) raw)
    (pos : 0 < raw.length) (n : Nat) (fmt : Layout) :
    refsStayInCallerMem cm leaf (Caller.contents fmt n p len) = true := by
  cases Caller.resident_byte plain with
  | inl empty =>
    have bad := empty.2
    change len.toNat * 1 = 0 at bad
    rw [Nat.mul_one,show len.toNat = raw.length from plain.size] at bad
    exact False.elim (Nat.ne_of_gt pos bad)
  | inr backed =>
    let ⟨id,a,alloc,find,_⟩ := backed
    have eq : refAllocIds leaf (Caller.contents fmt n p len) = [id] := by
      cases p with
      | mk i off w =>
        change i = some id at alloc
        subst i
        unfold Caller.contents
        cases fmt.keyWidth <;> cases fmt.valueWidth <;> rfl
    have here : findAllocation id cm.allocations = some a := find
    unfold refsStayInCallerMem
    rw [eq]
    change (Option.isSome (findAllocation id cm.allocations) && true) = true
    rw [here]
    rfl

private theorem leave_eq (p : PtrVal) (len : UInt64) (fmt : Layout) (t : TbTagVal)
    (s : StateTb) (n : Nat) (y : TbTagVal) :
    let a := source p len fmt t
    evalStepTbWithState Insert.prog {} 0 (a.finished s n y) =
      Caller.leaveAccessor (a.finished s n y) leaf (a.value n) (a.resultTag y)
        (a.finalSlots n) := rfl

theorem final (plain : PlainSlice (entryMemoryWithCaller cm) (p,len) raw)
    (pos : 0 < raw.length)
    (valid : validCallerMemory cm = true) (mem : s.mem = entryMemoryWithCaller cm)
    (caller : s.callerMem = cm) (top : Top s 1 []) (page : View s (.slicePtr p len) y raw)
    (fmt : Layout) (t : TbTagVal) (n : Nat) :
    evalStepTbWith Insert.prog tbProgramMeta 0 ((source p len fmt t).finished s n y) =
      .done (.returned ⟨Caller.contents fmt n p len,cm⟩) := by
  let a := source p len fmt t
  have over : Stable s (a.finished s n y) := overlay _ _
  refine Caller.finishAccessor (leave_eq p len fmt t s n y) (fun _ => rfl) valid
    mem caller (over.top top) (stays plain pos n fmt) ?_
  intro u keep
  have view := page.keep (over.toPreserve.trans keep)
  let ⟨ok,safe,owned⟩ := Insert.Make.validResult (a := a) view n
  let ⟨z,r,share,_⟩ := view.live.share
  exact ⟨ok,safe,owned,z,_,a.resultShare n share⟩

end Search.MakeEntry

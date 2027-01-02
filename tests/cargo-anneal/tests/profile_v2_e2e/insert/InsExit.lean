-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsBook
public import InsFrameRoot

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec
open Ledger (resident)

def Result (cm : CallerMemory) (s : StateTb) (b : Bool) :=
  ∃ n, SharedBorrow.Run prog tbProgramMeta (.returned ⟨.bool b,cm⟩) s n

theorem Result.before {s u : StateTb} {cm : CallerMemory} {b : Bool}
    (h : Result cm u b) (reach : Steps prog s u) : Result cm s b := by
  induction reach with
  | refl => exact h
  | tail _ step ih =>
    let ⟨n, r⟩ := h
    exact ih ⟨n + 1, .step
      ((TbChoice.step_iff (TbChoice.fixed_of_exact rfl _)).mp step) r⟩

/-- Early failures leave both argument slots immediate. A completed
space computation leaves both in memory and retires them in order. -/
inductive Mode where
  | early
  | late (key value : Pad)

namespace Mode

def pads : Mode → List Pad
  | .early => []
  | .late k v => [k,v]

abbrev slots (mode : Mode) (f : Inspect) (id : Nat) (b : Bool) (ac : LocalSlot) :=
  (match mode with
  | .early => f.first (flag b) ac
  | .late _ _ => f.head (flag b) (resident (id+1)) (resident (id+2)) ac) ++
    List.replicate 10 dead ++ [unset] ++ List.replicate 9 dead ++ [unset] ++ Inspect.tail29

abbrev tags (mode : Mode) (f : Inspect) :=
  match mode with
  | .early => f.clean
  | .late _ _ => f.labels .none .none .none ++ List.replicate 58 TbTagVal.none

abbrev stop (mode : Mode) (f : Inspect) (s : StateTb) (id : Nat) (b : Bool) (success : Bool) :=
  outer.atPc s 2 (if success then 37 else 38) (if success then 14 else 0)
    (mode.slots f id b (resident id)) (mode.tags f)

abbrev ret (mode : Mode) (f : Inspect) (s : StateTb) (id : Nat) (b : Bool) :=
  outer.atPc s 2 39 0 (mode.slots f id b dead) (mode.tags f)

variable {mode : Mode} {s u : StateTb} {m : MemoryState} {ac : Pad}

private theorem transfer (close : tbExitFrameAndClean s 1 [] = .ok u)
    (ls : List LocalSlot) : tbExitFrameAndClean s 1 ls = tbRetireSlots u ls := by
  unfold tbExitFrameAndClean at close ⊢
  cases he : miriExitCallFrame s.mem s.tbState 1 with
  | err => rw [he] at close; cases close
  | ok state =>
    rw [he] at close
    cases close
    rfl

theorem retire (f : Inspect) (b : Bool)
    (h : Ledger (Ledger.after m ac) mode.pads s) :
    ∃ z, tbRetireSlots s (mode.slots f m.nextAllocId b dead) = .ok z ∧
      z.callerMem = s.callerMem ∧ Restored z.callerMem z.mem := by
  cases mode with
  | early =>
    refine ⟨s,rfl,rfl,?_⟩
    rw [h.mem]
    exact h.valid
  | late k v =>
    let ⟨u,first,mid,caller,_⟩ := Ledger.release (x := k) (pads := [v]) h
    let ⟨z,second,last,prior,_⟩ := mid.release
    refine ⟨z,?_,prior.trans caller,by rw [last.mem]; exact last.valid⟩
    let tail := [live f.d.k,live f.d.v,dead] ++ List.replicate 10 dead ++
      [unset] ++ List.replicate 9 dead ++ [unset] ++ Inspect.tail29
    change (match deallocateLocalTb s (resident (Ledger.after m ac).nextAllocId) with
      | .error k => Except.error k
      | .ok w => tbRetireSlots w (resident (m.nextAllocId+2) :: tail)) = _
    rw [first]
    change (match deallocateLocalTb u
        (resident (Ledger.after (Ledger.after m ac) k).nextAllocId) with
      | .error k => Except.error k
      | .ok w => tbRetireSlots w tail) = _
    rw [second]
    rfl

theorem exit (f : Inspect) (b : Bool) (top : Top s 1 [])
    (h : Ledger (Ledger.after m ac) mode.pads s) :
    ∃ z, tbExitFrameAndClean s 1 (mode.slots f m.nextAllocId b dead) = .ok z ∧
      z.callerMem = s.callerMem ∧ Restored z.callerMem z.mem := by
  let ⟨u,done,pres,empty⟩ := clean top (slots := []) (fun _ => rfl)
  let ⟨z,ok,caller,restored⟩ := mode.retire f b (h.keep pres (.inr empty))
  exact ⟨z,(transfer done _).trans ok,caller.trans pres.caller,restored⟩

end Mode
end Insert

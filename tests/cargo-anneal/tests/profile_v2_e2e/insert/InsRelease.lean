-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsExit

@[expose] public section

namespace Insert.Mode

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec
open Ledger (resident)

variable {mode : Mode} {start s u : StateTb} {m : MemoryState} {ac : Pad}

private theorem lastStep (mode : Mode) (f : Inspect) (s : StateTb) (id : Nat) (b : Bool) :
    evalStepTbWithState prog tbProgramMeta 0 (mode.ret f s id b) =
    match tbExitFrameAndClean (mode.ret f s id b) 1 (mode.slots f id b dead) with
    | .error k => .fault k
    | .ok z => .done (.returned ⟨.bool b,extractReturnMemoryV2 z.callerMem z.mem
        (mode.slots f id b dead)⟩,{z with frames := []}) := by
  cases mode <;> rfl

theorem terminal (f : Inspect) (b : Bool) (top : Top s 1 [])
    (h : Ledger (Ledger.after m ac) mode.pads s) :
    Result s.callerMem (mode.ret f s m.nextAllocId b) b := by
  let st := mode.ret f s m.nextAllocId b
  have eq : Stable s st := overlay _ _
  let ⟨u,done,caller,restored⟩ := mode.exit f b (eq.top top) (h.stable eq)
  refine ⟨1,.done ?_⟩
  unfold evalStepTbWith
  rw [mode.lastStep]
  change tbExitFrameAndClean (mode.ret f s m.nextAllocId b) 1 _ = _ at done
  rw [done]
  dsimp only
  rw [restored.extract,caller,eq.caller]

private theorem retireSeven {ls ls' : List LocalSlot} {ts : List TbTagVal}
    {block pc id : Nat}
    (slot : Borrowed.get ls 7 = some (resident id))
    (slots : Borrowed.set ls 7 dead = some ls')
    (tags : Borrowed.set ts 7 .none = some ts)
    (drop : deallocateLocalTb (outer.atPc s 2 block pc ls ts) (resident id) = .ok u) :
    evalStatementTb {} body_2 (outer.frame 2 block pc ls ts) outer.rest
      (outer.atPc s 2 block pc ls ts) (.storageDead 7) =
      .step (outer.atPc u 2 block (pc+1) ls' ts) := by
  change (match Borrowed.get ls 7 with
    | none => StepResult.fault FaultKind.unsupported
    | some old =>
      match Borrowed.set ls 7 dead, Borrowed.set ts 7 .none,
          deallocateLocalTb (outer.atPc s 2 block pc ls ts) old with
      | some xs,some ys,.ok w => .step (outer.atPc w 2 block (pc+1) xs ys)
      | some _,some _,.error k => .fault k
      | _,_,_ => .fault .unsupported) = _
  rw [slot]
  dsimp only
  rw [slots,tags,drop]

private theorem relinquish (mode : Mode) (f : Inspect) (s : StateTb) (id : Nat)
    (b success : Bool) (drop : deallocateLocalTb (mode.stop f s id b success) (resident id) = .ok u) :
    Steps prog (mode.stop f s id b success) (mode.ret f u id b) := by
  let mid := outer.atPc u 2 (if success then 37 else 38) (if success then 15 else 1)
    (mode.slots f id b dead) (mode.tags f)
  refine Steps.move (t := mid) ?_ ?_
  · cases mode <;> cases success <;> exact statement (body := body_2) rfl rfl rfl rfl
      (retireSeven rfl rfl rfl drop)
  · cases success <;> exact Steps.one rfl

theorem close (f : Inspect) (b success : Bool) (book : Book start s (ac :: mode.pads)) :
    Result start.callerMem (mode.stop f s start.mem.nextAllocId b success) b := by
  let id := start.mem.nextAllocId
  let st := mode.stop f s id b success
  have eq : Stable s st := overlay _ _
  let ⟨u,drop,top,caller,rest⟩ := (book.stable eq).first
  have result := mode.terminal f b top rest
  rw [caller] at result
  exact result.before (mode.relinquish f s id b success drop)

end Insert.Mode

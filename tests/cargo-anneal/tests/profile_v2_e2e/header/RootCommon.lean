-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RootInput

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState

abbrev root : Link := ⟨1,none,none,[]⟩
noncomputable abbrev prog := entryProgForBody program
noncomputable abbrev opened (cm : CallerMemory) (tb : MiriTbState) : StateTb :=
  { SharedBorrow.rooted cm with nextFrameId := 2, tbState := tb, memTags := [] }
noncomputable abbrev framed (cm : CallerMemory) : StateTb :=
  opened cm (SharedBorrow.entered (SharedBorrow.rooted cm).tbState.allocTrees)

noncomputable def leave (s : StateTb) (v : Val) (ls : List LocalSlot) :
    StepResult StateTb (TerminalOut × StateTb) :=
  match tbExitFrameAndClean s 1 ls with
  | .error k => .fault k
  | .ok u => .done (.returned ⟨v,extractReturnMemoryV2 u.callerMem u.mem ls⟩,{u with frames := []})

variable {p : Program} {s t u : StateTb}

private theorem follow (reach : Steps p s t) {o : TerminalOut}
    (run : ∃ n, SharedBorrow.Run p tbProgramMeta o t n)
    (fixed : programChoicesExactV2 p = true := by rfl) :
    ∃ n, SharedBorrow.Run p tbProgramMeta o s n := by
  induction reach with
  | refl => exact run
  | tail _ step ih =>
    let ⟨n, r⟩ := run
    exact ih ⟨n + 1, .step
      ((TbChoice.step_iff (TbChoice.fixed_of_exact fixed _)).mp step) r⟩

abbrev Exact (id : Nat) (q : Query) (v : Val) : Prop :=
  WellFormedTbWith (prog id) tbProgramMeta q ∧
    ¬ DivergesTbWith (prog id) tbProgramMeta q ∧
    ∀ out, BehaviorTbWith (prog id) tbProgramMeta q out ↔
      out = .returned ⟨v,q.callerMem⟩

theorem finish {cm : CallerMemory} {id b i : Nat} {vs : List Val} {v : Val}
    {ls : List LocalSlot} {ts : List TbTagVal} (valid : validCallerMemory cm = true)
    (enter : initStateTbWith (prog id) tbProgramMeta ⟨vs,cm⟩ = .ok s)
    (steps : Steps (prog id) s (root.atPc (framed cm) id b i ls ts))
    (exit : evalStepTbWithState (prog id) tbProgramMeta 0
      (root.atPc (framed cm) id b i ls ts) =
      leave (root.atPc (framed cm) id b i ls ts) v ls)
    (plain : ∀ st : StateTb, tbRetireSlots st ls = .ok st) :
    Exact id ⟨vs,cm⟩ v := by
  let u := root.atPc (framed cm) id b i ls ts
  have top : Top u 1 [] := ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  let ⟨z,done,keep,_⟩ := clean (slots := ls) top plain
  have last : evalStepTbWith (prog id) tbProgramMeta 0 u = .done (.returned ⟨v,cm⟩) := by
    unfold evalStepTbWith
    rw [exit]
    unfold leave
    rw [done]
    dsimp only
    have mem : u.mem = entryMemoryWithCaller cm := (SharedBorrow.rooted_preserves cm).1
    have caller : u.callerMem = cm := (SharedBorrow.rooted_preserves cm).2.1
    rw [keep.mem,keep.caller,mem,caller,extractReturnMemoryV2_entryMemory,
      extractCallerMemory_entry _ valid]
  let ⟨_,run⟩ := follow steps ⟨1,.done last⟩
  exact SharedBorrow.Run.exact_result enter run

end Branch

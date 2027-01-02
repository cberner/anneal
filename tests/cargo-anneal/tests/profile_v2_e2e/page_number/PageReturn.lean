-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PageInput

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState

abbrev root : Link := ⟨1,none,none,[]⟩
noncomputable abbrev prog := entryProgForBody program pageDef
noncomputable abbrev opened (cm : CallerMemory) (tb : MiriTbState) : StateTb :=
  { SharedBorrow.rooted cm with nextFrameId := 2, tbState := tb, memTags := [] }
noncomputable abbrev framed (cm : CallerMemory) : StateTb :=
  opened cm (SharedBorrow.entered (SharedBorrow.rooted cm).tbState.allocTrees)

theorem enter {cm : CallerMemory} (valid : validCallerMemory cm = true)
    {xs : Bytes} (size : xs.length = 8) :
    initStateTbWith prog tbProgramMeta ⟨[array xs],cm⟩ =
      .ok (pageStart root (framed cm) xs) := by
  let ⟨a,b,c,d,e,f,g,k,eq⟩ := eight size
  subst xs
  let xs : Bytes := [a,b,c,d,e,f,g,k]
  change (if !validCallerMemory cm then Except.error FaultKind.unsupported
    else if !checkArgsMatchV2 [array xs] [octets] then .error .unsupported
    else match miriBeginFrame (SharedBorrow.rooted cm).tbState 1 with
      | .err _ _ => .error .undefined
      | .ok tb => .ok (pageStart root (opened cm tb) xs)) = _
  have ok : checkArgsMatchV2 [array xs] [octets] = true := by
    change (checkValV2 (array xs) octets && true) = true
    rw [valid_input (xs := xs) rfl]
    rfl
  rw [valid,ok,SharedBorrow.beginFrame (SharedBorrow.rooted_preserves cm).2.2]
  rfl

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

theorem returns {cm : CallerMemory} (valid : validCallerMemory cm = true)
    {xs : Bytes} (size : xs.length = 8) :
    let input : Query := ⟨[array xs],cm⟩
    WellFormedTbWith prog tbProgramMeta input ∧
    ¬ DivergesTbWith prog tbProgramMeta input ∧
    ∀ out, BehaviorTbWith prog tbProgramMeta input out ↔ out = .returned ⟨number xs,cm⟩ := by
  let s := framed cm
  let u := pageEnd root s xs
  let ls := callSlots xs (live (number xs)) dead dead dead dead dead
  have top : Top u 1 [] := ⟨[],rfl,Nat.lt_succ_self 1,ReadTree.Every.nil,ReadTree.Every.nil⟩
  have exit : evalStepTbWithState prog tbProgramMeta 0 u = leave u (number xs) ls := rfl
  let ⟨z,done,keep,_⟩ := clean (slots := ls) top (fun _ => rfl)
  have last : evalStepTbWith prog tbProgramMeta 0 u = .done (.returned ⟨number xs,cm⟩) := by
    unfold evalStepTbWith
    rw [exit]
    unfold leave
    rw [done]
    dsimp only
    have mem : u.mem = entryMemoryWithCaller cm := (SharedBorrow.rooted_preserves cm).1
    have caller : u.callerMem = cm := (SharedBorrow.rooted_preserves cm).2.1
    rw [keep.mem,keep.caller,mem,caller,extractReturnMemoryV2_entryMemory,
      extractCallerMemory_entry _ valid]
  let steps := page_number pageDef root s size
  let ⟨_,run⟩ := follow steps ⟨1,.done last⟩
  exact SharedBorrow.Run.exact_result (enter valid size) run

end Branch

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WordCompare
import Anneal.MirSymExec.V2.Program.Tags
import Anneal.MirSymExec.V2.Program.Arguments

/-!
# Fixed-width separators

The generic branch builder asks for the key width before choosing a
separator. The selected u64 instantiation returns a reborrow of the left
slice. Its default Key method also returns that slice when called directly.
-/

namespace Fixed
open Spec Captured Trusted.MirAst Trusted.MirSemantics WordDecode
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

theorem width : Establishes program 9 body_9 fixedWidth := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have he : q.args = [] := checkArgsMatchV2_nil_iff.mp hq.2.1
  refine ⟨.returned ⟨.optionVal (some (word 8)), q.callerMem⟩, rfl, ?_⟩
  rw [he]
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  exact runsV2_done (evalStepV2_return_entry_ok hq.1 rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

private abbrev borrowed (v : Val) : Val := .adtVal 0 (.tuple [v])

-- Both paths reborrow the first argument, build the Borrowed variant
-- and return it with the original reference and the original memory.
private theorem stays {cm : CallerMemory} {id : Option AllocId}
    {off n : UInt64}
    (h : valid (entryMemoryWithCaller cm) ⟨id, off, .isize⟩ n) :
    refsStayInCallerMem cm ty_17
      (borrowed (key ⟨id, off, .isize⟩ n)) = true := by
  have ok := refsStayInCallerMem_of_refValid h
  cases id <;> exact ok

private theorem good {m : MemoryState} {id : Option AllocId}
    {off n : UInt64} (h : valid m ⟨id, off, .isize⟩ n) :
    refsValidInMem m ty_17 (borrowed (key ⟨id, off, .isize⟩ n)) = true := by
  have ok := refsValidInMem_of_refValid h
  change (refsValidInMem m sharedTy (key ⟨id, off, .isize⟩ n) && true) = true
  rw [ok]
  rfl

private theorem default_method {cm : CallerMemory}
    (hc : validCallerMemory cm = true)
    {i j : Option AllocId} {off n : UInt64} (off' n' : UInt64)
    (ha : valid (entryMemoryWithCaller cm) ⟨i, off, .isize⟩ n) :
    let v := key ⟨i, off, .isize⟩ n
    let w := key ⟨j, off', .isize⟩ n'
    RunsV2 (entryProgForBody program 10)
      (fun o => o = .returned ⟨borrowed v, cm⟩)
      (enter root 10 body_10 cm (entryMemoryWithCaller cm) [v, w]) := by
  intro v w
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_assign_local
    (cm := cm) (m := entryMemoryWithCaller cm) rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl ha rfl)
    rfl rfl) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl
    rfl rfl rfl rfl (stays ha) (good ha) ?_ rfl rfl) rfl
  cases i <;> rfl

private theorem branch {cm : CallerMemory} (hc : validCallerMemory cm = true)
    {i j : Option AllocId} {off n : UInt64} (off' n' : UInt64)
    (ha : valid (entryMemoryWithCaller cm) ⟨i, off, .isize⟩ n) :
    let v := key ⟨i, off, .isize⟩ n
    let w := key ⟨j, off', .isize⟩ n'
    RunsV2 (entryProgForBody program 7)
      (fun o => o = .returned ⟨borrowed v, cm⟩)
      (enter root 7 body_7 cm (entryMemoryWithCaller cm) [v, w]) := by
  intro v w
  have hf := fresh_entry cm
  have hr := readable_int_option .isize false (some (word 8)) rfl
  let m := entryMemoryWithCaller cm
  let mem := spill m (.option (.int .isize false)) (.optionVal (some (word 8)))
    (optionLayout .isize)
  let next := released mem (address m)
  let ⟨freed, restored⟩ := (restored_entry hc).release hr
  let ⟨xs, added, _⟩ := restored.2.2
  have extra : ∃ xs, next.allocations = m.allocations ++ xs := ⟨xs, added⟩
  have hb := (WordCompare.stable (next := next) ha extra).1
  -- The width call leaves Some(8) in a temporary. is_some borrows
  -- it before the enclosing frame releases the temporary.
  apply segment_sound (stop := fun _ => false) (fuel := 24)
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨hf, hr⟩, rfl,
    option_isSome (load_option hf hr rfl rfl) rfl, rfl, freed, ?_⟩
  refine runsV2_step (evalStepV2_assign_local
    (cm := cm) (m := next) rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl hb rfl)
    rfl rfl) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (stays ha) (good hb) ?_ rfl rfl) ?_
  · cases i <;> rfl
  · exact congrArg (fun cm => TerminalOut.returned ⟨borrowed v, cm⟩)
      (restored.extract _)

theorem branch_cut : Establishes program 7 body_7 borrowedLeft := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  let ⟨i, off, n, j, off', n', args, ha, _⟩ :=
    WordCompare.slices (q := q) hq.2.1 hq.2.2.1
  let v := key ⟨i, off, .isize⟩ n
  refine ⟨.returned ⟨borrowed v, q.callerMem⟩, ?_, ?_⟩
  · unfold borrowedLeft
    rw [args]
  · rw [args]
    exact branch (j := j) hq.1 off' n' ha

theorem default_cut : Establishes program 10 body_10 borrowedLeft := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  let ⟨i, off, n, j, off', n', args, ha, _⟩ :=
    WordCompare.slices (q := q) hq.2.1 hq.2.2.1
  let v := key ⟨i, off, .isize⟩ n
  refine ⟨.returned ⟨borrowed v, q.callerMem⟩, ?_, ?_⟩
  · unfold borrowedLeft
    rw [args]
  · rw [args]
    exact default_method (j := j) hq.1 off' n' ha

theorem law {p : Program} {i : Nat} {name : String}
    (verified : Specifies p i name borrowedLeft)
    (order : ∀ a b : Bytes, a.length = 8 → b.length = 8 →
      (compareWords a b = .less ↔ readNat 8 a < readNat 8 b)) :
    FixedLaw p i := by
  intro body q v w a b hb hv ha bytes _ len size lt
  let ⟨other, found, _, runs⟩ := verified
  rw [hb] at found
  cases found
  let ⟨out, model, exactOut⟩ := runs q hv
  unfold borrowedLeft at model
  rw [ha] at model
  cases model
  exact ⟨v, a, exactOut, bytes, rfl, len, (order a b len size).mp lt⟩

end Fixed

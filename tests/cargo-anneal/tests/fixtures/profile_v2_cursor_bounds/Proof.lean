-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import Anneal.MirWp.V2StepShield
import Anneal.MirSymExec.V2.Program.Contract

namespace Proof
open Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Captured

abbrev bytes : MirTy := .slice (.int .i8 false)

abbrev key (id : Option AllocId) (off len : UInt64) : Val :=
  .slicePtr ⟨id, off, .isize⟩ len

abbrev pack (i : Nat) (v : Val) : Val := .adtVal i (.tuple [v])
abbrev empty (i : Nat) : Val := .adtVal i (.tuple [])

private abbrev run (i : Nat) (b : Body) (cm : CallerMemory) (arg out : Val) : Prop :=
  RunsV2 (entryProgForBody program i) (fun o => o = .returned ⟨out, cm⟩)
    (stateV2 (frameV2 i 0 0 (initLocalsLoop b [arg] 0 b.locals))
      cm (entryMemoryWithCaller cm))

-- Reading the active Bound field retags the borrowed key. Use the
-- reference-validity fact supplied by the entry check at this step and at
-- the reborrow that follows it.
private theorem copy_valid {tys : List MirTy} {ls : List LocalSlot} {m : MemoryState}
    {op : Operand} {vts : List VTableDesc} {v : Val}
    (hr : refValidInMem m .shared bytes v = .ok ())
    (read : evalOperandToSlotV2 tys ls m op = .ok (.ref .shared bytes, some v, ls, m)) :
    evalRvalueV2 tys ls m (.ref .shared bytes) (.useRetag op) vts = .ok (v, ls, m) := by
  unfold evalRvalueV2
  dsimp only
  rw [read]
  dsimp only
  rw [refsValidInMem_of_refValid hr]
  rfl

private theorem payload {v : Val} {lay : StructLayout}
    (h : checkValV2 v (.struct_ lay [.ref .shared bytes]) = true) :
    ∃ id off len, v = .tuple [key id off len] := by
  let ⟨xs, eq, hxs⟩ := checkValV2_struct_iff.mp h
  let ⟨x, rest, shape, hx, tail⟩ := checkValV2List_cons_iff.mp hxs
  rw [checkValV2List_nil_iff.mp tail] at shape
  rw [eq, shape]
  cases checkValV2_ref_iff.mp hx with
  | inl thin => cases thin.1
  | inr fat =>
    cases fat with
    | inr dyn =>
      let ⟨_, bad⟩ := dyn.1
      cases bad
    | inl slice =>
      let ⟨p, n, ex, width⟩ := slice.2
      rw [ex]
      cases p with
      | mk id off w =>
        change w = .isize at width
        subst w
        exact ⟨id, off, n, rfl⟩

private theorem ref_valid {cm : CallerMemory} {id : Option AllocId} {off len : UInt64}
    (h : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared bytes)
      (key id off len) = true) :
    refValidInMem (entryMemoryWithCaller cm) .shared bytes (key id off len) = .ok () := by
  change (match refValidInMem (entryMemoryWithCaller cm) .shared bytes (key id off len) with
    | .ok () => true | .error _ => false) = true at h
  cases e : refValidInMem (entryMemoryWithCaller cm) .shared bytes (key id off len) with
  | ok u => cases u; rfl
  | error _ => rw [e] at h; cases h

-- The caller supplies an arbitrary valid reference or no key. Invert the
-- checked enum and its single payload field to recover the three cases.
-- Use their exact runs to prove termination, safety and the returned gap.
private theorem establishes (i : Nat) (b : Body) (upper : Bool)
    (body : Trusted.MirSemantics.getElem? program.bodies i = some b)
    (adm : BodyStaticAdmittedV2 program b = true)
    (plain : PlainEntry program i b)
    (params : (b.locals.drop 1).take b.argumentCount = [ty_8])
    (unbounded : ∀ cm, validCallerMemory cm = true →
      run i b cm (empty 2) (empty (if upper then 1 else 0)))
    (included : ∀ cm, validCallerMemory cm = true → ∀ id off len,
      refValidInMem (entryMemoryWithCaller cm) .shared bytes (key id off len) = .ok () →
      run i b cm (pack 0 (key id off len)) (pack (if upper then 3 else 2) (key id off len)))
    (excluded : ∀ cm, validCallerMemory cm = true → ∀ id off len,
      refValidInMem (entryMemoryWithCaller cm) .shared bytes (key id off len) = .ok () →
      run i b cm (pack 1 (key id off len)) (pack (if upper then 2 else 3) (key id off len))) :
    Establishes program i b (Spec.gap upper) := by
  refine ⟨body, adm, ?_⟩
  intro q hv
  have hi := plain.init hv
  have finish : ∀ arg out, q.args = [arg] →
      Spec.gap upper q = some (.returned ⟨out, q.callerMem⟩) →
      run i b q.callerMem arg out →
      WellFormedV2 (entryProgForBody program i) q ∧
        ∃ out, Spec.gap upper q = some out ∧
          BehaviorV2 (entryProgForBody program i) q out ∧
          ¬ DivergesV2 (entryProgForBody program i) q ∧
          SatisfiesPostV2 (entryProgForBody program i) q (fun o => o = out) := by
    intro arg out he post ran
    rw [he] at hi
    let ⟨_, result⟩ := execProgV2_of_runsV2 hi ran
    let ⟨hw, hb, hn, hp⟩ := spec_and_behaviorV2_of_exec_eq result
    exact ⟨hw, _, post, hb, hn, hp _ rfl⟩
  let ⟨hc, ha, hr, _, _⟩ := hv
  rw [params] at ha hr
  let ⟨v, vs, args, hv, hvs⟩ := checkArgsMatchV2_cons_iff.mp ha
  let ⟨j, p, shape, hp⟩ := checkValV2_adtEnum_iff.mp hv
  rw [checkArgsMatchV2_nil_iff.mp hvs, shape] at args
  rw [args] at hr
  cases j with
  | zero =>
    change checkValV2 p ty_5 = true at hp
    let ⟨id, off, len, ep⟩ := payload hp
    subst p
    change ((refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .shared bytes)
      (key id off len) && true) && true) = true at hr
    have h := ref_valid (bool_and_left (bool_and_left hr))
    apply finish _ _ args _ (included _ hc _ _ _ h)
    unfold Spec.gap
    rw [args]
    rfl
  | succ j =>
    cases j with
    | zero =>
      change checkValV2 p ty_6 = true at hp
      let ⟨id, off, len, ep⟩ := payload hp
      subst p
      change ((refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .shared bytes)
        (key id off len) && true) && true) = true at hr
      have h := ref_valid (bool_and_left (bool_and_left hr))
      apply finish _ _ args _ (excluded _ hc _ _ _ h)
      unfold Spec.gap
      rw [args]
      rfl
    | succ j =>
      cases j with
      | zero =>
        change checkValV2 p ty_7 = true at hp
        let ⟨xs, ep, hx⟩ := checkValV2_struct_iff.mp hp
        rw [checkValV2List_nil_iff.mp hx] at ep
        subst p
        apply finish _ _ args _ (unbounded _ hc)
        unfold Spec.gap
        rw [args]
        rfl
      | succ _ => cases hp

-- Reduce one statement or terminator whose operands are fixed by the
-- current variant. Normalize the resulting projections after each step.
local macro "advance" : tactic =>
  `(tactic| (refine runsV2_step rfl ?_; try dsimp only))

-- The unbounded arm constructs an empty variant. The two keyed arms
-- extract the slice, reborrow it, and construct the result. The reference
-- still belongs to caller memory and the caller allocations are unchanged.
local macro "unbounded_run" : tactic =>
  `(tactic| (
    intro cm hc
    advance
    advance
    advance
    advance
    advance
    exact runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl) rfl))

local macro "keyed_run" : tactic =>
  `(tactic| (
    intro cm hc id off len hr
    advance
    advance
    advance
    advance
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (copy_valid hr rfl) rfl) ?_
    advance
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hr) rfl) ?_
    advance
    advance
    advance
    advance
    have stay := refsStayInCallerMem_of_refValid hr
    have valid := refsValidInMem_of_refValid hr
    refine runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl rfl rfl rfl
      rfl ?_ ?_ ?_) rfl
    · cases id <;> exact stay
    · change (refsValidInMem _ (.ref .shared bytes) (key id off len) && true) = true
      rw [valid]
      rfl
    · cases id <;> rfl))

private theorem lower : Establishes program 0 body_0 (Spec.gap false) := by
  refine establishes 0 body_0 false rfl (by unfold BodyStaticAdmittedV2; decide)
    (fun _ => rfl) rfl ?_ ?_ ?_
  · unbounded_run
  · keyed_run
  · keyed_run

private theorem upper : Establishes program 1 body_1 (Spec.gap true) := by
  refine establishes 1 body_1 true rfl (by unfold BodyStaticAdmittedV2; decide)
    (fun _ => rfl) rfl ?_ ?_ ?_
  · unbounded_run
  · keyed_run
  · keyed_run

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact lower.safe
    | succ i =>
      cases i with
      | zero => injection h with he; subst he; exact upper.safe
      | succ _ => cases h
  · exact ⟨rfl, ⟨body_0, rfl, rfl, fun q hv => (lower.2.2 q hv).2⟩,
      ⟨body_1, rfl, rfl, fun q hv => (upper.2.2 q hv).2⟩⟩

end Proof

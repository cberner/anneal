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
import Anneal.VecOpsV2
import Anneal.MirWp.V2StepShield

/-!
Each function forwards its arguments to one `Vec` operation. Its proof steps
over the statements that prepare the arguments, applies the lemma of
`Anneal.VecOpsV2` for the operation, and checks the returned value.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.VecBufV2 Anneal.VecOpsV2 Anneal.VecFrameV2 Anneal.CallSummaryV2

/-! ## Returned values -/

/-- A new `Vec` can be written to the return place. -/
private theorem check_vec {m : MemoryState} {b : PtrVal} {cap len : UInt64}
    (h : IntBufV2 m true .i8 b cap len) :
    checkValV2 (.vec b cap len) (.vec (.int .i8 false)) = true :=
  checkValV2_vec_iff.mpr
    ⟨b, cap, len, rfl, h.width, Nat.le_of_ble_eq_true h.cap_lt⟩

/-- An `Option` of an integer refers to no memory. -/
private theorem return_option {m : MemoryState} {cm : CallerMemory} {v : Val}
    (h : checkValV2 v (.option (.int .i8 false)) = true) :
    refsStayInCallerMem cm (.option (.int .i8 false)) v = true ∧
      refsValidInMem m (.option (.int .i8 false)) v = true ∧
      spansPairwiseDisjoint
        (valueAccessSpans m (.option (.int .i8 false)) v) = true := by
  cases checkValV2_option_iff.mp h with
  | inl hN => subst hN; exact ⟨rfl, rfl, rfl⟩
  | inr hS =>
    let ⟨x, hX, hI⟩ := hS
    let ⟨_, hB, _⟩ := checkValV2_int_iff.mp hI
    subst hX
    subst hB
    exact ⟨rfl, rfl, rfl⟩

/-! ## Functions -/

/-- `vec![0; n]` -/
private theorem from_elem_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q := by
  have hInit := BodyCtx.initStateV2_ok_frameV2
    ⟨Captured.program, 0, Captured.body_0⟩ rfl
    (by unfold BodyStaticAdmittedV2; decide) hV
  let ⟨_, hChk, _⟩ := hV
  let ⟨v, hQ, hC⟩ := checkArgsMatchV2_singleton_inv hChk
  let ⟨i, hv, _⟩ := checkValV2_isize_inv hC
  subst hv
  rw [hQ] at hInit
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_coreCall (vecFromElem_int (freshV2_entry q.callerMem) rfl _)
    trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hNew
  let ⟨b, cap, len, hv, hB, _, _⟩ := hNew.shape
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok (check_vec hB) rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl (refsValid_vec false hB) (spans_vec _ _ _ _ _)) trivial

/-- `v.clone()` -/
private theorem clone_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 1) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_coreCall (.inr (vecClone_int hAt (freshV2_entry q.callerMem)))
    trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hNew
  let ⟨b, cap, len, hv, hB, _, _⟩ := hNew.shape
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok (check_vec hB) rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl (refsValid_vec false hB) (spans_vec _ _ _ _ _)) trivial

/-- `v.clear()` -/
private theorem clear_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 2) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v _ => v = .unit)
    (.inr (let ⟨m1, h, _⟩ := vecClear_int hAt; ⟨_, m1, h, rfl⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `v.truncate(n)` -/
private theorem truncate_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_3 q) :
    WellFormedV2 (entryProgForBody Captured.program 3) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 3) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  let ⟨x, hx, hCx⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hx
  let ⟨i, hx, _⟩ := checkValV2_isize_inv hCx
  subst hx
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCx rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v _ => v = .unit)
    (.inr (let ⟨m1, h, _⟩ := vecTruncate_int hAt _; ⟨_, m1, h, rfl⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `v.insert(i, 0)` -/
private theorem insert_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_4 q) :
    WellFormedV2 (entryProgForBody Captured.program 4) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 4) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  let ⟨x, hx, hCx⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hx
  let ⟨i, hx, _⟩ := checkValV2_isize_inv hCx
  subst hx
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCx rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v _ => v = .unit)
    ((vecInsert_int hAt (freshV2_entry q.callerMem) _ rfl).imp id
      (fun ⟨m1, h, _⟩ => ⟨_, m1, h, rfl⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `v.remove(i)` -/
private theorem remove_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_5 q) :
    WellFormedV2 (entryProgForBody Captured.program 5) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 5) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  let ⟨x, hx, hCx⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hx
  let ⟨i, hx, _⟩ := checkValV2_isize_inv hCx
  subst hx
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCx rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v _ => checkValV2 v (.int .i8 false) = true)
    ((vecRemove_int hAt _).imp id
      (fun ⟨x, m1, h, hx, _⟩ => ⟨x, m1, h, hx⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  let ⟨_, hB, _⟩ := checkValV2_int_iff.mp hv
  subst hB
  refine ⟨_, writePlaceV2_immediate_ok hv rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `v.pop()` -/
private theorem pop_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_6 q) :
    WellFormedV2 (entryProgForBody Captured.program 6) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 6) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_coreCall
    (Q := fun v _ => checkValV2 v (.option (.int .i8 false)) = true)
    (.inr (let ⟨x, m1, h, hx, _⟩ := vecPop_int hAt; ⟨x, m1, h, hx⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  let ⟨hS, hRV, hD⟩ := return_option (m := m2) (cm := q.callerMem) hv
  refine ⟨_, writePlaceV2_immediate_ok hv rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    hS hRV hD) trivial

/-- `v.is_empty()` -/
private theorem is_empty_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_7 q) :
    WellFormedV2 (entryProgForBody Captured.program 7) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 7) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v _ => v = .bool (Nat.beq vm.len.toNat 0))
    (.inr ⟨_, _, vecIsEmpty_int hAt, rfl⟩) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `s.to_vec()` -/
private theorem to_vec_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_8 q) :
    WellFormedV2 (entryProgForBody Captured.program 8) q := by
  have hInit := BodyCtx.initStateV2_ok_frameV2
    ⟨Captured.program, 8, Captured.body_8⟩ rfl
    (by unfold BodyStaticAdmittedV2; decide) hV
  let ⟨_, hChk, hRefs, _⟩ := hV
  let ⟨v, hQ, hC⟩ := checkArgsMatchV2_singleton_inv hChk
  rw [hQ] at hRefs hInit
  have hRV := Anneal.InitLemmas.bool_and_left hRefs
  have hR := refValid_of_refsValid hRV
  let ⟨p, n, hP, _⟩ := checkValV2_slicePtr_iff.mp hC
  subst hP
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_coreCall
    (.inr (vecFromSlice_int (freshV2_entry q.callerMem) hR)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hNew
  let ⟨b, cap, len, hv, hB, _, _⟩ := hNew.shape
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok (check_vec hB) rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl (refsValid_vec false hB) (spans_vec _ _ _ _ _)) trivial

/-- `Vec::from(s)` -/
private theorem from_slice_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_9 q) :
    WellFormedV2 (entryProgForBody Captured.program 9) q := by
  have hInit := BodyCtx.initStateV2_ok_frameV2
    ⟨Captured.program, 9, Captured.body_9⟩ rfl
    (by unfold BodyStaticAdmittedV2; decide) hV
  let ⟨_, hChk, hRefs, _⟩ := hV
  let ⟨v, hQ, hC⟩ := checkArgsMatchV2_singleton_inv hChk
  rw [hQ] at hRefs hInit
  have hRV := Anneal.InitLemmas.bool_and_left hRefs
  have hR := refValid_of_refsValid hRV
  let ⟨p, n, hP, _⟩ := checkValV2_slicePtr_iff.mp hC
  subst hP
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_useRetag_copy_ok rfl rfl rfl hRV)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_coreCall
    (.inr (vecFromSlice_int (freshV2_entry q.callerMem) hR)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hNew
  let ⟨b, cap, len, hv, hB, _, _⟩ := hNew.shape
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok (check_vec hB) rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl (refsValid_vec false hB) (spans_vec _ _ _ _ _)) trivial

/-- `&v[a..b]` -/
private theorem range_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_10 q) :
    WellFormedV2 (entryProgForBody Captured.program 10) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 10) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  let ⟨x, y, hxy, hCx, hCy⟩ := checkArgsMatchV2_pair_inv hRest
  subst hxy
  let ⟨i, hx, _⟩ := checkValV2_isize_inv hCx
  let ⟨j, hy, _⟩ := checkValV2_isize_inv hCy
  subst hx
  subst hy
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCx rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCy rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_coreCall
    (Q := fun v m => m = entryMemoryWithCaller q.callerMem ∧ ∃ b n,
      v = .slicePtr b n ∧ b.width = .isize ∧
      refValidInMem m .shared (.slice (.int .i8 false)) (.slicePtr b n) =
        .ok ())
    ((vecIndexRange_int hAt (bounds_range _ _ _)).imp id
      (fun ⟨b, n, h, hS, hW⟩ => ⟨_, _, h, rfl, b, n, rfl, hW, hS⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hQ
  let ⟨hm, b, n, hv, hW, hS⟩ := hQ
  subst hm
  subst hv
  have hCS := (checkValV2_slicePtr_iff (reqMut := .shared)
    (elem := .int .i8 false)).mpr ⟨b, n, rfl, hW⟩
  refine ⟨_, writePlaceV2_immediate_ok hCS rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hS)
    (writePlaceDestV2_immediate_ok hCS rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hS)
    (writePlaceDestV2_immediate_ok hCS rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (refsStayInCallerMem_of_refValid hS) (refsValidInMem_of_refValid hS)
      spansDisjoint_single) trivial

/-- `&mut v[a..b]` -/
private theorem range_mut_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_11 q) :
    WellFormedV2 (entryProgForBody Captured.program 11) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 11) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  let ⟨x, y, hxy, hCx, hCy⟩ := checkArgsMatchV2_pair_inv hRest
  subst hxy
  let ⟨i, hx, _⟩ := checkValV2_isize_inv hCx
  let ⟨j, hy, _⟩ := checkValV2_isize_inv hCy
  subst hx
  subst hy
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCx rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCy rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_coreCall
    (Q := fun v m => m = entryMemoryWithCaller q.callerMem ∧ ∃ b n,
      v = .slicePtr b n ∧ b.width = .isize ∧
      refValidInMem m .mut (.slice (.int .i8 false)) (.slicePtr b n) = .ok ())
    ((vecIndexRange_int hAt (bounds_range _ _ _)).imp id
      (fun ⟨b, n, h, hS, hW⟩ => ⟨_, _, h, rfl, b, n, rfl, hW, hS⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hQ
  let ⟨hm, b, n, hv, hW, hS⟩ := hQ
  subst hm
  subst hv
  have hCS := (checkValV2_slicePtr_iff (reqMut := .mut)
    (elem := .int .i8 false)).mpr ⟨b, n, rfl, hW⟩
  refine ⟨_, writePlaceV2_immediate_ok hCS rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hS)
    (writePlaceDestV2_immediate_ok hCS rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hS)
    (writePlaceDestV2_immediate_ok hCS rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hS)
    (writePlaceDestV2_immediate_ok hCS rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (refsStayInCallerMem_of_refValid hS) (refsValidInMem_of_refValid hS)
      spansDisjoint_single) trivial

/-- `v.extend(s)` -/
private theorem extend_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_12 q) :
    WellFormedV2 (entryProgForBody Captured.program 12) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, hRefs, hD, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 12) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  let ⟨x, hx, hCs⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hx
  let ⟨sp, sn, hx, hW⟩ := checkValV2_slicePtr_iff.mp hCs
  subst hx
  have hRV := Anneal.InitLemmas.bool_and_left hRefs
  have hS := refValid_of_refsValid hRV
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_useRetag_copy_ok rfl rfl rfl hRV)
    (writePlaceDestV2_immediate_ok hCs rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v _ => v = .unit)
    ((vecExtend_int hAt (freshV2_entry q.callerMem) hW hS
      (extend_disjoint hAt hS hD)).imp id
      (fun ⟨m1, h, _⟩ => ⟨_, m1, h, rfl⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `core::mem::take(v)` -/
private theorem take_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_13 q) :
    WellFormedV2 (entryProgForBody Captured.program 13) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 13) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_coreCall
    (Q := fun v m => ∃ b cap len, v = .vec b cap len ∧
      IntBufV2 m true .i8 b cap len)
    (.inr (let ⟨m1, h, hB, _⟩ := vecTake_int hAt; ⟨_, m1, h, _, _, _, rfl, hB⟩))
      trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  let ⟨b, cap, len, hv, hB⟩ := hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok (check_vec hB) rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl (refsValid_vec false hB) (spans_vec _ _ _ _ _)) trivial

/-- `b.clone()` for a `Box<Vec<usize>>` -/
private theorem clone_boxed_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_14 q) :
    WellFormedV2 (entryProgForBody Captured.program 14) q := by
  let ⟨p, rest, _, hC, hR, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 14) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_coreCall
    (Q := fun v m => ∃ b vm bid ba, v = .boxPtr b none ∧
      BoxVecV2 m true .isize false b vm bid ba)
    (.inr (let ⟨b, vm, bid, ba, m1, h, hB, _⟩ :=
        boxVecClone_int (freshV2_entry q.callerMem) hR
      ⟨_, m1, h, b, vm, bid, ba, rfl, hB⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  let ⟨b, vm, bid, ba, hv, hB⟩ := hv
  subst hv
  let ⟨hCk, hRV, hD⟩ := return_boxVec hB
  refine ⟨_, writePlaceV2_immediate_ok hCk rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl hRV hD) trivial

/-- `v.swap_remove(i)` -/
private theorem swap_remove_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_15 q) :
    WellFormedV2 (entryProgForBody Captured.program 15) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, _, _, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 15) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  let ⟨x, hx, hCx⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hx
  let ⟨i, hx, _⟩ := checkValV2_isize_inv hCx
  subst hx
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCx rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v _ => checkValV2 v (.int .i8 false) = true)
    ((vecSwapRemove_int hAt _).imp id
      (fun ⟨x, m1, h, hx, _⟩ => ⟨x, m1, h, hx⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  let ⟨_, hB, _⟩ := checkValV2_int_iff.mp hv
  subst hB
  refine ⟨_, writePlaceV2_immediate_ok hv rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `v.extend(w)` -/
private theorem extend_vec_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_16 q) :
    WellFormedV2 (entryProgForBody Captured.program 16) q := by
  let ⟨p, rest, vm, aid, a, _, hC, hR, hAt, hRest, hRefs, hD, hInit⟩ :=
    entry_vec (prog := Captured.program) (id := 16) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  let ⟨x, hx, hCs⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hx
  let ⟨w, hx, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hCs
  subst hx
  have hRV := Anneal.InitLemmas.bool_and_left hRefs
  let ⟨vn, bid, b, hN⟩ := vecAt_of_refValid (refValid_of_refsValid hRV)
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_useRetag_copy_ok rfl rfl rfl hRV)
    (writePlaceDestV2_immediate_ok hCs rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v _ => v = .unit)
    ((vecExtendVec_int hAt (freshV2_entry q.callerMem) hN hD).imp id
      (fun ⟨m1, h, _⟩ => ⟨_, m1, h, rfl⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-! ## The claim -/

/-- The claim about one function, from its proof above. -/
private theorem verified {id : DefId} {b body : Body}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies id =
      some body)
    (hB : Trusted.MirSemantics.getElem? Captured.program.bodies id = some b)
    (hAdm : BodyStaticAdmittedV2 Captured.program b = true)
    (h : ∀ q, ValidEntryArgsV2 b q →
      WellFormedV2 (entryProgForBody Captured.program id) q) :
    BodyVerifiedWithCallSafetyV2 Captured.program id body Spec.specs := by
  cases hBody.symm.trans hB
  exact ⟨hB, hAdm, fun q hV _ => h q hV⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro id body hBody
  match id, hBody with
  | 0, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) from_elem_ok
  | 1, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) clone_ok
  | 2, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) clear_ok
  | 3, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) truncate_ok
  | 4, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) insert_ok
  | 5, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) remove_ok
  | 6, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) pop_ok
  | 7, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) is_empty_ok
  | 8, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) to_vec_ok
  | 9, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) from_slice_ok
  | 10, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) range_ok
  | 11, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) range_mut_ok
  | 12, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) extend_ok
  | 13, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) take_ok
  | 14, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) clone_boxed_ok
  | 15, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) swap_remove_ok
  | 16, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) extend_vec_ok
  | _ + 17, h => cases h

end Proof

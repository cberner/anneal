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
import Anneal.SetOpsV2
import Anneal.MirWp.V2StepShield

/-!
The model represents a `BTreeSet<u32>` by the `Vec` of its elements in order.
`setAt_of_refValid` turns a valid reference to a set into one to that `Vec`,
which is what the lemmas of `Anneal.SetOpsV2` for the operations need.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.VecBufV2 Anneal.VecOpsV2 Anneal.SetOpsV2 Anneal.VecFrameV2
open Anneal.CallSummaryV2

/-- The layout of `BTreeSet<u32>` in this capture. -/
private noncomputable abbrev setLayout : StructLayout :=
  match Trusted.MirSemantics.getElem? Captured.body_0.locals 0 with
  | some (.struct_ l _) => l
  | _ => ⟨0, 0, 0, []⟩

private theorem isSet : IsSetV2 .i32 false setLayout := ⟨rfl, rfl, rfl, rfl⟩

/-- `BTreeSet::new()` -/
private theorem new_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q := by
  have hInit := BodyCtx.initStateV2_ok_frameV2
    ⟨Captured.program, 0, Captured.body_0⟩ rfl
    (by unfold BodyStaticAdmittedV2; decide) hV
  let ⟨_, hChk, _⟩ := hV
  have hQ := checkArgsMatchV2_nil_iff.mp hChk
  rw [hQ] at hInit
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  let ⟨b, hE, hB⟩ :=
    setNew_int (entryMemoryWithCaller q.callerMem) isSet
  let ⟨hCk, hRV, hD⟩ := setVal_ok (s := false) (l := setLayout) hB
  refine runsV2_coreCall (Q := fun v m => v = .tuple [.vec b 0 0] ∧
      m = entryMemoryWithCaller q.callerMem)
    (.inr ⟨_, _, hE, rfl, rfl⟩) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  let ⟨hv, hm⟩ := hv
  subst hv
  subst hm
  refine ⟨_, writePlaceV2_immediate_ok hCk rfl rfl, ?_⟩
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl hRV hD) trivial

/-- `s.insert(k)` -/
private theorem insert_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q := by
  let ⟨p, rest, _, hC, hR, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 1) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  let ⟨vm, aid, a, hAt⟩ := setAt_of_refValid isSet hR
  let ⟨x, hx, hCx⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hx
  let ⟨k, hx, _⟩ := checkValV2_int_iff.mp hCx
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
  refine runsV2_coreCall (Q := fun v _ => ∃ b, v = .bool b)
    ((setInsert_int isSet hAt (freshV2_entry q.callerMem) hCx).imp id
      (fun ⟨b, m1, h, _⟩ => ⟨_, m1, h, b, rfl⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  let ⟨b, hv⟩ := hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `s.contains(&k)` -/
private theorem contains_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q := by
  let ⟨p, rest, _, hC, hR, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 2) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  let ⟨vm, aid, a, hAt⟩ := setAt_of_refValid isSet hR
  let ⟨x, hx, hCx⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hx
  let ⟨k, hx, _⟩ := checkValV2_int_iff.mp hCx
  subst hx
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  let ⟨E, hE, hLen, hI⟩ := encode_int hCx
  let ⟨m1, a1, hL, hBorrow⟩ := borrow_local (r := .shared)
    (freshV2_entry q.callerMem) rfl hE hLen (by decide)
  have hK := hL.refValid_int (s := false) .shared hLen hI
  have hPtr := (checkValV2_ref_sized_iff (reqMut := .shared)
    (pt := .int .i32 false) rfl rfl).mpr
    ⟨⟨some (entryMemoryWithCaller q.callerMem).nextAllocId, 0, .isize⟩, rfl,
      rfl⟩
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (hBorrow hK rfl rfl rfl) (writePlaceDestV2_immediate_ok hPtr rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hK)
    (writePlaceDestV2_immediate_ok hPtr rfl rfl)) ?_
  let ⟨b, hCall⟩ := setContains_int isSet (hAt.framed hL.framed
    (fun h => h) (fun _ _ h => h)) hK
  refine runsV2_coreCall (Q := fun v _ => ∃ b, v = .bool b)
    (.inr ⟨_, _, hCall, b, rfl⟩) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  let ⟨b, hv⟩ := hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `s.len()` -/
private theorem len_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_3 q) :
    WellFormedV2 (entryProgForBody Captured.program 3) q := by
  let ⟨p, rest, _, hC, hR, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 3) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  let ⟨vm, aid, a, hAt⟩ := setAt_of_refValid isSet hR
  cases checkArgsMatchV2_nil_iff.mp hRest
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v _ => v = usizeScalarVal vm.len.toNat)
    (.inr ⟨_, _, setLen_int isSet hAt, rfl⟩) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok (check_usize _) rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `s.insert(a); s.insert(b)` -/
private theorem insert_two_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_4 q) :
    WellFormedV2 (entryProgForBody Captured.program 4) q := by
  let ⟨p, rest, _, hC, hR, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 4) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  let ⟨vm, aid, a, hAt⟩ := setAt_of_refValid isSet hR
  let ⟨x, y, hxy, hCx, hCy⟩ := checkArgsMatchV2_pair_inv hRest
  subst hxy
  let ⟨i, hx, _⟩ := checkValV2_int_iff.mp hCx
  let ⟨j, hy, _⟩ := checkValV2_int_iff.mp hCy
  subst hx
  subst hy
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCx rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v m => (∃ b, v = .bool b) ∧ FreshV2 m ∧
      ∃ vm' a', VecAtV2 m true .i32 false p vm' aid a')
    ((setInsert_int isSet hAt (freshV2_entry q.callerMem) hCx).imp id
      (fun ⟨b, m1, h, hS⟩ => ⟨_, m1, h, ⟨b, rfl⟩,
        hS.fresh (freshV2_entry q.callerMem),
        let ⟨vm', a', hA, _⟩ := hS.after
        ⟨vm', a', hA⟩⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m1 hv
  let ⟨⟨b, hv⟩, hF1, vm1, a1, hAt1⟩ := hv
  subst hv
  refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
  have hR1 := setRef_valid (r := .mut) isSet hAt1
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR1)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_use_copy_ok rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCy rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v _ => ∃ b, v = .bool b)
    ((setInsert_int isSet hAt1 hF1 hCy).imp id
      (fun ⟨b, m1, h, _⟩ => ⟨_, m1, h, b, rfl⟩)) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  let ⟨b, hv⟩ := hv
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
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) new_ok
  | 1, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) insert_ok
  | 2, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) contains_ok
  | 3, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) len_ok
  | 4, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide) insert_two_ok
  | _ + 5, h => cases h

end Proof

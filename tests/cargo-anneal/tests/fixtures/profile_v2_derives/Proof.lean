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
import Anneal.StructOpsV2
import Anneal.MirWp.V2StepShield

/-!
Each derived impl uses its struct one field at a time. Its proof takes the
facts about both fields from the reference to the struct (`entry_twoFields`,
or `entry_oneInt` for `DScalar`), steps over the statements that borrow or copy
a field, and applies the lemma of `Anneal.StructOpsV2` for each operation.

A derived `partial_cmp` calls the derived `cmp`, so `cmp` is proved above any
callers (`vec_cmp_runs`, `opt_cmp_runs`, `scalar_cmp_runs`), once for both.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.VecBufV2 Anneal.VecOpsV2 Anneal.StructOpsV2 Anneal.VecFrameV2
open Anneal.CallSummaryV2

/-- The layout of the struct that the first argument of `b` refers to. -/
private noncomputable def argLayout (b : Body) : StructLayout :=
  match Trusted.MirSemantics.getElem? b.locals 1 with
  | some (.ref _ (.struct_ l _)) => l
  | _ => ⟨0, 0, 0, []⟩

/-- `DVec::clone` -/
private theorem vec_clone_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q := by
  let ⟨p, rest, _, hC, hR, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 0) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  have hW := width_of_check rfl rfl hC
  let ⟨aid, a, v, x, ids, h⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_0) hV .vec .usize rfl rfl hR
  let ⟨hR1, hRd1⟩ := h.first_ok
  let ⟨v', m1, hE1, ⟨ids', hV'⟩, hFr, _⟩ :=
    clone_vecLike (copies := true) (freshV2_entry q.callerMem) h.value hRd1
  have h' := h.framed hFr
  let ⟨hR2, _, _, hX⟩ := h'.second_ok
  let ⟨hCk, hS, hRV, hD⟩ := return_twoFields
    (l := argLayout Captured.body_0) q.callerMem h.plainTy hV' hX
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (borrow_field h.whole hR1 hW rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW rfl rfl) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR1)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW rfl rfl) rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v m => v = v' ∧ m = m1)
    (.inr ⟨_, _, hE1, rfl, rfl⟩) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v2 m2 hv
  let ⟨hv, hm⟩ := hv
  subst hv
  subst hm
  refine ⟨_, writePlaceV2_immediate_ok (check_vecLike hV') rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (borrow_field h'.whole hR2 hW rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW rfl rfl) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR2)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW rfl rfl) rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v m => v = x ∧ m = m2)
    (.inr ⟨_, _, h'.clone_second, rfl, rfl⟩) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v3 m3 hv
  let ⟨hv, hm⟩ := hv
  subst hv
  subst hm
  refine ⟨_, writePlaceV2_immediate_ok hX rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (aggregate_ok hCk rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCk rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    hS hRV hD) trivial

/-- `DOpt::clone` -/
private theorem opt_clone_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_5 q) :
    WellFormedV2 (entryProgForBody Captured.program 5) q := by
  let ⟨p, rest, _, hC, hR, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 5) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  have hW := width_of_check rfl rfl hC
  let ⟨aid, a, v, x, ids, h⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_5) hV .option .bool rfl rfl hR
  let ⟨hR1, hRd1⟩ := h.first_ok
  let ⟨v', m1, hE1, ⟨ids', hV'⟩, hFr, _⟩ :=
    clone_vecLike (copies := true) (freshV2_entry q.callerMem) h.value hRd1
  have h' := h.framed hFr
  let ⟨hR2, _, _, hX⟩ := h'.second_ok
  let ⟨hCk, hS, hRV, hD⟩ := return_twoFields
    (l := argLayout Captured.body_5) q.callerMem h.plainTy hV' hX
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (borrow_field h.whole hR1 hW rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW rfl rfl) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR1)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW rfl rfl) rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v m => v = v' ∧ m = m1)
    (.inr ⟨_, _, hE1, rfl, rfl⟩) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v2 m2 hv
  let ⟨hv, hm⟩ := hv
  subst hv
  subst hm
  refine ⟨_, writePlaceV2_immediate_ok (check_vecLike hV') rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (borrow_field h'.whole hR2 hW rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW rfl rfl) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR2)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW rfl rfl) rfl rfl)) ?_
  refine runsV2_coreCall (Q := fun v m => v = x ∧ m = m2)
    (.inr ⟨_, _, h'.clone_second, rfl, rfl⟩) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v3 m3 hv
  let ⟨hv, hm⟩ := hv
  subst hv
  subst hm
  refine ⟨_, writePlaceV2_immediate_ok hX rfl rfl, ?_⟩
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (aggregate_ok hCk rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCk rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    hS hRV hD) trivial

/-- `DVec::eq` compares the `Vec`s first. -/
private theorem vec_eq_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q := by
  let ⟨p1, p2, hC1, hC2, hR1, hR2, _, hInit⟩ :=
    entry_refs (prog := Captured.program) (id := 1) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  have hW1 := width_of_check rfl rfl hC1
  have hW2 := width_of_check rfl rfl hC2
  let ⟨aid1, a1, v1, x1, ids1, h1⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_1) hV .vec .usize rfl rfl hR1
  let ⟨aid2, a2, v2, x2, ids2, h2⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_1) hV .vec .usize rfl rfl hR2
  let ⟨n1, hx1, _⟩ := checkValV2_isize_inv h1.second_ok.2.2.2
  let ⟨n2, hx2, _⟩ := checkValV2_isize_inv h2.second_ok.2.2.2
  subst hx1
  subst hx2
  let ⟨b, hE⟩ := (h1.compare_first h2).2
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (borrow_field h1.whole h1.first_ok.1 hW1 rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW1 rfl rfl) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (borrow_field h2.whole h2.first_ok.1 hW2 rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW2 rfl rfl) rfl rfl)) ?_
  refine runsV2_coreCall
    (Q := fun v m => v = .bool b ∧ m = entryMemoryWithCaller q.callerMem)
    (.inr ⟨_, _, hE, rfl, rfl⟩) trivial ?_
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  intro v m2 hv
  let ⟨hv, hm⟩ := hv
  subst hv
  subst hm
  refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
  cases b with
  | false =>
    refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
      ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.bool false, _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl) trivial
  | true =>
    refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
      ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (read_field h1.whole h1.second_ok.2.1 rfl
        (Nat.le_of_ble_eq_true rfl) h1.len rfl rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok h1.second_ok.2.2.2 rfl rfl)) ?_
    refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (read_field h2.whole h2.second_ok.2.1 rfl
        (Nat.le_of_ble_eq_true rfl) h2.len rfl rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok h2.second_ok.2.2.2 rfl rfl)) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.bool (decodeScalar ⟨.isize, false, n1⟩ ==
        decodeScalar ⟨.isize, false, n2⟩), _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl) trivial

/-- `DOpt::eq` compares the `bool`s first. -/
private theorem opt_eq_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_6 q) :
    WellFormedV2 (entryProgForBody Captured.program 6) q := by
  let ⟨p1, p2, hC1, hC2, hR1, hR2, _, hInit⟩ :=
    entry_refs (prog := Captured.program) (id := 6) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  have hW1 := width_of_check rfl rfl hC1
  have hW2 := width_of_check rfl rfl hC2
  let ⟨aid1, a1, v1, x1, ids1, h1⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_6) hV .option .bool rfl rfl hR1
  let ⟨aid2, a2, v2, x2, ids2, h2⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_6) hV .option .bool rfl rfl hR2
  let ⟨n1, hx1⟩ := checkValV2_bool_iff.mp h1.second_ok.2.2.2
  let ⟨n2, hx2⟩ := checkValV2_bool_iff.mp h2.second_ok.2.2.2
  subst hx1
  subst hx2
  let ⟨b, hE⟩ := (h1.compare_first h2).2
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (read_field h1.whole h1.second_ok.2.1 rfl
      (Nat.le_of_ble_eq_true rfl) h1.len rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok h1.second_ok.2.2.2 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (read_field h2.whole h2.second_ok.2.1 rfl
      (Nat.le_of_ble_eq_true rfl) h2.len rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok h2.second_ok.2.2.2 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (show _ = Except.ok (Val.bool (n1 == n2), _, _) from rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  cases n1 == n2 with
  | false =>
    refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
      ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.bool false, _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl) trivial
  | true =>
    refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
      ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (borrow_field h1.whole h1.first_ok.1 hW1 rfl rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW1 rfl rfl) rfl rfl)) ?_
    refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (borrow_field h2.whole h2.first_ok.1 hW2 rfl rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW2 rfl rfl) rfl rfl)) ?_
    refine runsV2_coreCall (Q := fun v _ => v = .bool b)
      (.inr ⟨_, _, hE, rfl⟩) trivial ?_
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    intro v m2 hv
    subst hv
    refine ⟨_, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl) trivial

/-- The frame of a call of function `id`, at statement `i` of block `b`. -/
private def frameAt (id : DefId) (b i : Nat) (l : List LocalSlot)
    (dst : Option Place) (target : Option BasicBlockId) : FrameState :=
  { defId := id, blockIdx := b, stmtIdx := i, locals := l, retDst? := dst,
    retTarget? := target }

/-- The locals of a derived `cmp` of two fields when it returns `o`. -/
private def cmpLocals (p1 p2 : PtrVal) (o : OrderingVal) : List LocalSlot :=
  [.immediate (some (.ordering o)), .immediate (some (.ptr p1)),
    .immediate (some (.ptr p2)), .dead, .dead, .dead, .dead, .dead,
    .immediate none, .dead, .dead, .dead, .dead, .dead]

/-- `DVec::cmp` compares the `Vec`s first. This holds above any callers. -/
private theorem vec_cmp_runs (e : DefId) (callers : List FrameState)
    (cm : CallerMemory) (dst : Option Place) (target : Option BasicBlockId)
    {m : MemoryState} {p1 p2 : PtrVal} {aid1 aid2 : AllocId}
    {a1 a2 : Allocation} {v1 v2 x1 x2 : Val} {ids1 ids2 : List AllocId}
    (h1 : TwoFieldsV2 m .i8 false (argLayout Captured.body_4)
      (.vec (.int .i8 false)) (.int .isize false) ⟨8, 3⟩ p1 aid1 a1 v1 x1 ids1)
    (h2 : TwoFieldsV2 m .i8 false (argLayout Captured.body_4)
      (.vec (.int .i8 false)) (.int .isize false) ⟨8, 3⟩ p2 aid2 a2 v2 x2 ids2)
    (hW1 : p1.width = .isize) (hW2 : p2.width = .isize) :
    ∃ o, RunsToV2 (entryProgForBody Captured.program e)
      (stackStateV2 (frameAt 4 0 0 (initLocalsLoop Captured.body_4
        [.ptr p1, .ptr p2] 0 Captured.body_4.locals) dst target ::
          callers) cm m)
      (stackStateV2 (frameAt 4 5 3 (cmpLocals p1 p2 o) dst target ::
        callers) cm m) := by
  let ⟨o, hO⟩ := (h1.compare_first h2).1
  let ⟨o', hO'⟩ := h1.compare_usize h2
  refine ⟨match o with | .equal => o' | .less => .less | .greater => .greater,
    ?_⟩
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (borrow_field h1.whole h1.first_ok.1 hW1 rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW1 rfl rfl) rfl rfl)) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl h1.first_ok.1)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW1 rfl rfl) rfl rfl)) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (borrow_field h2.whole h2.first_ok.1 hW2 rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW2 rfl rfl) rfl rfl)) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl h2.first_ok.1)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW2 rfl rfl) rfl rfl)) ?_
  refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl hO
    (writePlaceV2_immediate_ok rfl rfl rfl)) ?_
  refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_stmt_callers rfl rfl rfl rfl) ?_
  cases o with
  | equal =>
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (show _ = Except.ok (Val.scalar ⟨.i8, true, BitVec.ofNat 128 0⟩, _,
        _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step
      (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (borrow_field h1.whole h1.second_ok.1 hW1 rfl rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW1 rfl rfl) rfl rfl))
        ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl h1.second_ok.1)
      (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW1 rfl rfl) rfl rfl))
        ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (borrow_field h2.whole h2.second_ok.1 hW2 rfl rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW2 rfl rfl) rfl rfl))
        ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl h2.second_ok.1)
      (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW2 rfl rfl) rfl rfl))
        ?_
    refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl hO'
      (writePlaceV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_goto_callers rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    exact .refl _
  | less =>
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (show _ = Except.ok (Val.scalar ⟨.i8, true, BitVec.ofNat 128 255⟩, _,
        _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step
      (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_goto_callers rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    exact .refl _
  | greater =>
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (show _ = Except.ok (Val.scalar ⟨.i8, true, BitVec.ofNat 128 1⟩, _,
        _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step
      (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_goto_callers rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    exact .refl _

/-- `DOpt::cmp` compares the `Option`s first. This holds above any callers. -/
private theorem opt_cmp_runs (e : DefId) (callers : List FrameState)
    (cm : CallerMemory) (dst : Option Place) (target : Option BasicBlockId)
    {m : MemoryState} {p1 p2 : PtrVal} {aid1 aid2 : AllocId}
    {a1 a2 : Allocation} {v1 v2 x1 x2 : Val} {ids1 ids2 : List AllocId}
    (h1 : TwoFieldsV2 m .i8 false (argLayout Captured.body_9)
      (.option (.vec (.int .i8 false))) (.bool) ⟨1, 0⟩ p1 aid1 a1 v1 x1 ids1)
    (h2 : TwoFieldsV2 m .i8 false (argLayout Captured.body_9)
      (.option (.vec (.int .i8 false))) (.bool) ⟨1, 0⟩ p2 aid2 a2 v2 x2 ids2)
    (hW1 : p1.width = .isize) (hW2 : p2.width = .isize) :
    ∃ o, RunsToV2 (entryProgForBody Captured.program e)
      (stackStateV2 (frameAt 9 0 0 (initLocalsLoop Captured.body_9
        [.ptr p1, .ptr p2] 0 Captured.body_9.locals) dst target ::
          callers) cm m)
      (stackStateV2 (frameAt 9 5 3 (cmpLocals p1 p2 o) dst target ::
        callers) cm m) := by
  let ⟨o, hO⟩ := (h1.compare_first h2).1
  let ⟨o', hO'⟩ := h1.compare_bool h2
  refine ⟨match o with | .equal => o' | .less => .less | .greater => .greater,
    ?_⟩
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (borrow_field h1.whole h1.first_ok.1 hW1 rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW1 rfl rfl) rfl rfl)) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl h1.first_ok.1)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW1 rfl rfl) rfl rfl)) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (borrow_field h2.whole h2.first_ok.1 hW2 rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW2 rfl rfl) rfl rfl)) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl h2.first_ok.1)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW2 rfl rfl) rfl rfl)) ?_
  refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl hO
    (writePlaceV2_immediate_ok rfl rfl rfl)) ?_
  refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_stmt_callers rfl rfl rfl rfl) ?_
  cases o with
  | equal =>
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (show _ = Except.ok (Val.scalar ⟨.i8, true, BitVec.ofNat 128 0⟩, _,
        _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step
      (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (borrow_field h1.whole h1.second_ok.1 hW1 rfl rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW1 rfl rfl) rfl rfl))
        ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl h1.second_ok.1)
      (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW1 rfl rfl) rfl rfl))
        ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (borrow_field h2.whole h2.second_ok.1 hW2 rfl rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW2 rfl rfl) rfl rfl))
        ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl h2.second_ok.1)
      (writePlaceDestV2_immediate_ok (check_fieldPtr 24 hW2 rfl rfl) rfl rfl))
        ?_
    refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl hO'
      (writePlaceV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_goto_callers rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    exact .refl _
  | less =>
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (show _ = Except.ok (Val.scalar ⟨.i8, true, BitVec.ofNat 128 255⟩, _,
        _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step
      (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_goto_callers rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    exact .refl _
  | greater =>
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (show _ = Except.ok (Val.scalar ⟨.i8, true, BitVec.ofNat 128 1⟩, _,
        _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step
      (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step
      (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_goto_callers rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    exact .refl _

/-- `DVec::cmp` -/
private theorem vec_cmp_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_4 q) :
    WellFormedV2 (entryProgForBody Captured.program 4) q := by
  let ⟨p1, p2, hC1, hC2, hR1, hR2, _, hInit⟩ :=
    entry_refs (prog := Captured.program) (id := 4) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  have hW1 := width_of_check rfl rfl hC1
  have hW2 := width_of_check rfl rfl hC2
  let ⟨aid1, a1, v1, x1, ids1, h1⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_4) hV .vec .usize rfl rfl hR1
  let ⟨aid2, a2, v2, x2, ids2, h2⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_4) hV .vec .usize rfl rfl hR2
  let ⟨o, hO⟩ := vec_cmp_runs 4 [] q.callerMem none none h1 h2 hW1 hW2
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsToV2_runsV2 hO ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `DOpt::cmp` -/
private theorem opt_cmp_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_9 q) :
    WellFormedV2 (entryProgForBody Captured.program 9) q := by
  let ⟨p1, p2, hC1, hC2, hR1, hR2, _, hInit⟩ :=
    entry_refs (prog := Captured.program) (id := 9) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  have hW1 := width_of_check rfl rfl hC1
  have hW2 := width_of_check rfl rfl hC2
  let ⟨aid1, a1, v1, x1, ids1, h1⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_9) hV .option .bool rfl rfl hR1
  let ⟨aid2, a2, v2, x2, ids2, h2⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_9) hV .option .bool rfl rfl hR2
  let ⟨o, hO⟩ := opt_cmp_runs 9 [] q.callerMem none none h1 h2 hW1 hW2
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsToV2_runsV2 hO ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `DVec::partial_cmp` calls `DVec::cmp`. -/
private theorem vec_partial_cmp_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_3 q) :
    WellFormedV2 (entryProgForBody Captured.program 3) q := by
  let ⟨p1, p2, hC1, hC2, hR1, hR2, hArgs, hInit⟩ :=
    entry_refs (prog := Captured.program) (id := 3) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  have hW1 := width_of_check rfl rfl hC1
  have hW2 := width_of_check rfl rfl hC2
  let ⟨aid1, a1, v1, x1, ids1, h1⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_3) hV .vec .usize rfl rfl hR1
  let ⟨aid2, a2, v2, x2, ids2, h2⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_3) hV .vec .usize rfl rfl hR2
  let ⟨o, hO⟩ := vec_cmp_runs 3 [frameV2 3 0 5
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr
        p2)),
        .immediate none, .immediate none, .immediate none]]
    q.callerMem (some ⟨3, []⟩) (some 1) h1 h2 hW1 hW2
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR1)
    (writePlaceDestV2_immediate_ok hC1 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR2)
    (writePlaceDestV2_immediate_ok hC2 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl hArgs.check hArgs.refs hArgs.spans rfl rfl
    rfl rfl) ?_
  refine runsToV2_runsV2 hO ?_
  refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (writePlaceV2_immediate_ok rfl rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (show _ = Except.ok (Val.adtVal 1 (.tuple [.ordering o]), _, _) from
      rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `DOpt::partial_cmp` calls `DOpt::cmp`. -/
private theorem opt_partial_cmp_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_8 q) :
    WellFormedV2 (entryProgForBody Captured.program 8) q := by
  let ⟨p1, p2, hC1, hC2, hR1, hR2, hArgs, hInit⟩ :=
    entry_refs (prog := Captured.program) (id := 8) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  have hW1 := width_of_check rfl rfl hC1
  have hW2 := width_of_check rfl rfl hC2
  let ⟨aid1, a1, v1, x1, ids1, h1⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_8) hV .option .bool rfl rfl hR1
  let ⟨aid2, a2, v2, x2, ids2, h2⟩ := entry_twoFields (w := .i8) (s := false)
    (l := argLayout Captured.body_8) hV .option .bool rfl rfl hR2
  let ⟨o, hO⟩ := opt_cmp_runs 8 [frameV2 8 0 5
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr
        p2)),
        .immediate none, .immediate none, .immediate none]]
    q.callerMem (some ⟨3, []⟩) (some 1) h1 h2 hW1 hW2
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR1)
    (writePlaceDestV2_immediate_ok hC1 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR2)
    (writePlaceDestV2_immediate_ok hC2 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl hArgs.check hArgs.refs hArgs.spans rfl rfl
    rfl rfl) ?_
  refine runsToV2_runsV2 hO ?_
  refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (writePlaceV2_immediate_ok rfl rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (show _ = Except.ok (Val.adtVal 1 (.tuple [.ordering o]), _, _) from
      rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `DScalar::clone` copies the struct. -/
private theorem scalar_clone_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_10 q) :
    WellFormedV2 (entryProgForBody Captured.program 10) q := by
  let ⟨p, rest, _, hC, hR, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 10) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  have hW := width_of_check rfl rfl hC
  let ⟨aid, a, x, h⟩ := entry_oneInt (w := .i8) (s := false)
    (l := argLayout Captured.body_10) hV rfl rfl hR
  have hX := h.field_ok.2.2.2
  have hCk : checkValV2 (.tuple [x])
      (.struct_ (argLayout Captured.body_10) [.int .i8 false]) = true := by
    change (checkValV2 x (.int .i8 false) && true) = true
    rw [hX]
    rfl
  let ⟨n, hx, _⟩ := checkValV2_int_iff.mp hX
  subst hx
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (h.copy rfl rfl rfl)
    (writePlaceDestV2_immediate_ok hCk rfl rfl)
    (h.copy_separate rfl rfl rfl rfl)) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `DScalar::eq` -/
private theorem scalar_eq_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_11 q) :
    WellFormedV2 (entryProgForBody Captured.program 11) q := by
  let ⟨p1, p2, hC1, hC2, hR1, hR2, _, hInit⟩ :=
    entry_refs (prog := Captured.program) (id := 11) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  have hW1 := width_of_check rfl rfl hC1
  have hW2 := width_of_check rfl rfl hC2
  let ⟨aid1, a1, x1, h1⟩ := entry_oneInt (w := .i8) (s := false)
    (l := argLayout Captured.body_11) hV rfl rfl hR1
  let ⟨aid2, a2, x2, h2⟩ := entry_oneInt (w := .i8) (s := false)
    (l := argLayout Captured.body_11) hV rfl rfl hR2
  let ⟨n1, hx1, _⟩ := checkValV2_int_iff.mp h1.field_ok.2.2.2
  subst hx1
  let ⟨n2, hx2, _⟩ := checkValV2_int_iff.mp h2.field_ok.2.2.2
  subst hx2
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (read_field h1.whole h1.field_ok.2.1 rfl
      (Nat.le_of_ble_eq_true rfl) h1.len rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok h1.field_ok.2.2.2 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (read_field h2.whole h2.field_ok.2.1 rfl
      (Nat.le_of_ble_eq_true rfl) h2.len rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok h2.field_ok.2.2.2 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (show _ = Except.ok (Val.bool (decodeScalar ⟨.i8, false, n1⟩ ==
        decodeScalar ⟨.i8, false, n2⟩), _, _) from rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `DScalar::cmp`. This holds above any callers. -/
private theorem scalar_cmp_runs (e : DefId) (callers : List FrameState)
    (cm : CallerMemory) (dst : Option Place) (target : Option BasicBlockId)
    {m : MemoryState} {p1 p2 : PtrVal} {aid1 aid2 : AllocId}
    {a1 a2 : Allocation} {x1 x2 : Val}
    (h1 : OneIntV2 m false .i8 false (argLayout Captured.body_14) p1 aid1 a1 x1)
    (h2 : OneIntV2 m false .i8 false (argLayout Captured.body_14) p2 aid2 a2 x2)
    (hW1 : p1.width = .isize) (hW2 : p2.width = .isize) :
    ∃ o, RunsToV2 (entryProgForBody Captured.program e)
      (stackStateV2 (frameAt 14 0 0 (initLocalsLoop Captured.body_14
        [.ptr p1, .ptr p2] 0 Captured.body_14.locals) dst target ::
          callers) cm m)
      (stackStateV2 (frameAt 14 1 4
        [.immediate (some (.ordering o)), .immediate (some (.ptr p1)),
          .immediate (some (.ptr p2)), .dead, .dead, .dead, .dead] dst target ::
            callers) cm m) := by
  let ⟨o, hO⟩ := h1.compare h2
  refine ⟨o, ?_⟩
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (borrow_field h1.whole h1.field_ok.1 hW1 rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW1 rfl rfl) rfl rfl)) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl h1.field_ok.1)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW1 rfl rfl) rfl rfl)) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step
    (evalStepV2_storageLive_callers_uninit rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (borrow_field h2.whole h2.field_ok.1 hW2 rfl rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW2 rfl rfl) rfl rfl)) ?_
  refine .step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl h2.field_ok.1)
    (writePlaceDestV2_immediate_ok (check_fieldPtr 0 hW2 rfl rfl) rfl rfl)) ?_
  refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl hO
    (writePlaceV2_immediate_ok rfl rfl rfl)) ?_
  refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
  refine .step (evalStepV2_storageDead_callers rfl rfl rfl rfl rfl rfl rfl) ?_
  exact .refl _

/-- `DScalar::cmp` -/
private theorem scalar_cmp_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_14 q) :
    WellFormedV2 (entryProgForBody Captured.program 14) q := by
  let ⟨p1, p2, hC1, hC2, hR1, hR2, _, hInit⟩ :=
    entry_refs (prog := Captured.program) (id := 14) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  have hW1 := width_of_check rfl rfl hC1
  have hW2 := width_of_check rfl rfl hC2
  let ⟨aid1, a1, x1, h1⟩ := entry_oneInt (w := .i8) (s := false)
    (l := argLayout Captured.body_14) hV rfl rfl hR1
  let ⟨aid2, a2, x2, h2⟩ := entry_oneInt (w := .i8) (s := false)
    (l := argLayout Captured.body_14) hV rfl rfl hR2
  let ⟨o, hO⟩ := scalar_cmp_runs 14 [] q.callerMem none none h1 h2 hW1 hW2
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsToV2_runsV2 hO ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `DScalar::partial_cmp` calls `DScalar::cmp`. -/
private theorem scalar_partial_cmp_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_13 q) :
    WellFormedV2 (entryProgForBody Captured.program 13) q := by
  let ⟨p1, p2, hC1, hC2, hR1, hR2, hArgs, hInit⟩ :=
    entry_refs (prog := Captured.program) (id := 13) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  have hW1 := width_of_check rfl rfl hC1
  have hW2 := width_of_check rfl rfl hC2
  let ⟨aid1, a1, x1, h1⟩ := entry_oneInt (l := argLayout Captured.body_13) hV
    rfl rfl hR1
  let ⟨aid2, a2, x2, h2⟩ := entry_oneInt (l := argLayout Captured.body_13) hV
    rfl rfl hR2
  let ⟨o, hO⟩ := scalar_cmp_runs 13 [frameV2 13 0 5
      [.immediate none, .immediate (some (.ptr p1)), .immediate (some (.ptr
        p2)),
        .immediate none, .immediate none, .immediate none]]
    q.callerMem (some ⟨3, []⟩) (some 1) h1 h2 hW1 hW2
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR1)
    (writePlaceDestV2_immediate_ok hC1 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR2)
    (writePlaceDestV2_immediate_ok hC2 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl hArgs.check hArgs.refs hArgs.spans rfl rfl
    rfl rfl) ?_
  refine runsToV2_runsV2 hO ?_
  refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (writePlaceV2_immediate_ok rfl rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (show _ = Except.ok (Val.adtVal 1 (.tuple [.ordering o]), _, _) from
      rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `DVec::assert_fields_are_eq` does nothing. -/
private theorem vec_assert_eq_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q := by
  let ⟨p, rest, _, _, _, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 2) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (show _ = Except.ok (Val.unit, _, _) from rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `DOpt::assert_fields_are_eq` does nothing. -/
private theorem opt_assert_eq_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_7 q) :
    WellFormedV2 (entryProgForBody Captured.program 7) q := by
  let ⟨p, rest, _, _, _, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 7) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (show _ = Except.ok (Val.unit, _, _) from rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl) trivial

/-- `DScalar::assert_fields_are_eq` does nothing. -/
private theorem scalar_assert_eq_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_12 q) :
    WellFormedV2 (entryProgForBody Captured.program 12) q := by
  let ⟨p, rest, _, _, _, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 12) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (show _ = Except.ok (Val.unit, _, _) from rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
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
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      vec_clone_ok
  | 1, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      vec_eq_ok
  | 2, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      vec_assert_eq_ok
  | 3, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      vec_partial_cmp_ok
  | 4, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      vec_cmp_ok
  | 5, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      opt_clone_ok
  | 6, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      opt_eq_ok
  | 7, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      opt_assert_eq_ok
  | 8, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      opt_partial_cmp_ok
  | 9, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      opt_cmp_ok
  | 10, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      scalar_clone_ok
  | 11, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      scalar_eq_ok
  | 12, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      scalar_assert_eq_ok
  | 13, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      scalar_partial_cmp_ok
  | 14, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      scalar_cmp_ok
  | _ + 15, h => cases h

end Proof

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
import Anneal.ByteIterV2
import Anneal.ConstTableV2
import Anneal.StructOpsV2
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.VecBufV2 Anneal.VecOpsV2 Anneal.StructOpsV2 Anneal.ConstTableV2
open Anneal.VecFrameV2 Anneal.CallSummaryV2 Anneal.ByteIterV2
open Anneal.LoopInvV2.Slice

/-! ## The tables -/

/-- No entry of `OCT_LOG` is above 254, by kernel evaluation of the captured
table. Nothing else here looks at its contents. -/
private theorem oct_log_le : tableLe 254 256 Captured.rodata_0 = true :=
  tableLe_of_scan 8 rfl

/-- `OCT_EXP` has 510 entries. -/
private theorem oct_exp_le : tableLe 255 510 Captured.rodata_1 = true :=
  tableLe_of_scan 9 rfl

/-- `OCTET_MUL` has 256 rows of 256 entries. -/
private theorem octet_mul : ChunksV2 12 Captured.rodata_2 := by
  repeat' constructor

private theorem octet_mul_le : tableLe 255 65536 Captured.rodata_2 = true :=
  octet_mul.le

/-! ## Multiplication of two octets -/

/-- The layout of `Octet`. -/
private noncomputable def octetLayout : StructLayout :=
  match Trusted.MirSemantics.getElem? Captured.body_4.locals 1 with
  | some (.ref _ (.struct_ l _)) => l
  | _ => ⟨0, 0, 0, []⟩

private abbrev byteTy : MirTy := .int .i8 false

private theorem check_slice (aid : AllocId) (off : Nat) (n : UInt64) :
    checkValV2 (.slicePtr (tablePtr aid off) n)
      (.ref .shared (.slice byteTy)) = true :=
  checkValV2_slicePtr_iff.mpr ⟨_, _, rfl, rfl⟩

/-- `Octet::fma` -/
private theorem fma_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q := by
  let ⟨p1, rest, _, hC1, hR1, hRest, hRefs, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 0) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  let ⟨y, z, hyz, hC2, hC3⟩ := checkArgsMatchV2_pair_inv hRest
  subst hyz
  let ⟨p2, hP, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hC2
  subst hP
  let ⟨p3, hP, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hC3
  subst hP
  have hR2 := refValid_of_refsValid (Anneal.InitLemmas.bool_and_left hRefs)
  have hR3 := refValid_of_refsValid (Anneal.InitLemmas.bool_and_left
    (Anneal.InitLemmas.bool_and_right hRefs))
  let ⟨aid1, a1, x1, h1⟩ := entry_oneInt (r := .mut) (w := .i8) (s := false)
    (l := octetLayout) hV rfl rfl hR1
  let ⟨b1, hb1, hx1⟩ := byte_inv h1.load.2
  subst hx1
  let ⟨aid2, a2, x2, h2⟩ := entry_oneInt (r := .shared) (w := .i8) (s := false)
    (l := octetLayout) hV rfl rfl hR2
  let ⟨b2, hb2, hx2⟩ := byte_inv h2.load.2
  subst hx2
  let ⟨aid3, a3, x3, h3⟩ := entry_oneInt (r := .shared) (w := .i8) (s := false)
    (l := octetLayout) hV rfl rfl hR3
  let ⟨b3, hb3, hx3⟩ := byte_inv h3.load.2
  subst hx3
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (read_field h2.whole h2.load.1 rfl (Nat.le_refl _) h2.len rfl
      rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_byte hb2) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (show _ = Except.ok (Val.bool (decodeScalar ⟨.i8, false, BitVec.ofNat 128
      b2⟩ !=
        decodeScalar ⟨.i8, false, BitVec.ofNat 128 0⟩), _, _) from rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  cases (decodeScalar ⟨.i8, false, BitVec.ofNat 128 b2⟩ !=
        decodeScalar ⟨.i8, false, BitVec.ofNat 128 0⟩) with
  | false =>
    refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
      ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.unit, _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl) trivial
  | true =>
    refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
      ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (read_field h3.whole h3.load.1 rfl (Nat.le_refl _) h3.len rfl
        rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_byte hb3) rfl rfl)) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.bool (decodeScalar ⟨.i8, false, BitVec.ofNat 128
        b3⟩ !=
          decodeScalar ⟨.i8, false, BitVec.ofNat 128 0⟩), _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    cases (decodeScalar ⟨.i8, false, BitVec.ofNat 128 b3⟩ !=
          decodeScalar ⟨.i8, false, BitVec.ofNat 128 0⟩) with
    | false =>
      refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
        ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (show _ = Except.ok (Val.unit, _, _) from rfl)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
      refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl) trivial
    | true =>
      refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
        ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      -- `log_u`
      have hF0 := freshV2_entry q.callerMem
      have t1 := tableMem_table (m := (entryMemoryWithCaller q.callerMem))
        oct_log_le rfl
      have hFr1 := tableMem_framed (T := Captured.rodata_0) hF0
      have hF1 := tableMem_fresh (T := Captured.rodata_0) hF0
      let ⟨u, hu, hu', hRu⟩ := t1.entry hb2
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (const_ref (.array 256 .byte) oct_log_le rfl)
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_ref_deref_ok rfl rfl rfl
          (t1.refValid (.array 256 .byte) (Nat.le_refl _)))
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (t1.unsize .byte (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl
          rfl)
        (writePlaceDestV2_immediate_ok (check_slice _ _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (read_field (h2.framed hFr1 (fun h => h)).whole (h2.framed hFr1 (fun h
          => h)).load.1 rfl (Nat.le_refl _) (h2.framed hFr1 (fun h => h)).len
            rfl
          rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_byte hb2) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (cast_byte hb2 rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hb2)) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
        (t1.lookup hb2)
        (writePlaceV2_immediate_ok (check_tablePtr .byte _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (hRu rfl rfl)
        (writePlaceDestV2_immediate_ok (check_byte hu') rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (cast_byte hu' rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hu')) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      -- `log_v`
      have t2 := tableMem_table
        (m := tableMem (entryMemoryWithCaller q.callerMem) Captured.rodata_0)
        oct_log_le rfl
      have hFr2 := tableMem_framed (T := Captured.rodata_0) hF1
      have hF2 := tableMem_fresh (T := Captured.rodata_0) hF1
      let ⟨v, hv, hv', hRv⟩ := t2.entry hb3
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (const_ref (.array 256 .byte) oct_log_le rfl)
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_ref_deref_ok rfl rfl rfl
          (t2.refValid (.array 256 .byte) (Nat.le_refl _)))
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (t2.unsize .byte (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl
          rfl)
        (writePlaceDestV2_immediate_ok (check_slice _ _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (read_field ((h3.framed hFr1 (fun h => h)).framed hFr2 (fun h =>
          h)).whole ((h3.framed hFr1 (fun h => h)).framed hFr2 (fun h =>
            h)).load.1 rfl (Nat.le_refl _) ((h3.framed hFr1 (fun h => h)).framed
              hFr2 (fun h => h)).len rfl
          rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_byte hb3) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (cast_byte hb3 rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hb3)) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
        (t2.lookup hb3)
        (writePlaceV2_immediate_ok (check_tablePtr .byte _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (hRv rfl rfl)
        (writePlaceDestV2_immediate_ok (check_byte hv') rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (cast_byte hv' rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hv')) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      -- The sum of two entries of `OCT_LOG` is an index of `OCT_EXP`.
      have hSum : u + v < 510 := Nat.lt_of_le_of_lt (Nat.add_le_add hu hv)
        (Nat.le_of_ble_eq_true rfl)
      have hSum' : u + v < Nat.pow 2 64 := Nat.lt_trans hSum
        (Nat.le_of_ble_eq_true rfl)
      have t3 := tableMem_table (m := tableMem (tableMem
        (entryMemoryWithCaller q.callerMem) Captured.rodata_0)
        Captured.rodata_0) oct_exp_le rfl
      have hFr3 := tableMem_framed (T := Captured.rodata_1) hF2
      let ⟨e, _, he, hRe⟩ := t3.entry hSum
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (const_ref (.array 510 .byte) oct_exp_le rfl)
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 510 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_ref_deref_ok rfl rfl rfl
          (t3.refValid (.array 510 .byte) (Nat.le_refl _)))
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 510 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (t3.unsize .byte (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl
          rfl)
        (writePlaceDestV2_immediate_ok (check_slice _ _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_copy_ok rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hu')) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_copy_ok rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hv')) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (add_indexes hSum' rfl rfl rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index hSum') rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
        (t3.lookup hSum)
        (writePlaceV2_immediate_ok (check_tablePtr .byte _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (hRe rfl rfl)
        (writePlaceDestV2_immediate_ok (check_byte he) rfl rfl)) ?_
      let h1' := ((h1.framed hFr1 (fun h => h)).framed hFr2 (fun h => h)).framed
        hFr3 (fun h => h)
      let ⟨z, hz, hXor⟩ := xor_bytes hb1 he
      let ⟨m4, hW⟩ := h1'.store (check_byte hz)
      refine runsV2_step (step_store rfl rfl rfl rfl rfl
        (hXor (readPlace_field h1'.whole h1'.load.1 rfl (Nat.le_refl _) h1'.len
          rfl
          rfl rfl rfl rfl) rfl rfl rfl) (hW _)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (show _ = Except.ok (Val.unit, _, _) from rfl)
        (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl) trivial

/-- `<&Octet as Mul<&Octet>>::mul` -/
private theorem mul_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q := by
  let ⟨p1, rest, _, hC1, hR1, hRest, hRefs, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 1) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  let ⟨y, hy, hC2⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hy
  let ⟨p2, hP, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hC2
  subst hP
  have hR2 := refValid_of_refsValid (Anneal.InitLemmas.bool_and_left hRefs)
  let ⟨aid1, a1, x1, h1⟩ := entry_oneInt (r := .shared) (w := .i8) (s := false)
    (l := octetLayout) hV rfl rfl hR1
  let ⟨b1, hb1, hx1⟩ := byte_inv h1.load.2
  subst hx1
  let ⟨aid2, a2, x2, h2⟩ := entry_oneInt (r := .shared) (w := .i8) (s := false)
    (l := octetLayout) hV rfl rfl hR2
  let ⟨b2, hb2, hx2⟩ := byte_inv h2.load.2
  subst hx2
  have hZero : checkValV2 (.tuple [uintV .i8 0])
      (.struct_ octetLayout [byteTy]) = true := by
    change (checkValV2 (uintV .i8 0) byteTy && true) = true
    rw [check_byte (Nat.le_of_ble_eq_true rfl)]
    rfl
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (read_field h1.whole h1.load.1 rfl (Nat.le_refl _) h1.len rfl
      rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_byte hb1) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (show _ = Except.ok (Val.bool (decodeScalar ⟨.i8, false, BitVec.ofNat 128
      b1⟩ ==
        decodeScalar ⟨.i8, false, BitVec.ofNat 128 0⟩), _, _) from rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  cases (decodeScalar ⟨.i8, false, BitVec.ofNat 128 b1⟩ ==
        decodeScalar ⟨.i8, false, BitVec.ofNat 128 0⟩) with
  | true =>
    refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
      ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (aggregate_ok (vs := [uintV .i8 0]) hZero rfl rfl rfl)
      (writePlaceDestV2_immediate_ok hZero rfl rfl)) ?_
    refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl) trivial
  | false =>
    refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
      ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (read_field h2.whole h2.load.1 rfl (Nat.le_refl _) h2.len rfl
        rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_byte hb2) rfl rfl)) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.bool (decodeScalar ⟨.i8, false, BitVec.ofNat 128
        b2⟩ ==
          decodeScalar ⟨.i8, false, BitVec.ofNat 128 0⟩), _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    cases (decodeScalar ⟨.i8, false, BitVec.ofNat 128 b2⟩ ==
          decodeScalar ⟨.i8, false, BitVec.ofNat 128 0⟩) with
    | true =>
      refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
        ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (aggregate_ok (vs := [uintV .i8 0]) hZero rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hZero rfl rfl)) ?_
      refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl) trivial
    | false =>
      refine runsV2_step (evalStepV2_switchInt_bool rfl rfl rfl rfl rfl rfl rfl)
        ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      -- `log_u`
      have hF0 := freshV2_entry q.callerMem
      have t1 := tableMem_table (m := (entryMemoryWithCaller q.callerMem))
        oct_log_le rfl
      have hFr1 := tableMem_framed (T := Captured.rodata_0) hF0
      have hF1 := tableMem_fresh (T := Captured.rodata_0) hF0
      let ⟨u, hu, hu', hRu⟩ := t1.entry hb1
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (const_ref (.array 256 .byte) oct_log_le rfl)
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_ref_deref_ok rfl rfl rfl
          (t1.refValid (.array 256 .byte) (Nat.le_refl _)))
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (t1.unsize .byte (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl
          rfl)
        (writePlaceDestV2_immediate_ok (check_slice _ _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (read_field (h1.framed hFr1 (fun h => h)).whole (h1.framed hFr1 (fun h
          => h)).load.1 rfl (Nat.le_refl _) (h1.framed hFr1 (fun h => h)).len
            rfl
          rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_byte hb1) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (cast_byte hb1 rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hb1)) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
        (t1.lookup hb1)
        (writePlaceV2_immediate_ok (check_tablePtr .byte _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (hRu rfl rfl)
        (writePlaceDestV2_immediate_ok (check_byte hu') rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (cast_byte hu' rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hu')) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      -- `log_v`
      have t2 := tableMem_table
        (m := tableMem (entryMemoryWithCaller q.callerMem) Captured.rodata_0)
        oct_log_le rfl
      have hFr2 := tableMem_framed (T := Captured.rodata_0) hF1
      have hF2 := tableMem_fresh (T := Captured.rodata_0) hF1
      let ⟨v, hv, hv', hRv⟩ := t2.entry hb2
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (const_ref (.array 256 .byte) oct_log_le rfl)
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_ref_deref_ok rfl rfl rfl
          (t2.refValid (.array 256 .byte) (Nat.le_refl _)))
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (t2.unsize .byte (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl
          rfl)
        (writePlaceDestV2_immediate_ok (check_slice _ _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (read_field ((h2.framed hFr1 (fun h => h)).framed hFr2 (fun h =>
          h)).whole ((h2.framed hFr1 (fun h => h)).framed hFr2 (fun h =>
            h)).load.1 rfl (Nat.le_refl _) ((h2.framed hFr1 (fun h => h)).framed
              hFr2 (fun h => h)).len rfl
          rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_byte hb2) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (cast_byte hb2 rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hb2)) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
        (t2.lookup hb2)
        (writePlaceV2_immediate_ok (check_tablePtr .byte _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (hRv rfl rfl)
        (writePlaceDestV2_immediate_ok (check_byte hv') rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (cast_byte hv' rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hv')) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      -- The sum of two entries of `OCT_LOG` is an index of `OCT_EXP`.
      have hSum : u + v < 510 := Nat.lt_of_le_of_lt (Nat.add_le_add hu hv)
        (Nat.le_of_ble_eq_true rfl)
      have hSum' : u + v < Nat.pow 2 64 := Nat.lt_trans hSum
        (Nat.le_of_ble_eq_true rfl)
      have t3 := tableMem_table (m := tableMem (tableMem
        (entryMemoryWithCaller q.callerMem) Captured.rodata_0)
        Captured.rodata_0) oct_exp_le rfl
      have hFr3 := tableMem_framed (T := Captured.rodata_1) hF2
      let ⟨e, _, he, hRe⟩ := t3.entry hSum
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (const_ref (.array 510 .byte) oct_exp_le rfl)
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 510 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_ref_deref_ok rfl rfl rfl
          (t3.refValid (.array 510 .byte) (Nat.le_refl _)))
        (writePlaceDestV2_immediate_ok (check_tablePtr (.array 510 .byte) _ _)
          rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (t3.unsize .byte (Nat.le_refl _) (Nat.le_refl _) rfl rfl rfl
          rfl)
        (writePlaceDestV2_immediate_ok (check_slice _ _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_copy_ok rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hu')) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (evalRvalueV2_use_copy_ok rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index (byte_lt hv')) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (add_indexes hSum' rfl rfl rfl rfl rfl rfl)
        (writePlaceDestV2_immediate_ok (check_index hSum') rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
        (t3.lookup hSum)
        (writePlaceV2_immediate_ok (check_tablePtr .byte _ _) rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (hRe rfl rfl)
        (writePlaceDestV2_immediate_ok (check_byte he) rfl rfl)) ?_
      have hOut : checkValV2 (.tuple [uintV .i8 e])
          (.struct_ octetLayout [byteTy]) = true := by
        change (checkValV2 (uintV .i8 e) byteTy && true) = true
        rw [check_byte he]
        rfl
      refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
        (aggregate_ok hOut rfl rfl rfl)
        (writePlaceDestV2_immediate_ok hOut rfl rfl)) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
      exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
        rfl rfl rfl) trivial

/-! ## The loops over `octets` -/

/-- The layout of local `i` of `body`, which holds an iterator. -/
private noncomputable def iterLayout (body : Body) (i : LocalId) :
    StructLayout :=
  match Trusted.MirSemantics.getElem? body.locals i with
  | some (.struct_ l _) => l
  | _ => ⟨0, 0, 0, []⟩

private theorem octet_spans (m : MemoryState) (p : PtrVal) :
    spansPairwiseDisjoint (valueAccessSpansList m
      [.ref .shared (.struct_ octetLayout [byteTy])] [.ptr p]) = true := by
  cases p with
  | mk a _ _ => cases a <;> rfl

private theorem check_rows (aid : AllocId) (off : Nat) (n : UInt64) :
    checkValV2 (.slicePtr (tablePtr aid off) n)
      (.ref .shared (.slice (.array byteTy 256))) = true :=
  checkValV2_slicePtr_iff.mpr ⟨_, _, rfl, rfl⟩

/-- The iterator of `mulassign_scalar_fallback`, a `slice::IterMut<u8>`. -/
private noncomputable abbrev mulIter : StructLayout := iterLayout
  Captured.body_2 6

private theorem mul_iter : IterTyV2 mulIter none := ⟨rfl, rfl, rfl, rfl⟩

private theorem mul_payload {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hS : refValidInMem m .mut (.slice byteTy) (.slicePtr p n) = .ok ()) :
    refsValidInMem m (iterTy mulIter none) (iterVal p n none) = true :=
  (iter_payload hS).1

private theorem mul_cell (it : AllocId) :
    checkValV2 (.ptr (cellPtr it)) (.ref .mut (iterTy mulIter none)) = true :=
  check_cellPtr it

/-- The call of `next` in the loop. -/
private noncomputable def mulSite :
    Site (entryProgForBody Captured.program 2) (iterTy mulIter none) where
  id := 2
  block := 4
  index := 6
  src := 12
  dst := 11
  dstTy := .option (.ref .mut byteTy)
  target := 5
  body := Captured.body_2
  active := fun _ => rfl
  lookup := ⟨_, _, rfl, rfl, rfl, rfl⟩
  source := rfl
  result := rfl
  typed := ⟨_, rfl, rfl, rfl⟩

/-- The locals at that call, which are the same in every iteration: what
changes is the iterator, in memory because `_12` and `_13` refer to it. -/
private abbrev mulLocals (p2 : PtrVal) (s : Nat) (it : AllocId) :
    List LocalSlot :=
  [.immediate (some .unit), .immediate none, .immediate (some (.ptr p2)),
    .immediate (some (uintV .isize s)), .dead, .dead, .immediate none, .dead,
    .indirect ⟨it, 0⟩, .immediate (some .unit), .immediate (some .unit),
    .immediate none, .immediate (some (.ptr (cellPtr it))),
    .immediate (some (.ptr (cellPtr it))), .immediate none, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead]

/-- `mulassign_scalar_fallback` -/
private theorem mulassign_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_2 q) :
    WellFormedV2 (entryProgForBody Captured.program 2) q := by
  let ⟨p, n, rest, _, hW, hFits, hS, hRest, hRefs, hInit⟩ :=
    entry_bytes (prog := Captured.program) (id := 2) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  let ⟨y, hy, hC2⟩ := checkArgsMatchV2_singleton_inv hRest
  subst hy
  let ⟨p2, hP, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hC2
  subst hP
  have hR2 := refValid_of_refsValid (Anneal.InitLemmas.bool_and_left hRefs)
  let ⟨aid2, a2, x2, h2⟩ := entry_oneInt (r := .shared) (w := .i8) (s := false)
    (l := octetLayout) hV rfl rfl hR2
  let ⟨b2, hb2, hx2⟩ := byte_inv h2.load.2
  subst hx2
  have hF0 := freshV2_entry q.callerMem
  let ⟨m1, hIt, hF1, hFr1, hBorrow⟩ := borrow_iter hF0 mul_iter hW True.intro
    hFits hS
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR2)
    (writePlaceDestV2_immediate_ok hC2 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl hRest hRefs (octet_spans _ _) rfl rfl
    rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (read_field h2.whole h2.load.1 rfl (Nat.le_refl _) h2.len rfl
      rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_byte hb2) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (writePlaceV2_immediate_ok (check_byte hb2) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (from_byte hb2)
    (writePlaceV2_immediate_ok (check_index (byte_lt hb2)) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (retag_ok rfl (refs_bytes hS) rfl)
    (writePlaceDestV2_immediate_ok (check_slicePtr n hW) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (make_iter mul_iter hW hS)
    (writePlaceV2_immediate_ok (iter_check hW True.intro) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_nop rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (retag_ok rfl (mul_payload hS) rfl)
    (writePlaceDestV2_immediate_ok (iter_check hW True.intro) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (hBorrow rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (mul_cell _) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hIt.receiver.valid)
    (writePlaceDestV2_immediate_ok (mul_cell _) rfl rfl)) ?_
  refine mulSite.runs (Inv := fun v l m => ∃ p n,
      v = iterVal p n none ∧
        l = mulLocals p2 b2 (entryMemoryWithCaller q.callerMem).nextAllocId ∧
        ByteIterV2 m (entryMemoryWithCaller q.callerMem).nextAllocId mulIter
          none p n ∧ FreshV2 m)
    ?_ (.iter _ _ _ _ _ _) ⟨p, n, rfl, rfl, hIt, hF1⟩
  intro v l m ⟨p, n, hv, hl, hB, hF⟩
  subst hv
  subst hl
  refine ⟨rfl, cellPtr _, ⟨_, 0⟩, _, _, rfl, hB.receiver, fun _ => ?_,
    fun item tail hY => ?_⟩
  · -- No byte is left: the function returns.
    let ⟨m', hFree⟩ := hB.free
    refine ⟨_, _, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_nop rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩, _,
        _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step
      (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.unit, _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl hFree) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl) trivial
  · -- `next` yields the byte at `p` and leaves an iterator over the others.
    let ⟨p', n', m2, hItem, hTail, _, hStore, hB2, ⟨b, a, hAt, hNe⟩, _, hFresh⟩
      :=
      hB.advance hY
    subst hItem
    subst hTail
    let ⟨x, hx, hRead⟩ := hAt.read
    have hF2 := hFresh hF
    -- The entry of `OCTET_MUL` that the body reads.
    have t := tableMem_table (m := m2) octet_mul_le rfl
    have hFr := tableMem_framed (T := Captured.rodata_2) hF2
    have hRow : 0 + b2 * (256 * 1) + 256 * 1 ≤ 65536 :=
      row_le hb2 (Nat.le_refl _)
    let ⟨y, _, hy, hEntry⟩ := t.entry (row_le hx hRow)
    -- Writing it leaves the iterator intact.
    let ⟨m4, E, hW4, hE, hPos, hWrite⟩ := (hAt.framed hFr (fun h => h)).write hy
    have hB4 := (hB2.framed hFr).wrote hW4 hE hPos hNe
    have hF4 := (writeBytes_inv hW4).2.2.1 (tableMem_fresh hF2)
    refine ⟨m2, _, _, _, _, hStore, writePlaceV2_immediate_ok
      (check_item (n := n) (c := none) hB.width True.intro) rfl rfl, ?_, p', n',
        rfl, rfl,
      hB4, hF4⟩
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_nop rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, _,
        _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step
      (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (retag_ok rfl hAt.ref.2 rfl)
      (writePlaceDestV2_immediate_ok hAt.ref.1 rfl rfl)) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (use_read (hRead rfl rfl))
      (writePlaceDestV2_immediate_ok (check_byte hx) rfl rfl)) ?_
    refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (from_byte hx)
      (writePlaceV2_immediate_ok (check_index (byte_lt hx)) rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (const_ref (.array 256 (.array 256 .byte)) octet_mul_le rfl)
      (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 (.array 256
        .byte)) _ _) rfl rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl
        (t.refValid (.array 256 (.array 256 .byte)) (Nat.le_refl _)))
      (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 (.array 256
        .byte)) _ _) rfl rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (t.unsize (.array 256 .byte) (Nat.le_of_ble_eq_true rfl) (Nat.le_refl _)
        rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_rows _ _ _) rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_index (byte_lt hb2)) rfl rfl)) ?_
    refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (t.get (.array 256 .byte) (Nat.le_of_ble_eq_true rfl) (Nat.le_refl _) hb2)
      (writePlaceV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _) rfl
        rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl (t.refValid (.array 256 .byte)
        hRow))
      (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _) rfl
        rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (t.unsize .byte (Nat.le_refl _) hRow rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_slice _ _ _) rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_index (byte_lt hx)) rfl rfl)) ?_
    refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (t.get .byte (Nat.le_refl _) hRow hx)
      (writePlaceV2_immediate_ok (check_tablePtr .byte _ _) rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (hEntry rfl rfl)
      (writePlaceDestV2_immediate_ok (check_byte hy) rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (step_store rfl rfl rfl rfl rfl
      (show _ = Except.ok (uintV .i8 y, _, _) from rfl) (hWrite _)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.unit, _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.unit, _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (hB4.borrow rfl rfl)
      (writePlaceDestV2_immediate_ok (mul_cell _) rfl rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hB4.receiver.valid)
      (writePlaceDestV2_immediate_ok (mul_cell _) rfl rfl)) ?_
    exact .refl _

/-- The iterator of `fused_addassign_mul_scalar_fallback`, an
`Enumerate<slice::IterMut<u8>>`. -/
private noncomputable abbrev fusedIter : StructLayout :=
  iterLayout Captured.body_3 7

private theorem fused_iter (i : Nat) : IterTyV2 fusedIter (some i) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem fused_payload {m : MemoryState} {p : PtrVal} {n : UInt64}
    (i : Nat)
    (hS : refValidInMem m .mut (.slice byteTy) (.slicePtr p n) = .ok ()) :
    refsValidInMem m (iterTy fusedIter (some i)) (iterVal p n (some i)) =
      true :=
  (iter_payload hS).1

private theorem fused_cell (it : AllocId) :
    checkValV2 (.ptr (cellPtr it)) (.ref .mut (iterTy fusedIter (some 0))) =
      true :=
  check_cellPtr it

/-- The call of `next` in the loop. -/
private noncomputable def fusedSite :
    Site (entryProgForBody Captured.program 3)
      (iterTy fusedIter (some 0)) where
  id := 3
  block := 5
  index := 6
  src := 15
  dst := 14
  dstTy := .option (.tuple [.int .isize false, .ref .mut byteTy])
  target := 6
  body := Captured.body_3
  active := fun _ => rfl
  lookup := ⟨_, _, rfl, rfl, rfl, rfl⟩
  source := rfl
  result := rfl
  typed := ⟨_, rfl, rfl, rfl⟩

/-- The locals at that call, which are the same in every iteration. -/
private abbrev fusedLocals (octets : Val) (other : Val) (p3 : PtrVal) (s : Nat)
    (it : AllocId) : List LocalSlot :=
  [.immediate (some .unit), .immediate (some octets), .immediate (some other),
    .immediate (some (.ptr p3)), .immediate (some (uintV .isize s)), .dead,
    .dead, .immediate none, .dead, .dead, .dead, .indirect ⟨it, 0⟩,
    .immediate (some .unit), .immediate (some .unit), .immediate none,
    .immediate (some (.ptr (cellPtr it))),
    .immediate (some (.ptr (cellPtr it))), .immediate none, .immediate none,
    .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead, .dead,
    .dead, .dead, .dead, .dead, .dead, .dead]

/-- `fused_addassign_mul_scalar_fallback`, when `other` is long enough. -/
private theorem fused_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_3 q)
    (hPre : Spec.safety Captured.body_3.identity q) :
    WellFormedV2 (entryProgForBody Captured.program 3) q := by
  let ⟨p, n, rest, hQ, hW, hFits, hS, hRest, hRefs, hInit⟩ :=
    entry_bytes (prog := Captured.program) (id := 3) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl
  let ⟨y, z, hyz, hC2, hC3⟩ := checkArgsMatchV2_pair_inv hRest
  subst hyz
  let ⟨r, k, hy, hRW⟩ := checkValV2_slicePtr_iff.mp hC2
  subst hy
  let ⟨p3, hP, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hC3
  subst hP
  have hO := refValid_of_refsValid (Anneal.InitLemmas.bool_and_left hRefs)
  have hRF := slice_fits hV hO
  have hRefs3 := Anneal.InitLemmas.bool_and_right hRefs
  have hR3 := refValid_of_refsValid (Anneal.InitLemmas.bool_and_left hRefs3)
  -- The precondition.
  have hLe : n.toNat ≤ k.toNat := hPre rfl _ _ _ _ _ hQ
  let ⟨aid3, a3, x3, h3⟩ := entry_oneInt (r := .shared) (w := .i8) (s := false)
    (l := octetLayout) hV rfl rfl hR3
  let ⟨b3, hb3, hx3⟩ := byte_inv h3.load.2
  subst hx3
  have hF0 := freshV2_entry q.callerMem
  have hC0 : CountV2 n (some 0) := by
    change 0 + n.toNat < Nat.pow 2 64
    rw [Nat.zero_add]
    exact Anneal.InitLemmas.u64_toNat_lt n
  let ⟨m1, hIt, hF1, hFr1, hBorrow⟩ := borrow_iter hF0 (fused_iter 0) hW hC0
    hFits hS
  have hO1 := (KeepsV2.of_framed hFr1).slice (fun _ _ h => h) hO
  -- `other` is not in the iterator's allocation, which is new.
  have hNO : ∀ b, r.allocId = some b →
      ¬ b = (entryMemoryWithCaller q.callerMem).nextAllocId := by
    intro b hb hE
    let ⟨x, hx⟩ := slice_found hO hb
    have hLt := hF0 b x hx
    rw [hE] at hLt
    exact Nat.lt_irrefl _ hLt
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR3)
    (writePlaceDestV2_immediate_ok hC3 rfl rfl)) ?_
  refine runsV2_step (evalStepV2_call_ok_imm rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl (checkArgsMatchV2_cons_iff.mpr ⟨_, _, rfl, hC3, rfl⟩)
      hRefs3 (octet_spans _ _) rfl rfl
    rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local_callers rfl rfl rfl rfl
    (read_field h3.whole h3.load.1 rfl (Nat.le_refl _) h3.len rfl
      rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_byte hb3) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_return_call_ok rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (writePlaceV2_immediate_ok (check_byte hb3) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (cast_byte hb3 rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_index (byte_lt hb3)) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hS)
    (writePlaceDestV2_immediate_ok (check_slicePtr n hW) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (make_iter (l := iterLayout Captured.body_3 9) ⟨rfl, rfl, rfl, rfl⟩ hW hS)
    (writePlaceV2_immediate_ok (iter_check (c := none) hW True.intro) rfl rfl))
      ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (make_enumerate (l := iterLayout Captured.body_3 9)
      ⟨rfl, rfl, rfl, rfl⟩ (fused_iter 0) hW hS)
    (writePlaceV2_immediate_ok (iter_check hW hC0) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (into_iter (l := fusedIter) (c := some 0) (fused_iter 0) hS)
    (writePlaceV2_immediate_ok (iter_check hW hC0) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_nop rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (retag_ok rfl (fused_payload 0 hS) rfl)
    (writePlaceDestV2_immediate_ok (iter_check hW hC0) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (hBorrow rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (fused_cell _) rfl rfl)) ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hIt.receiver.valid)
    (writePlaceDestV2_immediate_ok (fused_cell _) rfl rfl)) ?_
  refine fusedSite.runs (Inv := fun v l m => ∃ i p' j,
      v = iterVal p' j (some i) ∧
        l = fusedLocals (.slicePtr p n) (.slicePtr r k) p3 b3
          (entryMemoryWithCaller q.callerMem).nextAllocId ∧
        ByteIterV2 m (entryMemoryWithCaller q.callerMem).nextAllocId fusedIter
          (some i) p' j ∧ FreshV2 m ∧
        refValidInMem m .shared (.slice byteTy) (.slicePtr r k) = .ok () ∧
        i + j.toNat ≤ k.toNat)
    ?_ (.enumerate _ _ _ _ _ _ _)
    ⟨0, p, n, rfl, rfl, hIt, hF1, hO1, by rw [Nat.zero_add]; exact hLe⟩
  intro v l m ⟨i, p', j, hv, hl, hB, hF, hO, hLe⟩
  subst hv
  subst hl
  refine ⟨rfl, cellPtr _, ⟨_, 0⟩, _, _, rfl, hB.receiver, fun _ => ?_,
    fun item tail hY => ?_⟩
  · -- No byte is left: the function returns.
    let ⟨m', hFree⟩ := hB.free
    refine ⟨_, _, writePlaceV2_immediate_ok rfl rfl rfl, ?_⟩
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_nop rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.scalar ⟨.isize, true, BitVec.ofNat 128 0⟩, _,
        _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step
      (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.unit, _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl hFree) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine runsV2_step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    exact runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl) trivial
  · -- `next` yields `i` and the byte at `p'`, and leaves an iterator over the
    -- others.
    let ⟨p'', j', m2, hItem, hTail, hLen, hStore, hB2, ⟨b, a, hAt, hNe⟩, hFrI,
      hFresh⟩ := hB.advance hY
    subst hItem
    subst hTail
    have hF2 := hFresh hF
    have hI : i < k.toNat := by
      refine Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ?_) hLe
      rw [← hLen]
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_add_right _ _)
    have hLe' : i + 1 + j'.toNat ≤ k.toNat := by
      rw [Nat.add_assoc, hLen]
      exact hLe
    -- The entry of `OCTET_MUL` that the body reads.
    have t := tableMem_table (m := m2) octet_mul_le rfl
    have hFr := tableMem_framed (T := Captured.rodata_2) hF2
    have hRow : 0 + b3 * (256 * 1) + 256 * 1 ≤ 65536 :=
      row_le hb3 (Nat.le_refl _)
    have hO3 := (KeepsV2.of_framed hFr).slice (fun _ _ h => h)
      ((KeepsV2.of_framed hFrI).slice hNO hO)
    let ⟨oq, ob, oa, hGet, hOAt⟩ := slice_get hO3 hRW hRF hI
    let ⟨o, ho, hReadO⟩ := hOAt.read
    let ⟨y, _, hy, hEntry⟩ := t.entry (row_le ho hRow)
    -- Writing the sum leaves the iterator and `other` intact.
    have hAt3 := hAt.framed hFr (fun h => h)
    let ⟨x, hx, hRead⟩ := hAt3.read
    let ⟨w, hw, hXor⟩ := xor_bytes hx hy
    let ⟨m4, E, hW4, hE, hPos, hWrite⟩ := hAt3.write hw
    have hB4 := (hB2.framed hFr).wrote hW4 hE hPos hNe
    have hF4 := (writeBytes_inv hW4).2.2.1 (tableMem_fresh hF2)
    have hO4 := (KeepsV2.of_write hW4 hE hPos).slice (fun _ _ h => h) hO3
    refine ⟨m2, _, _, _, _, hStore, writePlaceV2_immediate_ok
      (check_item (n := j) (c := some i) hB.width hB.count) rfl rfl, ?_, i + 1,
      p'', j', rfl, rfl, hB4, hF4, hO4, hLe'⟩
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_nop rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.scalar ⟨.isize, true, BitVec.ofNat 128 1⟩, _,
        _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step
      (evalStepV2_switchInt_scalar_callers rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (uintV .isize i, _, _) from rfl)
      (writePlaceDestV2_immediate_ok (check_index hB.count.lt) rfl rfl)) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (retag_ok rfl hAt.ref.2 rfl)
      (writePlaceDestV2_immediate_ok hAt.ref.1 rfl rfl)) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (const_ref (.array 256 (.array 256 .byte)) octet_mul_le rfl)
      (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 (.array 256
        .byte)) _ _) rfl rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl
        (t.refValid (.array 256 (.array 256 .byte)) (Nat.le_refl _)))
      (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 (.array 256
        .byte)) _ _) rfl rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (t.unsize (.array 256 .byte) (Nat.le_of_ble_eq_true rfl) (Nat.le_refl _)
        rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_rows _ _ _) rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_index (byte_lt hb3)) rfl rfl)) ?_
    refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (t.get (.array 256 .byte) (Nat.le_of_ble_eq_true rfl) (Nat.le_refl _) hb3)
      (writePlaceV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _) rfl
        rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl (t.refValid (.array 256 .byte)
        hRow))
      (writePlaceDestV2_immediate_ok (check_tablePtr (.array 256 .byte) _ _) rfl
        rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (t.unsize .byte (Nat.le_refl _) hRow rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_slice _ _ _) rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hO3)
      (writePlaceDestV2_immediate_ok hC2 rfl rfl)) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_use_copy_ok rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_index hB.count.lt) rfl rfl)) ?_
    refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (hGet)
      (writePlaceV2_immediate_ok hOAt.ref.1 rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (use_read (hReadO rfl rfl))
      (writePlaceDestV2_immediate_ok (check_byte ho) rfl rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (cast_byte ho rfl rfl rfl)
      (writePlaceDestV2_immediate_ok (check_index (byte_lt ho)) rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (t.get .byte (Nat.le_refl _) hRow ho)
      (writePlaceV2_immediate_ok (check_tablePtr .byte _ _) rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (hEntry rfl rfl)
      (writePlaceDestV2_immediate_ok (check_byte hy) rfl rfl)) ?_
    refine .step (step_store rfl rfl rfl rfl rfl
      (hXor (hRead rfl rfl) rfl rfl rfl) (hWrite _)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.unit, _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageDead rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (show _ = Except.ok (Val.unit, _, _) from rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine .step (evalStepV2_goto rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_storageLive rfl rfl rfl rfl rfl rfl rfl) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (hB4.borrow rfl rfl)
      (writePlaceDestV2_immediate_ok (fused_cell _) rfl rfl)) ?_
    refine .step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hB4.receiver.valid)
      (writePlaceDestV2_immediate_ok (fused_cell _) rfl rfl)) ?_
    exact .refl _

/-- `Octet::byte` -/
private theorem byte_ok (q : Query)
    (hV : ValidEntryArgsV2 Captured.body_4 q) :
    WellFormedV2 (entryProgForBody Captured.program 4) q := by
  let ⟨p1, rest, _, _, hR1, hRest, _, _, hInit⟩ :=
    entry_ref (prog := Captured.program) (id := 4) hV
      (by unfold BodyStaticAdmittedV2; decide) rfl rfl rfl rfl rfl
  cases checkArgsMatchV2_nil_iff.mp hRest
  let ⟨aid1, a1, x1, h1⟩ := entry_oneInt (r := .shared) (w := .i8) (s := false)
    (l := octetLayout) hV rfl rfl hR1
  let ⟨b1, hb1, hx1⟩ := byte_inv h1.load.2
  subst hx1
  refine wellFormedV2_of_runsV2 (post := fun _ => True) hInit ?_
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (read_field h1.whole h1.load.1 rfl (Nat.le_refl _) h1.len rfl
      rfl rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (check_byte hb1) rfl rfl)) ?_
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
      (b.isUnsafe = true → Spec.safety b.identity q) →
      WellFormedV2 (entryProgForBody Captured.program id) q) :
    BodyVerifiedWithCallSafetyV2 Captured.program id body Spec.specs := by
  cases hBody.symm.trans hB
  exact ⟨hB, hAdm, h⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro id body hBody
  match id, hBody with
  | 0, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      (fun q hV _ => fma_ok q hV)
  | 1, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      (fun q hV _ => mul_ok q hV)
  | 2, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      (fun q hV _ => mulassign_ok q hV)
  | 3, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      (fun q hV hPre => fused_ok q hV (hPre rfl))
  | 4, h =>
    exact verified h rfl (by unfold BodyStaticAdmittedV2; decide)
      (fun q hV _ => byte_ok q hV)
  | _ + 5, h => cases h

end Proof

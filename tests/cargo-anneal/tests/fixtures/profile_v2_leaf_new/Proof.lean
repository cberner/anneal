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
import Anneal.MirWp.V2Memory.Refs
import Anneal.MirWp.LeBytesBridge
import Anneal.MirSymExec.V2.Program.Contract
import Anneal.MirWp.Reflection
import Anneal.Redb.KeyOrder
import Anneal.Redb.LeafCount

namespace Proof

open Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec Anneal.Redb.KeyOrder
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Captured

abbrev byteTy : MirTy := .int .i8 false
abbrev bytes : MirTy := .slice byteTy
abbrev pair : MirTy := .array byteTy 2
abbrev arr (xs : List UInt8) : Val := .array (xs.map byteValue)

-- Loading an initialized [u8; 2] reads each byte in order, at the
-- offset of the subslice. The byte values can carry arbitrary provenance.
private theorem chunks (bs : List AllocByte) (h : isSliceAllInit bs = true) :
    ∃ xs, initBytes? bs = some xs ∧ xs.length = bs.length ∧
      decodeFixedChunks 1 (decodeValV2 .little byteTy) bs.length bs =
        .ok (some (xs.map byteValue)) ∧
      checkValUniformV2 (fun v => checkValV2 v byteTy) (xs.map byteValue) = true := by
  induction bs with
  | nil => exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cons b bs ih =>
    cases b with
    | uninit => cases h
    | init x prov =>
      let ⟨xs, hi, hl, hd, hc⟩ := ih h
      let ⟨hv, hw⟩ := LeBytesBridge.decodeVal_int_of_initBytes? .little .i8 false
        (bs := [.init x prov]) (raw := [x]) rfl rfl
      have eq : decodeUInt .little [x] = x.toNat :=
        Nat.add_zero _
      rw [eq] at hv hw
      have read : decodeValV2 .little byteTy [.init x prov] =
          .ok (some (byteValue x)) := hv
      have check : checkValV2 (byteValue x) byteTy = true := hw
      refine ⟨x :: xs, ?_, congrArg Nat.succ hl, ?_, ?_⟩
      · rw [initBytes?, hi]
      · dsimp only [List.length, decodeFixedChunks, List.take, List.drop, List.map]
        rw [read, hd]
      · dsimp only [List.map, checkValUniformV2]
        rw [check, hc]
        rfl

private theorem load (m : MemoryState) (a : Allocation) (aid : Nat) (off : Nat)
    (find : findAllocation aid m.allocations = some a)
    (live : a.live = true) (bound : off + 2 ≤ a.bytes.length)
    (init : isSliceAllInit ((a.bytes.drop off).take 2) = true) :
    ∃ xs, initBytes? ((a.bytes.drop off).take 2) = some xs ∧ xs.length = 2 ∧
      loadIndirectV2 m pair ⟨aid, off⟩ = .ok (some (arr xs)) ∧
      checkValV2 (arr xs) pair = true := by
  let ⟨xs, hi, hl, hd, hc⟩ := chunks _ init
  have len := list_drop_take_len off 2 a.bytes bound
  rw [len] at hl hd
  refine ⟨xs, hi, hl, ?_, ?_⟩
  · have h := readBytes_ok_of_alloc (m := m) (place := ⟨aid, off⟩) (size := 2)
      find live (nat_ble_true bound) (isAligned_zero a off)
    unfold loadIndirectV2
    rw [show layoutOfTyV2 pair = some ⟨2, 0⟩ from rfl]
    dsimp only
    rw [h]
    dsimp only
    let bs := (a.bytes.drop off).take 2
    change (if !Nat.beq bs.length 2 then Except.error FaultKind.unsupported
      else match decodeFixedChunks 1 (decodeValV2 .little byteTy) 2 bs with
        | .error k => .error k
        | .ok none => .ok none
        | .ok (some vs) => .ok (some (Val.array vs))) = _
    unfold bs
    rw [len, ite_bool_false (show (!Nat.beq 2 2) = false from rfl), hd]
  · have mapLen : ∀ ys : List UInt8, (ys.map byteValue).length = ys.length := by
      intro ys
      induction ys with
      | nil => rfl
      | cons _ _ ih => exact congrArg Nat.succ ih
    change (Nat.beq (xs.map byteValue).length 2 &&
      checkValUniformV2 (fun v => checkValV2 v byteTy) (xs.map byteValue)) = true
    rw [hc, mapLen, hl]
    rfl

abbrev ok (xs : List UInt8) : Val := .adtVal 0 (.tuple [arr xs])
noncomputable abbrev conversion (m : MemoryState) (p : PtrVal) (n : UInt64) :=
  execCoreCallOpWithMemOutcome m (.arrayTryFromSlice byteTy 2)
    [(.ref .shared bytes, .slicePtr p n)] ty_4

private theorem precheck {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hr : refValidInMem m .shared bytes (.slicePtr p n) = .ok ()) :
    sliceChunkPrecheckV2 m byteTy 2 p n = .ok 1 := by
  change (match refValidInMem m .shared bytes (.slicePtr p n) with
    | .error k => Except.error k | .ok () => .ok 1) = _
  rw [hr]

private theorem conversion_guard :
    (!byteTy.beq byteTy || !byteTy.beq (.int .i8 false) || !Nat.beq 2 2 ||
      !isTryFromSliceErrorTyV2 ty_0 || !isSupportedV2DataTy pair) = false := rfl

private theorem good_length {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hr : refValidInMem m .shared bytes (.slicePtr p n) = .ok ())
    (hn : Nat.beq n.toNat 2 = true)
    {aid : Nat} (hp : p.allocId = some aid) {xs : List UInt8}
    (hl : loadIndirectV2 m pair ⟨aid, p.offsetBytes.toNat⟩ = .ok (some (arr xs)))
    (hc : checkValV2 (arr xs) pair = true) :
    conversion m p n = .ok (ok xs) m := by
  change execSliceToArrayCall m (.arrayTryFromSlice byteTy 2)
    [(.ref .shared bytes, .slicePtr p n)] ty_4 = _
  dsimp only [execSliceToArrayCall, ty_4, ty_3, ty_2, bytes]
  rw [ite_bool_false conversion_guard, precheck hr]
  dsimp only
  rw [hn, ite_bool_false (show (!true) = false from rfl), hp]
  dsimp only
  rw [hl]
  dsimp only
  rw [hc]
  rfl

private theorem unwrap (m : MemoryState) {xs : List UInt8}
    (hc : checkValV2 (arr xs) pair = true) :
    execCoreCallOpWithMemOutcome m (.resultUnwrap pair ty_0) [(ty_4, ok xs)] pair =
      .ok (arr xs) m := by
  have refs : refsValidInMemArray m byteTy (xs.map byteValue) = true := by
    clear hc
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      dsimp only [List.map, refsValidInMemArray]
      rw [ih]
      rfl
  have hv : refsValidInMem m pair (arr xs) = true := refs
  change (if !checkValV2 (arr xs) pair || !refsValidInMem m pair (arr xs)
    then CoreCallOutcome.fault .undefined else .ok (arr xs) m) = _
  rw [hc, hv]
  rfl

-- The unsigned cast from u16 to usize preserves the decoded value.
private theorem little_bound (xs : List UInt8) :
    littleEndian xs < Nat.pow 256 xs.length := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons x xs ih =>
    have byte : x.toNat < 256 := x.toBitVec.toFin.isLt
    have grow : Nat.pow 256 (xs.length + 1) = Nat.pow 256 xs.length * 256 :=
      Nat.pow_succ 256 xs.length
    change x.toNat + 256 * littleEndian xs < Nat.pow 256 (xs.length + 1)
    rw [grow, Nat.mul_comm _ 256, Nat.add_comm]
    apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left byte _)
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ ih

private theorem header_bound {xs : List UInt8} (width : xs.length = 2) :
    littleEndian xs < Nat.pow 2 16 := by
  have h := little_bound xs
  rw [width] at h
  exact h

abbrev count16 (xs : List UInt8) : Val :=
  .scalar ⟨.i16, false, BitVec.ofNat 128 (littleEndian xs)⟩

private theorem array_values (xs : List UInt8) :
    byteArrayVals? (xs.map byteValue) = some xs ∧ (xs.map byteValue).length = xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    have bound := u8_toNat_lt x
    have toNat := bv_toNat_ofNat_of_lt (Nat.lt_trans bound
      (show Nat.pow 2 8 < Nat.pow 2 128 from by decide))
    have small : (BitVec.ofNat 128 x.toNat).toNat < Anneal.MirWp.intWidthModulus .i8 := by
      rw [toNat]
      exact bound
    have wf : ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩ = true := by
      unfold ScalarVal.wf
      dsimp only
      rw [Anneal.MirWp.truncateBits_of_toNat_lt small]
      exact beq_self_eq_true _
    have value : UInt8.ofNat x.toNat = x := u8_eq_of_toNat_eq (u8_toNat_ofNat_of_lt bound)
    refine ⟨?_, congrArg Nat.succ ih.2⟩
    change (if true && true && ScalarVal.wf ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩ then
      match byteArrayVals? (xs.map byteValue) with
      | some bs => some (UInt8.ofNat (BitVec.ofNat 128 x.toNat).toNat :: bs)
      | none => none
      else none) = some (x :: xs)
    rw [wf, ih.1, toNat, value]
    rfl

private theorem decode_le (xs : List UInt8) : natOfLeBytes xs = littleEndian xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [natOfLeBytes, ih]
    rfl

private theorem exec_header {xs : List UInt8} (width : xs.length = 2) :
    execIntFromBytes .little .i16 false
      [(.array (.int .i8 false) 2, .array (xs.map byteValue))] (.int .i16 false) =
      .ok (count16 xs) := by
  have values := array_values xs
  have bound := header_bound width
  have toNat := bv_toNat_ofNat_of_lt (Nat.lt_trans bound
    (show Nat.pow 2 16 < Nat.pow 2 128 from by decide))
  have small : (BitVec.ofNat 128 (littleEndian xs)).toNat <
      Anneal.MirWp.intWidthModulus .i16 := by rw [toNat]; exact bound
  dsimp only [execIntFromBytes]
  rw [values.1, values.2, width]
  dsimp only [decodeUInt]
  rw [decode_le, Anneal.MirWp.truncateBits_of_toNat_lt small]
  rfl

private theorem decode (m : MemoryState) {xs : List UInt8} (hl : xs.length = 2) :
    execCoreCallOpWithMemOutcome m (.intFromLeBytes .i16 false)
      [(pair, arr xs)] (.int .i16 false) = .ok (count16 xs) m := by
  change (match execIntFromBytes .little .i16 false
      [(.array (.int .i8 false) 2, .array (xs.map byteValue))] (.int .i16 false) with
    | .ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  rw [exec_header hl]

abbrev page (id : Option AllocId) (off len : UInt64) : Val :=
  .slicePtr ⟨id, off, .isize⟩ len

abbrev count16Ty : MirTy := .int .i16 false

private theorem count16_valid {xs : List UInt8} (len : xs.length = 2) :
    checkValV2 (count16 xs) count16Ty = true := by
  have h := header_bound len
  have small := bv_toNat_ofNat_of_lt (Nat.lt_trans h
    (show Nat.pow 2 16 < Nat.pow 2 128 from by decide))
  apply checkVal_scalar_of_toNat_lt
  rw [small]
  exact h


abbrev usizeTy : MirTy := .int .isize false
abbrev opt : MirTy := .option usizeTy
abbrev count (xs : List UInt8) : Val :=
  .scalar ⟨.isize, false, BitVec.ofNat 128 (littleEndian xs)⟩

private theorem widen {xs : List UInt8} (len : xs.length = 2) :
    evalIntToIntCast (count16 xs) usizeTy = .ok (count xs) ∧
    checkValV2 (count xs) usizeTy = true := by
  have h := header_bound len
  have hc : littleEndian xs < intWidthModulus .isize :=
    Nat.lt_trans h (show Nat.pow 2 16 < Nat.pow 2 64 from by decide)
  have small := bv_toNat_ofNat_of_lt (Nat.lt_trans h
    (show Nat.pow 2 16 < Nat.pow 2 128 from by decide))
  refine ⟨?_, ?_⟩
  · unfold count16 usizeTy
    rw [evalIntToIntCast_unsigned, small]
    rw [show Nat.mod (littleEndian xs) (intWidthModulus .i16) = littleEndian xs from Nat.mod_eq_of_lt
      (show littleEndian xs < intWidthModulus .i16 from h),
      show Nat.mod (littleEndian xs) (intWidthModulus .isize) = littleEndian xs from Nat.mod_eq_of_lt hc]
  · apply checkVal_scalar_of_toNat_lt
    rw [small]
    exact hc

noncomputable abbrev subslice (m : MemoryState) (p : PtrVal) (n : UInt64) :=
  execCoreCallOpWithMemOutcome m (.sliceIndexRange .shared byteTy)
    [(.ref .shared bytes, .slicePtr p n), (.range usizeTy, .range 2 4)] (.ref .shared bytes)

private theorem sharedBytes :
    (!(isSizedNoRefV2Ty byteTy || isSharedRecord byteTy &&
      Mutability.beq .shared .shared && Mutability.beq .shared .shared)) =
        false := rfl

private theorem short {m : MemoryState} {p : PtrVal} {n : UInt64}
    (hr : refValidInMem m .shared bytes (.slicePtr p n) = .ok ())
    (h : Nat.ble 4 n.toNat = false) :
    subslice m p n = .panicked := by
  change execSliceSubsliceOutcome m .shared .shared byteTy p n 2 4 = _
  unfold execSliceSubsliceOutcome
  rw [ite_bool_false sharedBytes,
    ite_bool_false (show (Mutability.beq .shared .shared && Mutability.beq .shared .mut) =
      false from rfl), hr]
  dsimp only
  rw [h]
  rfl

-- Derive the shifted shared reference and its exact initialized bytes
-- from entry validity. In particular its offset cannot wrap.
private theorem header {cm : CallerMemory} {id : Option AllocId} {off n : UInt64}
    (hc : validCallerMemory cm = true)
    (hr : refValidInMem (entryMemoryWithCaller cm) .shared bytes (page id off n) = .ok ())
    (h : Nat.ble 4 n.toNat = true) :
    ∃ aid a xs,
      id = some aid ∧ findAllocation aid cm.allocations = some a ∧
      initBytes? ((a.bytes.drop (off.toNat + 2)).take 2) = some xs ∧
      xs.length = 2 ∧ checkValV2 (arr xs) pair = true ∧
      let p := PtrVal.mk id (UInt64.ofNat (off.toNat + 2)) .isize
      let m := entryMemoryWithCaller cm
      subslice m ⟨id, off, .isize⟩ n = .ok (.slicePtr p 2) m ∧
      refValidInMem m .shared bytes (.slicePtr p 2) = .ok () ∧
      conversion m p 2 = .ok (ok xs) m := by
  have hlen : 4 ≤ n.toNat := Nat.le_of_ble_eq_true h
  have hs := sliceCheck_of_refValidInMem hr
  let ⟨_, _, empty, backed⟩ := sliceFromRawPartsCheck_u8_inv hs
  cases id with
  | none =>
    have zero := (empty rfl).2
    rw [zero] at hlen
    cases hlen
  | some aid =>
    let ⟨a, find, live, bound, _⟩ := backed aid rfl
    have step : 2 ≤ n.toNat := Nat.le_trans (show 2 ≤ 4 from by decide) hlen
    have small : off.toNat + 2 < Nat.pow 2 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left step _) bound)
        (entryMemoryWithCaller_bytes_lt cm hc find)
    have shift := ptrAddInMem_u8_of_sliceCheck 2 hs step
    have sub := sliceFromRawPartsCheck_u8_to_subslice 2 2 (fun h => h) hs hlen small
    let ⟨b, fb, _, subbound, _, init⟩ := (sliceFromRawPartsCheck_u8_inv sub).2.2.2 aid rfl
    rw [find] at fb
    cases fb
    let p := PtrVal.mk (some aid) (UInt64.ofNat (off.toNat + 2)) .isize
    have valid : refValidInMem (entryMemoryWithCaller cm) .shared bytes (.slicePtr p 2) =
        .ok () := refValidInMem_of_sliceCheck sub
    let ⟨xs, hi, len, read, check⟩ := load _ a aid p.offsetBytes.toNat find live subbound init
    have value : p.offsetBytes.toNat = off.toNat + 2 := toNat_uint64_ofNat_lt small
    rw [value] at hi
    refine ⟨aid, a, xs, rfl, find, hi, len, check, ?_, valid,
      good_length valid rfl rfl read check⟩
    change execSliceSubsliceOutcome _ .shared .shared byteTy ⟨some aid, off, .isize⟩ n 2 4 = _
    unfold execSliceSubsliceOutcome
    rw [ite_bool_false sharedBytes,
      ite_bool_false (show (Mutability.beq .shared .shared && Mutability.beq .shared .mut) =
        false from rfl)]
    unfold page at hr
    rw [hr]
    dsimp only
    rw [h, ite_bool_false (show (!Nat.ble 2 4 || !true) = false from rfl),
      show layoutOfTyV2 byteTy = some ⟨1, 0⟩ from rfl]
    dsimp only
    rw [shift]
    rfl

private theorem cast {bl : List MirTy} {l l' : List LocalSlot} {m : MemoryState}
    {xs : List UInt8} {i : Operand}
    (h : evalOperandToSlotV2 bl l m i = .ok (count16Ty, some (count16 xs), l', m))
    (hw : evalIntToIntCast (count16 xs) usizeTy = .ok (count xs)) :
    evalRvalueV2 bl l m usizeTy (.cast .intToInt i usizeTy) = .ok (count xs, l', m) := by
  unfold evalRvalueV2
  dsimp only
  rw [h]
  change (match evalIntToIntCast (count16 xs) usizeTy with
    | .ok res => Except.ok (res, l', m) | .error k => .error k) = _
  rw [hw]

private theorem aggregate {bl : List MirTy} {l l' : List LocalSlot} {m : MemoryState}
    {args : List Operand} {p k v c : Val}
    (h : evalArgOperandsV2 bl l m args =
      .ok ([(.ref .shared bytes, p), (opt, k), (opt, v), (usizeTy, c)], l', m))
    (hc : checkValV2 (.tuple [p, k, v, c]) ty_1 = true) :
    evalRvalueV2 bl l m ty_1 (.aggregateStruct ty_1 args) = .ok (.tuple [p, k, v, c], l', m) := by
  unfold evalRvalueV2
  dsimp only [ty_1]
  rw [h]
  change (if !checkValV2 (.tuple [p, k, v, c]) ty_1 then
    Except.error FaultKind.unsupported else .ok (Val.tuple [p, k, v, c], l', m)) = _
  rw [hc]
  rfl

private theorem width_shape {v : Val} (h : checkValV2 v opt = true) :
    ∃ w : Option ScalarVal, v = .optionVal (w.map Val.scalar) := by
  cases checkValV2_option_iff.mp h with
  | inl e => exact ⟨none,e⟩
  | inr e =>
    let ⟨_, ev, valid⟩ := e
    let ⟨s, eq, _⟩ := checkValV2_isize_scalar valid
    rw [eq] at ev
    exact ⟨some s, ev⟩

private theorem result_refs {cm : CallerMemory} {aid : AllocId} {off n : UInt64}
    {k v : Val} {xs : List UInt8}
    (hr : refValidInMem (entryMemoryWithCaller cm) .shared bytes (page (some aid) off n) = .ok ())
    (hk : checkValV2 k opt = true) (hv : checkValV2 v opt = true) :
    let ret := Val.tuple [page (some aid) off n, k, v, count xs]
    refsStayInCallerMem cm ty_1 ret = true ∧
    refsValidInMem (entryMemoryWithCaller cm) ty_1 ret = true ∧
    spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm) ty_1 ret) = true := by
  let ⟨x, ex⟩ := width_shape hk
  let ⟨y, ey⟩ := width_shape hv
  subst k v
  have valid := refsValidInMem_of_refValid hr
  have stay := refsStayInCallerMem_of_refValid hr
  refine ⟨?_, ?_, ?_⟩
  · cases x <;> cases y <;> exact stay
  · have h : (refsValidInMem (entryMemoryWithCaller cm) (.ref .shared bytes)
        (page (some aid) off n) && true) = true := by rw [valid]; rfl
    cases x <;> cases y <;> exact h
  · cases x <;> cases y <;> rfl

private theorem admitted : BodyStaticAdmittedV2 program body_0 = true := by
  unfold BodyStaticAdmittedV2
  decide

local macro "step_stmt" : tactic =>
  `(tactic| (refine runsV2_step (evalStepV2_stmt_callers rfl rfl rfl rfl) ?_;
             try dsimp only))

-- With debug assertions off, the initial switch selects block 5.
-- Block 6 bounds-checks page[2..4] before any conversion or unwrap.
private theorem run {cm : CallerMemory} {id : Option AllocId} {off n : UInt64}
    {k v : Val} {post : TerminalOut → Prop}
    (hc : validCallerMemory cm = true)
    (hr : refValidInMem (entryMemoryWithCaller cm) .shared bytes (page id off n) = .ok ())
    (hk : checkValV2 k opt = true) (hv : checkValV2 v opt = true)
    (early : Nat.ble 4 n.toNat = false → post (.aborted cm))
    (late : Nat.ble 4 n.toNat = true → ∀ aid a xs, id = some aid → findAllocation aid cm.allocations = some a →
      initBytes? ((a.bytes.drop (off.toNat + 2)).take 2) = some xs →
      post (.returned ⟨.tuple [page id off n, k, v, count xs], cm⟩)) :
    RunsV2 (entryProgForBody program 0) post
      (enter root 0 body_0 cm (entryMemoryWithCaller cm) [page id off n, k, v]) := by
  step_stmt
  step_stmt
  step_stmt
  refine runsV2_step rfl ?_
  step_stmt
  refine runsV2_step rfl ?_
  step_stmt
  step_stmt
  step_stmt
  step_stmt
  step_stmt
  step_stmt
  step_stmt
  step_stmt
  step_stmt
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hr) rfl) ?_
  step_stmt
  step_stmt
  cases len : Nat.ble 4 n.toNat with
  | false =>
    refine runsV2_done (evalStepV2_coreCall_panicked rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (by intro h; cases h) (short hr len) rfl rfl rfl) ?_
    rw [extractCallerMemory_entry cm hc]
    exact early len
  | true =>
    let ⟨aid, a, xs, hid, find, read, two, check, sub, valid, conv⟩ := header hc hr len
    subst id
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl sub rfl) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl valid) rfl) ?_
    step_stmt
    step_stmt
    have hok : checkValV2 (ok xs) ty_4 = true := by
      change (checkValV2 (arr xs) pair && true) = true
      rw [check]
      rfl
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      conv (writePlaceV2_immediate_ok hok rfl rfl)) ?_
    step_stmt
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (unwrap _ check) (writePlaceV2_immediate_ok check rfl rfl)) ?_
    step_stmt
    refine runsV2_step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
      (decode _ two) (writePlaceV2_immediate_ok (count16_valid two) rfl rfl)) ?_
    step_stmt
    let ⟨castOk, wide⟩ := widen two
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl (cast rfl castOk)
      (writePlaceDestV2_immediate_ok wide rfl rfl)) ?_
    step_stmt
    step_stmt
    step_stmt
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hr) rfl) ?_
    step_stmt
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hk rfl rfl)) ?_
    step_stmt
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok hv rfl rfl)) ?_
    step_stmt
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl rfl
      (writePlaceDestV2_immediate_ok wide rfl rfl)) ?_
    have hret : checkValV2 (.tuple [page (some aid) off n, k, v, count xs]) ty_1 = true := by
      change (true && (checkValV2 k opt && (checkValV2 v opt &&
        (checkValV2 (count xs) usizeTy && true)))) = true
      rw [hk, hv, wide]
      rfl
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl (aggregate rfl hret)
      (writePlaceDestV2_immediate_ok hret rfl rfl)) ?_
    step_stmt
    step_stmt
    step_stmt
    step_stmt
    step_stmt
    let ⟨stay, safely, disjoint⟩ := result_refs (xs := xs) hr hk hv
    exact runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl rfl rfl rfl
      rfl stay safely disjoint) (late len aid a xs rfl find read)

private theorem establishes : Establishes program 0 body_0 Spec.model := by
  refine ⟨rfl, admitted, ?_⟩
  intro q valid
  have hi := PlainEntry.init (p := program) (id := 0) (fun _ => rfl) valid
  let ⟨hc, ha, hr, _, _⟩ := valid
  have params : (body_0.locals.drop 1).take body_0.argumentCount =
      [.ref .shared bytes, opt, opt] := rfl
  rw [params] at ha hr
  let ⟨u, rest, args, hu, tail⟩ := checkArgsMatchV2_cons_iff.mp ha
  let ⟨k, v, eq, hk, hv⟩ := checkArgsMatchV2_pair_inv tail
  let ⟨⟨id, off, w⟩, n, ptr, width⟩ := checkValV2_slice_u8_inv hu
  change w = .isize at width
  subst w
  rw [eq, ptr] at args
  change q.args = [page id off n, k, v] at args
  rw [args] at hr hi
  change (refsValidInMem (entryMemoryWithCaller q.callerMem) (.ref .shared bytes)
    (page id off n) && (refsValidInMem (entryMemoryWithCaller q.callerMem) opt k &&
      (refsValidInMem (entryMemoryWithCaller q.callerMem) opt v && true))) = true at hr
  have ref := bool_and_left hr
  change (match refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared bytes (page id off n) with
    | .ok () => true | .error _ => false) = true at ref
  have pageOk : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared bytes (page id off n) = .ok () := by
    cases e : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared bytes (page id off n) with
    | error _ => rw [e] at ref; cases ref
    | ok _ => rfl
  have shortResult : Nat.ble 4 n.toNat = false →
      Spec.model q = some (.aborted q.callerMem) := by
    intro len
    unfold Spec.model
    rw [args]
    dsimp only [page]
    rw [len]
    rfl
  have longResult : Nat.ble 4 n.toNat = true → ∀ aid a xs,
      id = some aid → findAllocation aid q.callerMem.allocations = some a →
      initBytes? ((a.bytes.drop (off.toNat + 2)).take 2) = some xs →
      Spec.model q = some (.returned ⟨.tuple [page id off n, k, v, count xs], q.callerMem⟩) := by
    intro len aid a xs hid find read
    unfold Spec.model
    rw [args]
    dsimp only [page]
    rw [len, hid]
    dsimp only [Bind.bind, Option.bind]
    rw [find]
    dsimp only [Option.bind]
    rw [read]
    rfl
  have total : ∃ out, Spec.model q = some out := by
    cases len : Nat.ble 4 n.toNat with
    | false => exact ⟨_, shortResult len⟩
    | true =>
      let ⟨aid, a, xs, hid, find, read, _⟩ := header hc pageOk len
      exact ⟨_, longResult len aid a xs hid find read⟩
  let ⟨out, model⟩ := total
  have runs : RunsV2 (entryProgForBody program 0) (fun o => o = out)
      (enter root 0 body_0 q.callerMem (entryMemoryWithCaller q.callerMem)
        [page id off n, k, v]) := by
    refine run hc pageOk hk hv ?_ ?_
    · intro len
      exact Option.some.inj ((shortResult len).symm.trans model)
    · intro len aid a xs hid find read
      exact Option.some.inj ((longResult len aid a xs hid find read).symm.trans model)
  let ⟨_, result⟩ := execProgV2_of_runsV2 hi runs
  let ⟨hw, hb, hn, hp⟩ := spec_and_behaviorV2_of_exec_eq result
  exact ⟨hw, out, model, hb, hn, hp _ rfl⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact establishes.safe
    | succ i => cases h
  · exact ⟨body_0, rfl, rfl, fun q hv => (establishes.2.2 q hv).2⟩

open Anneal.Redb

private theorem initialized_parts {bs : List AllocByte} {raw : Bytes}
    (h : initBytes? bs = some raw) (n : Nat) :
    initBytes? (bs.take n) = some (raw.take n) ∧
    initBytes? (bs.drop n) = some (raw.drop n) := by
  induction n generalizing bs raw with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    cases bs with
    | nil => cases h; exact ⟨rfl, rfl⟩
    | cons b bs =>
      cases b with
      | uninit => cases h
      | init x _ =>
        rw [initBytes?] at h
        cases tail : initBytes? bs with
        | none => rw [tail] at h; cases h
        | some rest =>
          rw [tail] at h
          cases h
          let ⟨take, drop⟩ := ih tail
          refine ⟨?_, drop⟩
          dsimp only [List.take]
          rw [initBytes?, take]

private theorem take_length {α : Type} (xs : List α) (n : Nat) : (xs.take n).length ≤ n := by
  induction n generalizing xs with
  | zero => exact Nat.le_refl _
  | succ _ ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons _ xs => exact Nat.succ_le_succ (ih xs)

private theorem decoded_header {a : Allocation} {off n : UInt64} {raw : Bytes}
    {fmt : Layout} {rows : List Entry}
    (data : initBytes? ((a.bytes.drop off.toNat).take n.toNat) = some raw)
    (decoded : decodePage fmt raw = some (.leaf rows)) :
    Nat.ble 4 n.toNat = true ∧
    ∃ xs, initBytes? ((a.bytes.drop (off.toNat + 2)).take 2) = some xs ∧
      littleEndian xs = rows.length := by
  have number := leaf_count decoded
  unfold readWord at number
  split at number
  · rename_i bound
    have length := LeBytesBridge.initBytes?_length data
    have lim : raw.length ≤ n.toNat := Nat.le_trans (Nat.le_of_eq length) (take_length _ _)
    have enough : 2 + 2 ≤ n.toNat := Nat.le_trans bound lim
    have sub := (initialized_parts (initialized_parts data 2).2 2).1
    rw [Anneal.MirWp.V2Memory.Internal.list_take_drop,
      Anneal.MirWp.V2Memory.Internal.list_take_take_le _ _ _
        (show 2 ≤ n.toNat - 2 from Nat.le_sub_of_add_le enough),
      Anneal.MirWp.V2Memory.Internal.list_drop_drop] at sub
    exact ⟨nat_ble_true enough, _, sub, Option.some.inj number⟩
  · cases number

/-- For a decoded leaf, the release constructor caches the exact number
of decoded rows, including when either width is variable. -/
theorem decoded_constructor {q : Query} {aid : AllocId} {off n : UInt64} {k v : Val}
    {a : Allocation} {raw : Bytes} {fmt : Layout} {rows : List Entry}
    (valid : ValidEntryArgsV2 body_0 q)
    (args : q.args = [page (some aid) off n, k, v])
    (find : findAllocation aid q.callerMem.allocations = some a)
    (data : initBytes? ((a.bytes.drop off.toNat).take n.toNat) = some raw)
    (decoded : decodePage fmt raw = some (.leaf rows)) :
    let out := TerminalOut.returned ⟨.tuple [page (some aid) off n, k, v,
      .scalar ⟨.isize, false, BitVec.ofNat 128 rows.length⟩], q.callerMem⟩
    BehaviorV2 (entryProgForBody program 0) q out ∧
    ¬ DivergesV2 (entryProgForBody program 0) q ∧
    SatisfiesPostV2 (entryProgForBody program 0) q (fun o => o = out) := by
  have checked : ProgramVerifiedV2 program Spec.specs := verify.2
  have spec : Spec.specs.property program := checked.2.2.2.2.2.2
  let ⟨b, body, _, run⟩ := spec
  change some body_0 = some b at body
  have eq := Option.some.inj body
  subst b
  let ⟨out, result, exactRun⟩ := run q valid
  let ⟨length, xs, header, count⟩ := decoded_header data decoded
  unfold Spec.model at result
  rw [args] at result
  dsimp only [page] at result
  rw [length] at result
  dsimp only [Bind.bind, Option.bind] at result
  rw [find] at result
  dsimp only [Option.bind] at result
  rw [header] at result
  change some (TerminalOut.returned ⟨.tuple [page (some aid) off n, k, v,
    .scalar ⟨.isize, false, BitVec.ofNat 128 (littleEndian xs)⟩], q.callerMem⟩) =
      some out at result
  rw [count] at result
  cases result
  exact exactRun

end Proof

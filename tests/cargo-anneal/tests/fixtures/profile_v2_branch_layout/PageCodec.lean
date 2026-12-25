-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Captured
import Decode
import Anneal.MirSymExec.V2.Program.Conversion
import Anneal.MirWp.LeBytesBridge
import Anneal.MirSymExec.V2.Program.Contract
import Anneal.MirSymExec.V2.Program.Checked
import Anneal.MirSymExec.V2.Program.Arguments
import Anneal.MirSymExec.V2.Program.Tags
import Anneal.MirWp

/-!
# Page numbers in captured MIR

The writer masks and combines three fields. The reader discards the
reserved bits and clears index bits for higher orders. First check both
functions on every well-typed input, including words that cannot name
an allocated page. Then compose the two calls on valid page numbers.
-/

namespace PageCodec
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.MirSymExec.V2.ProgramExec
open Anneal.InitLemmas
open Captured
open Spec
open Anneal.NatBitwise

abbrev u32 := unsigned .i32
abbrev u64 := unsigned .i64
abbrev u8 := unsigned .i8
abbrev pageVal (r i o : BitVec 128) : Val := .tuple [u32 r, u32 i, u8 o]

private theorem widen {w : IntWidth} {x : BitVec 128} {m : MemoryState}
    (hx : x.toNat < intWidthModulus w) (ok : intFromPairAdmitted w false
      .i64 false = true) (large : intWidthModulus w ≤ intWidthModulus .i64) :
    execCoreCallOpWithMemOutcome m (.intFrom w false .i64 false)
      [(.int w false, unsigned w x)] (.int .i64 false) = .ok (u64 x) m := by
  have eq : IntWidth.beq w w = true := by cases w <;> rfl
  have h64 := Nat.lt_of_lt_of_le hx large
  have e₁ : Nat.mod x.toNat (intWidthModulus w) = x.toNat := Nat.mod_eq_of_lt hx
  have e₂ : Nat.mod x.toNat (intWidthModulus .i64) = x.toNat :=
    Nat.mod_eq_of_lt h64
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntFrom, unsigned]
  rw [ok, eq, evalIntToIntCast_unsigned, e₁, e₂,
    show BitVec.ofNat 128 x.toNat = x from
      bitVec_eq_of_toNat_eq (bv_toNat_ofNat_of_lt (bv_toNat_lt x))]
  rfl

private theorem mask {x y : BitVec 128}
    (hx : x.toNat < intWidthModulus .i64)
    (hy : y.toNat < intWidthModulus .i64) :
    evalBinOp .bitAnd (u64 x) (u64 y) =
      .ok (scalarResult .i64 (Nat.land x.toNat y.toNat)) := by
  have h := evalBinOp_bitAnd_eq .i64 false x y hx hy
  rw [truncateBits_i64_ofNat] at h
  exact h

private theorem combine {x y : BitVec 128}
    (hx : x.toNat < intWidthModulus .i64)
    (hy : y.toNat < intWidthModulus .i64) :
    evalBinOp .bitOr (u64 x) (u64 y) =
      .ok (scalarResult .i64 (Nat.lor x.toNat y.toNat)) := by
  have h := evalBinOp_bitOr_eq .i64 false x y hx hy
  rw [truncateBits_i64_ofNat] at h
  exact h

-- Keep each shift amount as a separate, closed proof goal. A wrong
-- literal should fail here, before normalizing the final symbolic array.
private theorem shift {x y : BitVec 128} (k : Nat)
    (hx : x.toNat < intWidthModulus .i64)
    (hk : k < intWidthHalfModulus .i32) (count : y.toNat = k) :
    evalBinOp .shl (u64 x) (.scalar ⟨.i32, true, y⟩) =
      .ok (scalarResult .i64 (Nat.shiftLeft x.toNat (y.toNat % 64))) :=
  evalBinOp_shl_unsigned_signed_rhs_eq .i64 .i32 hx
    (Nat.lt_of_le_of_lt (Nat.le_of_eq count) hk)

private def bytes (bs : List UInt8) : List Val :=
  bs.map (fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)

private theorem toBytes {x : BitVec 128} {m : MemoryState}
    (hx : x.toNat < intWidthModulus .i64) :
    execCoreCallOpWithMemOutcome m (.intToLeBytes .i64 false)
      [(.int .i64 false, u64 x)] (.array (.int .i8 false) 8) =
      .ok (.array (bytes (leBytesOfNat 8 x.toNat))) m := by
  have hw : (ScalarVal.mk .i64 false x).wf = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_of_toNat_lt hx, beq_self_eq_true]
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntToBytes, u64, unsigned]
  rw [hw]
  rfl

private theorem wellTyped (bs : List UInt8) :
    checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) (bytes bs) =
      true := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    have h : x.toNat < intWidthModulus .i8 := x.toBitVec.isLt
    have ok : (BitVec.ofNat 128 x.toNat).toNat < intWidthModulus .i8 :=
      Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
    change (checkValV2 (u8 (BitVec.ofNat 128 x.toNat)) (.int .i8 false) &&
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) (bytes xs)) =
        true
    rw [unsigned_ok ok, ih]
    rfl

private theorem array_ok (n : Nat) :
    checkValV2 (.array (bytes (leBytesOfNat 8 n))) (.array (.int .i8 false) 8)
      = true := by
  change (Nat.beq 8 8 &&
    checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) _) = true
  rw [wellTyped]
  rfl

noncomputable abbrev bits64 (n : Nat) :=
  Anneal.MirSymExec.V2.ProgramExec.pack .i64 n

private theorem masked (x k : Nat)
    (small : Nat.pow 2 k ≤ intWidthModulus .i64) :
    (bits64 (Nat.land (Nat.pow 2 k - 1) x)).toNat =
      Nat.mod x (Nat.pow 2 k) := by
  rw [land_comm, land_two_pow_sub_one_eq_mod]
  exact pack_small (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
    small)

-- The shifted field is disjoint from all the low bits. The reserved
-- positions between the region and order remain zero.
private theorem disjoint {x k : Nat} (low : x < Nat.pow 2 k) (y : Nat) :
    Nat.lor x (Nat.shiftLeft y k) = x + Nat.pow 2 k * y := by
  have h : Nat.land x (Nat.shiftLeft y k) = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, testBit_shiftLeft, zero_testBit]
    cases Nat.lt_or_ge i k with
    | inl lt =>
      rw [decide_eq_false (Nat.not_le_of_gt lt), Bool.false_and, Bool.and_false]
    | inr ge =>
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) ge
      rw [testBit_eq_false_of_lt (Nat.lt_of_lt_of_le low bound), Bool.false_and]
  have hs := lor_add_land x (Nat.shiftLeft y k)
  rw [h, Nat.add_zero] at hs
  rw [hs]
  exact congrArg (x + ·) ((Nat.shiftLeft_eq y k).trans (Nat.mul_comm _ _))

private theorem appendBits {x y k m : Nat} (a : x < Nat.pow 2 k) (b : y < m)
    (fits : Nat.pow 2 k * m ≤ intWidthModulus .i64) :
    (bits64 (Nat.lor x (bits64 (Nat.shiftLeft y k)).toNat)).toNat =
      x + Nat.pow 2 k * y ∧ x + Nat.pow 2 k * y < Nat.pow 2 k * m := by
  have h := Nat.add_lt_add_left a (Nat.pow 2 k * y)
  rw [Nat.add_comm (Nat.pow 2 k * y) x, ← Nat.mul_succ] at h
  have bound := Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ b)
  have total := Nat.lt_of_lt_of_le bound fits
  have part : Nat.shiftLeft y k < intWidthModulus .i64 := by
    rw [show Nat.shiftLeft y k = Nat.pow 2 k * y from
      (Nat.shiftLeft_eq y k).trans (Nat.mul_comm _ _)]
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) total
  rw [pack_small part, disjoint a]
  exact ⟨pack_small total, bound⟩

noncomputable def masked20 (n : Nat) :=
  (bits64 (Nat.land 1048575 n)).toNat

noncomputable def packedIndex (r i o : Nat) :=
  let region := bits64 (Nat.shiftLeft (masked20 r) 20)
  let lo := bits64 (Nat.lor (masked20 i) region.toNat)
  let order := bits64 (Nat.shiftLeft (bits64 (Nat.land 31 o)).toNat 59)
  (bits64 (Nat.lor lo.toNat order.toNat)).toNat

theorem fields (r i o : Nat) :
    packedIndex r i o =
      i % 1048576 + 1048576 * (r % 1048576) +
        576460752303423488 * (o % 32) := by
  have low : i % 1048576 < Nat.pow 2 20 := Nat.mod_lt _ (by decide)
  have region := Nat.mod_lt r (by decide : 0 < 1048576)
  have order := Nat.mod_lt o (by decide : 0 < 32)
  have first := appendBits low region (by decide)
  have last := appendBits (k := 59) (Nat.lt_of_lt_of_le first.2 (by decide))
    order (by decide)
  have m20 (x : Nat) : masked20 x = x % 1048576 :=
    masked x 20 (by decide)
  have m5 : (bits64 (Nat.land 31 o)).toNat = o % 32 :=
    masked o 5 (by decide)
  unfold packedIndex
  dsimp only
  rw [m20, m20, m5]
  exact (congrArg (fun n => (bits64 (Nat.lor n
    (bits64 (Nat.shiftLeft (o % 32) 59)).toNat)).toNat) first.1).trans last.1

theorem write_page (cm : CallerMemory) (hc : validCallerMemory cm = true)
    (r i o : BitVec 128) (hr : r.toNat < intWidthModulus .i32)
    (hi : i.toNat < intWidthModulus .i32)
    (ho : o.toNat < intWidthModulus .i8) :
    RunsV2 (entryProgForBody program 2)
      (fun out => out = .returned ⟨.array
        (bytes (leBytesOfNat 8 (packedIndex r.toNat i.toNat o.toNat))), cm⟩)
      (enter root 2 body_2 cm (entryMemoryWithCaller cm)
        [pageVal r i o]) := by
  apply run_sound (fuel := 86)
  have h32 : intWidthModulus .i32 ≤ intWidthModulus .i64 := by decide
  have h8 : intWidthModulus .i8 ≤ intWidthModulus .i64 := by decide
  have hi' := Nat.lt_of_lt_of_le hi h32
  have hr' := Nat.lt_of_lt_of_le hr h32
  have ho' := Nat.lt_of_lt_of_le ho h8
  refine ⟨unsigned_ok hi, widen hi rfl h32, unsigned_ok hi',
    mask (by decide) hi', scalar_ok _ _, unsigned_ok hr,
    widen hr rfl h32, unsigned_ok hr', mask (by decide) hr',
    scalar_ok _ _, ?_⟩
  refine ⟨rfl, rfl, rfl, shift 20 (fits_pack _ _) (by decide) ?_, ?_⟩
  rfl
  refine ⟨scalar_ok _ _, combine (fits_pack _ _) (fits_pack _ _), scalar_ok _ _,
    unsigned_ok ho, widen ho rfl h8, unsigned_ok ho',
    mask (by decide) ho', scalar_ok _ _, ?_⟩
  refine ⟨rfl, rfl, rfl, shift 59 (fits_pack _ _) (by decide) ?_, ?_⟩
  rfl
  refine ⟨scalar_ok _ _, combine (fits_pack _ _) (fits_pack _ _), scalar_ok _ _,
    scalar_ok _ _, ?_⟩
  refine ⟨toBytes (fits_pack _ _), array_ok _, ?_⟩
  exact congrArg (fun m => TerminalOut.returned ⟨.array
    (bytes (leBytesOfNat 8 (packedIndex r.toNat i.toNat o.toNat))), m⟩)
    (extractReturnMemoryV2_entry_eq _ hc)

private theorem sameBytes (w n : Nat) :
    bytes (leBytesOfNat w n) = (little w n).map byteVal := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    change u8 (BitVec.ofNat 128 (Nat.mod (Nat.mod n 256) 256)) ::
        bytes (leBytesOfNat w (Nat.div n 256)) =
      u8 (BitVec.ofNat 128 (Nat.mod n 256)) ::
        (little w (Nat.div n 256)).map byteVal
    have eq : Nat.mod (Nat.mod n 256) 256 = Nat.mod n 256 :=
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    rw [eq, ih]

theorem writer : Establishes program 2 body_2 encodeNumber := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q valid
  have args := valid.2.1
  change checkArgsMatchV2 q.args [.struct_ _
    [.int .i32 false, .int .i32 false, .int .i8 false]] = true at args
  let ⟨_, _, first, ok, last⟩ := checkArgsMatchV2_cons_iff.mp args
  let ⟨_, eq, hs⟩ := checkValV2_struct_iff.mp ok
  let ⟨_, _, a, ha, ta⟩ := checkValV2List_cons_iff.mp hs
  let ⟨_, _, b, hb, tb⟩ := checkValV2List_cons_iff.mp ta
  let ⟨_, _, c, hc, tc⟩ := checkValV2List_cons_iff.mp tb
  let ⟨r, re, hr⟩ := unsigned_inv ha
  let ⟨i, ie, hi⟩ := unsigned_inv hb
  let ⟨o, oe, ho⟩ := unsigned_inv hc
  have he : q.args = [pageVal r i o] := by
    rw [first, eq, a, b, c, re, ie, oe, checkArgsMatchV2_nil_iff.mp last,
      checkValV2List_nil_iff.mp tc]
  have run := write_page q.callerMem valid.1 r i o hr hi ho
  rw [fields, sameBytes] at run
  unfold encodeNumber
  rw [he]
  exact ⟨_, rfl, run⟩

private theorem bytes_ok (vs : List Val) (ok : checkValUniformV2
    (fun v => checkValV2 v (.int .i8 false)) vs = true) :
    byteArrayVals? vs = some (vs.map byteHint) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    let ⟨head, tail⟩ := Bool.and_eq_true_iff.mp ok
    let ⟨x, eq, fit⟩ := unsigned_inv head
    have hw : (ScalarVal.mk .i8 false x).wf = true := by
      dsimp only [ScalarVal.wf]
      rw [truncateBits_of_toNat_lt fit, beq_self_eq_true]
    subst v
    unfold unsigned
    rw [byteArrayVals?, hw, ih tail]
    rfl

private theorem fromBytes {m : MemoryState} {vs : List Val}
    (ok : checkValV2 (.array vs) (.array (.int .i8 false) 8) = true) :
    execCoreCallOpWithMemOutcome m (.intFromLeBytes .i64 false)
      [(.array (.int .i8 false) 8, .array vs)] (.int .i64 false) =
      .ok (scalarResult .i64 (natOfLeBytes (vs.map byteHint))) m := by
  let ⟨len, all⟩ := Bool.and_eq_true_iff.mp
    (show (Nat.beq vs.length IntWidth.i64.byteSize &&
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) vs) = true
      from ok)
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntFromBytes]
  rw [len, bytes_ok vs all]
  dsimp only [decodeUInt]
  rw [truncateBits_i64_ofNat]
  rfl

private theorem fitsTrunc (w : IntWidth) (x : BitVec 128) :
    (truncateBits w x).toNat < intWidthModulus w := by
  rw [toNat_truncateBits]
  exact Nat.mod_lt _ (intWidth_modulus_pos w)

private theorem shiftSmall {x : Nat} (h : x < intWidthModulus .i64) (k : Nat) :
    Nat.shiftRight x k < intWidthModulus .i64 := by
  rw [show Nat.shiftRight x k = x / 2 ^ k from Nat.shiftRight_eq_div_pow x k]
  exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h

private theorem shrConstant {x y : BitVec 128}
    (hx : x.toNat < intWidthModulus .i64)
    (hy : y.toNat < intWidthHalfModulus .i32) :
    evalBinOp .shr (u64 x) (.scalar ⟨.i32, true, y⟩) =
      .ok (scalarResult .i64 (Nat.shiftRight x.toNat (y.toNat % 64))) := by
  unfold scalarResult
  rw [Nat.mod_eq_of_lt (shiftSmall hx _)]
  exact evalBinOp_shr_unsigned_signed_rhs_eq .i64 .i32 hx hy

private theorem shrByte {x y : BitVec 128}
    (hx : x.toNat < intWidthModulus .i64) (hy : y.toNat < intWidthModulus .i8) :
    evalBinOp .shr (u64 x) (u8 y) =
      .ok (scalarResult .i64 (Nat.shiftRight x.toNat (y.toNat % 64))) := by
  unfold scalarResult
  rw [Nat.mod_eq_of_lt (shiftSmall hx _)]
  exact evalBinOp_shr_unsigned_eq .i64 .i8 hx hy

private theorem unwrap {b : Body} {m : MemoryState} {l : AdtEnumLayout}
    {ts : List MirTy} {err : MirTy} {n : Nat}
    (shape : adtResultShapeV2 (.int .i32 false) err ts = true)
    (data : isSupportedV2DataTy err = true) :
    coreOutcome b m (.resultUnwrap (.int .i32 false) err)
      [(.adtEnum l ts, .adtVal 0 (.tuple [scalarResult .i32 n]))]
      (.int .i32 false) = .ok (scalarResult .i32 n) m := by
  change execCoreContractOpOutcome m (.resultUnwrap (.int .i32 false) err)
    [(.adtEnum l ts, .adtVal 0 (.tuple [scalarResult .i32 n]))]
    (.int .i32 false) = _
  dsimp only [execCoreContractOpOutcome]
  rw [shape, data]
  change (if (!checkValV2 (scalarResult .i32 n) (.int .i32 false) ||
    !true) = true then CoreCallOutcome.fault .undefined
    else .ok (scalarResult .i32 n) m) = _
  rw [scalar_ok]
  rfl

noncomputable abbrev narrow (w : IntWidth) (x : BitVec 128) :=
  truncateBits w (BitVec.ofNat 128 (truncateBits .i64 x).toNat)

noncomputable def orderField (n : Nat) :=
  narrow .i8 (bits64 (Nat.shiftRight (bits64 n).toNat 59))

noncomputable def indexField (n : Nat) :=
  let right := (orderField n).toNat % 64
  let bits := (bits64 (Nat.shiftRight 1048575 right)).toNat
  (bits64 (Nat.land (bits64 n).toNat bits)).toNat

noncomputable def regionField (n : Nat) :=
  let shifted := bits64 (Nat.shiftRight (bits64 n).toNat 20)
  narrow .i32 (bits64 (Nat.land shifted.toNat 1048575))

noncomputable def output (n : Nat) :=
  pageVal (regionField n)
    (Anneal.MirSymExec.V2.ProgramExec.pack .i32 (indexField n)) (orderField n)

private theorem byte_bits (v : Val) : (byteHint v).toBitVec = inputByte v := by
  cases v <;> rfl

private theorem fromArray (vs : List Val) : natOfLeBytes (vs.map byteHint) =
    readNat vs.length (vs.map inputByte) := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, List.length_cons, natOfLeBytes, ih,
      readNat, ← byte_bits]
    rfl

private theorem rawBound {vs : List Val} (ok :
    checkValV2 (.array vs) (.array (.int .i8 false) 8) = true) :
    vs.length = 8 ∧ natOfLeBytes (vs.map byteHint) < intWidthModulus .i64 := by
  have hn : vs.length = 8 := (nat_beq_iff _ _).mp (Bool.and_eq_true_iff.mp
    (show (Nat.beq vs.length 8 &&
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) vs) = true
      from ok)).1
  have h := LeBytesBridge.natOfLeBytes_lt (vs.map byteHint)
  rw [List.length_map, hn] at h
  exact ⟨hn, h⟩

private theorem narrowed {n : Nat} {w : IntWidth} (h : n < intWidthModulus .i64)
    (small : n < intWidthModulus w) :
    narrow w (bits64 n) = BitVec.ofNat 128 n := by
  unfold narrow
  rw [truncateBits_of_toNat_lt (fits_pack _ _), pack_small h,
    truncateBits_of_toNat_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) small)]

private theorem orderFits {n : Nat} (h : n < intWidthModulus .i64) :
    orderField n = BitVec.ofNat 128 (n / 576460752303423488) ∧
    (orderField n).toNat = n / 576460752303423488 ∧
    (orderField n).toNat < 32 := by
  have small : n / 576460752303423488 < 32 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 576460752303423488)).mpr h
  have pos : Nat.shiftRight n 59 = n / 576460752303423488 :=
    Nat.shiftRight_eq_div_pow n 59
  unfold orderField
  rw [pack_small h, pos, narrowed (Nat.lt_trans small (by decide))
    (Nat.lt_trans small (by decide)), bv_toNat_ofNat_of_lt
      (Nat.lt_trans small (by decide))]
  exact ⟨rfl, rfl, small⟩

private theorem rightMask (k : Nat) :
    Nat.shiftRight 1048575 k = Nat.pow 2 (20 - k) - 1 := by
  apply eq_of_testBit_eq
  intro i
  rw [testBit_shiftRight, testBit_two_pow_sub_one]
  have h := testBit_two_pow_sub_one 20 (i + k)
  rw [show Nat.testBit 1048575 (i + k) = decide (i + k < 20) from h]
  cases Nat.lt_or_ge (i + k) 20 with
  | inl a =>
    rw [decide_eq_true a, decide_eq_true (Nat.lt_sub_iff_add_lt.mpr a)]
  | inr a =>
    rw [decide_eq_false (Nat.not_lt_of_ge a),
      decide_eq_false (fun e => Nat.not_lt_of_ge a
        (Nat.lt_sub_iff_add_lt.mp e))]

private theorem indexFits {n : Nat} (h : n < intWidthModulus .i64) :
    indexField n = n % (2 ^ (20 - n / 576460752303423488)) ∧
    indexField n < intWidthModulus .i32 := by
  let k := 20 - n / 576460752303423488
  have a := (orderFits h).2
  have bound : Nat.pow 2 k ≤ 1048576 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _)
  have small : Nat.mod n (Nat.pow 2 k) < intWidthModulus .i32 :=
    Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
      bound) (by decide)
  have cut : Nat.shiftRight 1048575 (n / 576460752303423488) <
      intWidthModulus .i64 := shiftSmall (by decide) _
  unfold indexField
  dsimp only
  rw [pack_small h, Nat.mod_eq_of_lt (Nat.lt_trans a.2 (by decide)), a.1,
    pack_small cut, rightMask, land_two_pow_sub_one_eq_mod,
    pack_small (Nat.lt_trans small (by decide))]
  exact ⟨rfl, small⟩

private theorem regionFits {n : Nat} (h : n < intWidthModulus .i64) :
    regionField n = BitVec.ofNat 128 (n / 1048576 % 1048576) := by
  have maskEq (m : Nat) : Nat.land m 1048575 = m % 1048576 :=
    land_two_pow_sub_one_eq_mod m 20
  have cut : Nat.shiftRight n 20 = n / 1048576 := Nat.shiftRight_eq_div_pow n 20
  have small := Nat.mod_lt (n / 1048576) (by decide : 0 < 1048576)
  unfold regionField
  dsimp only
  rw [pack_small h, pack_small (shiftSmall h _), cut, maskEq]
  exact narrowed (Nat.lt_trans small (by decide))
    (Nat.lt_trans small (by decide))

theorem readFields {vs : List Val}
    (ok : checkValV2 (.array vs) (.array (.int .i8 false) 8) = true) :
    output (natOfLeBytes (vs.map byteHint)) =
      Spec.pageVal (readNumber (vs.map inputByte)) := by
  let ⟨size, h⟩ := rawBound ok
  have val := fromArray vs
  rw [size] at val
  have eq := indexFits h
  unfold output Anneal.MirSymExec.V2.ProgramExec.pack readNumber
  rw [regionFits h, (orderFits h).1, Nat.mod_eq_of_lt eq.2, eq.1, val]
  rfl

-- After the checked conversion, only the original word, the page order
-- and the converted index matter. The four intermediate slots below are
-- never read again. Keep the split here to bound the proof of each run.
private theorem finishRead (cm : CallerMemory)
    (hc : validCallerMemory cm = true)
    (vs : List Val) (n : Nat) (a b c d : Option Val) :
    RunsV2 (entryProgForBody program 3)
      (fun out => out = .returned ⟨output n, cm⟩)
      (stackStateV2 [callFrameV2 3 5 0 [
        .immediate none, .immediate (some (.array vs)),
        .immediate (some (scalarResult .i64 n)), .dead,
        .immediate (some (u8 (orderField n))), .dead, .dead,
        .immediate a, .immediate b,
        .immediate (some (scalarResult .i32 (indexField n))), .immediate c,
        .dead, .dead, .dead, .dead, .immediate d,
        .dead, .dead, .dead, .dead, .immediate none, .immediate none,
        .dead, .dead, .dead] none none] cm (entryMemoryWithCaller cm)) := by
  apply run_sound (fuel := 30)
  refine ⟨scalar_ok _ _, rfl, rfl, rfl,
    shrConstant (fits_pack _ _) (by decide), scalar_ok _ _,
    mask (fits_pack _ _) (by decide), scalar_ok _ _,
    unsigned_ok (fitsTrunc _ _), unsigned_ok (fitsTrunc _ _),
    scalar_ok _ _, unsigned_ok (fitsTrunc _ _), ?_, ?_, ?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨unsigned_ok (fitsTrunc _ _),
      Bool.and_eq_true_iff.mpr ⟨scalar_ok _ _, Bool.and_eq_true_iff.mpr
        ⟨unsigned_ok (fitsTrunc _ _), rfl⟩⟩⟩
  · exact Bool.and_eq_true_iff.mpr ⟨unsigned_ok (fitsTrunc _ _),
      Bool.and_eq_true_iff.mpr ⟨scalar_ok _ _, Bool.and_eq_true_iff.mpr
        ⟨unsigned_ok (fitsTrunc _ _), rfl⟩⟩⟩
  exact congrArg (fun m => TerminalOut.returned
    ⟨output n, m⟩)
    (extractReturnMemoryV2_entry_eq _ hc)

theorem run_read (cm : CallerMemory) (hc : validCallerMemory cm = true)
    (vs : List Val)
    (ok : checkValV2 (.array vs) (.array (.int .i8 false) 8) = true) :
    RunsV2 (entryProgForBody program 3)
      (fun out => out = .returned ⟨output (natOfLeBytes (vs.map byteHint)), cm⟩)
      (enter root 3 body_3 cm (entryMemoryWithCaller cm) [.array vs]) := by
  apply segment_sound (stop := fun _ => false) (fuel := 34)
  refine ⟨ok, fromBytes ok, scalar_ok _ _, scalar_ok _ _, rfl, rfl, rfl,
    shrConstant (fits_pack _ _) (by decide), scalar_ok _ _,
    unsigned_ok (fitsTrunc _ _), scalar_ok _ _,
    unsigned_ok (fitsTrunc _ _), lt_unsigned (fitsTrunc _ _) (by decide),
    rfl, ?_⟩
  apply splitPath
  · intro short
    refine ⟨shrByte (by decide) (fitsTrunc _ _), scalar_ok _ _,
      mask (fits_pack _ _) (fits_pack _ _), scalar_ok _ _, ?_⟩
    apply splitPath
    · intro small
      refine ⟨try_unsigned (fits_pack _ _) rfl rfl rfl small, ?_,
        unwrap rfl rfl, scalar_ok _ _, ?_⟩
      · exact Bool.and_eq_true_iff.mpr ⟨scalar_ok _ _, rfl⟩
      exact finishRead cm hc vs (natOfLeBytes (vs.map byteHint)) _ _ _ _
    · intro large
      exact False.elim (of_decide_eq_false large
        (indexFits (rawBound ok).2).2)
  · intro long
    have fits := Nat.lt_trans (orderFits (rawBound ok).2).2.2
      (by decide : 32 < 64)
    exact False.elim (Bool.false_ne_true (long.symm.trans
      (show (decide ((orderField (natOfLeBytes (vs.map byteHint))).toNat < 64)
          == true) = true by rw [decide_eq_true fits]; rfl)))

private theorem array_inv {v : Val}
    (ok : checkValV2 v (.array (.int .i8 false) 8) = true) :
    ∃ vs, v = .array vs := by
  cases v with
  | array vs => exact ⟨vs, rfl⟩
  | optionVal a => cases a <;> cases ok
  | boxPtr _ a => cases a <;> cases ok
  | _ => cases ok

theorem reader : Establishes program 3 body_3 decodeNumber := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q valid
  have args : checkArgsMatchV2 q.args [.array (.int .i8 false) 8] = true :=
    valid.2.1
  let ⟨v, _, first, ok, last⟩ := checkArgsMatchV2_cons_iff.mp args
  let ⟨vs, eq⟩ := array_inv ok
  subst v
  have run := run_read q.callerMem valid.1 vs ok
  rw [readFields ok] at run
  unfold decodeNumber
  rw [first, checkArgsMatchV2_nil_iff.mp last]
  exact ⟨_, rfl, run⟩

private theorem natural {n bound : Nat} (h : n < bound) (b : bound ≤ 2 ^ 128) :
    (BitVec.ofNat 128 n).toNat = n := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h b)

private theorem encodeValid {p : Page} (hp : p.valid) (cm : CallerMemory) :
    checkValV2 (Spec.pageVal p)
      (.tuple [.int .i32 false, .int .i32 false, .int .i8 false]) = true ∧
    encodeNumber ⟨[Spec.pageVal p], cm⟩ =
      some (.returned ⟨arrayVal p.encode, cm⟩) := by
  have hi : p.index < 1048576 := Nat.lt_of_succ_le
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))
      hp.2.2)
  have ho : p.order < 32 := Nat.lt_of_le_of_lt hp.2.1 (by decide)
  have hr := hp.1
  have a := natural hr (by decide)
  have b := natural hi (by decide)
  have d := natural ho (by decide)
  constructor
  · exact Bool.and_eq_true_iff.mpr ⟨unsigned_ok
      (Nat.lt_of_le_of_lt (Nat.le_of_eq a) (Nat.lt_trans hr (by decide))),
      Bool.and_eq_true_iff.mpr ⟨unsigned_ok
        (Nat.lt_of_le_of_lt (Nat.le_of_eq b) (Nat.lt_trans hi (by decide))),
        Bool.and_eq_true_iff.mpr ⟨unsigned_ok
          (Nat.lt_of_le_of_lt (Nat.le_of_eq d) (Nat.lt_trans ho (by decide))),
          rfl⟩⟩⟩
  · dsimp only [encodeNumber, Spec.pageVal]
    rw [a, b, d, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt ho]

private theorem byte_roundtrip (xs : Bytes) : (xs.map byteVal).map inputByte =
    xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.map_cons, ih]
    have h : inputByte (byteVal x) = x := by
      change BitVec.ofNat 8 (BitVec.ofNat 128 x.toNat).toNat = x
      rw [natural x.isLt (by decide)]
      exact bitVec_eq_of_toNat_eq (Nat.mod_eq_of_lt x.isLt)
    rw [h]

theorem codec : CodecLaw program 2 3 := by
  intro p hp cm hc
  let ⟨typed, encoded⟩ := encodeValid hp cm
  have w : ValidEntryArgsV2 body_2 ⟨[Spec.pageVal p], cm⟩ :=
    ⟨hc, Bool.and_eq_true_iff.mpr ⟨typed, rfl⟩, rfl, rfl, rfl⟩
  have bytesTyped : checkValV2 (arrayVal p.encode)
      (.array (.int .i8 false) 8) = true := by
    unfold arrayVal Page.encode
    rw [← sameBytes]
    exact array_ok _
  have r : ValidEntryArgsV2 body_3 ⟨[arrayVal p.encode], cm⟩ :=
    ⟨hc, Bool.and_eq_true_iff.mpr ⟨bytesTyped, rfl⟩, rfl, rfl, rfl⟩
  have decoded : decodeNumber ⟨[arrayVal p.encode], cm⟩ =
      some (.returned ⟨Spec.pageVal p, cm⟩) := by
    have read := Decode.page hp []
    rw [List.append_nil] at read
    dsimp only [decodeNumber, arrayVal]
    rw [byte_roundtrip, read]
  constructor
  · let ⟨_, out, he, done⟩ := writer.2.2 _ w
    rw [encoded] at he
    cases he
    exact done
  · let ⟨_, out, he, done⟩ := reader.2.2 _ r
    rw [decoded] at he
    cases he
    exact done

end PageCodec

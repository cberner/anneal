-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EraseCalcStep
import GuardConvert
import GuardSigned
import LeafEraseProofs

namespace EraseCalc
open Trusted.MirAst Trusted.MirSemantics Spec EraseMir
open Anneal.MirWp TbTrace
open EditSigned (signed signed_ok)
open LeafSlice (putLive)

-- A nonnegative isize cannot equal MIN. The assertion before unary
-- negation tests this case even for a zero-length shift.
private theorem notMin {n : Nat} (small : n < 2 ^ 63) :
    evalBinOp .eq (signed (Int.ofNat n))
      (.scalar ⟨.isize, true, BitVec.ofNat 128 9223372036854775808⟩) =
      .ok (.bool false) := by
  unfold signed
  rw [(evalBinOp_cmp_eq .isize true _ _).1,
    EditSigned.decode (GuardSigned.ofNat_range small)]
  rfl

private theorem negate {n : Nat} (small : n < 2 ^ 63) :
    evalUnOp .neg (signed (Int.ofNat n)) = .ok (negative n) := by
  dsimp only [evalUnOp, signed]
  rw [EditSigned.decode (GuardSigned.ofNat_range small), truncateScalar_signed_eq]
  rfl

private theorem negRvalue {s s' : StateTb} {dst : Nat} {tys : List MirTy}
    {ls ls' : Slots} {ts ts' : TbTrace.Tags} {tm : TbTypeMeta}
    {vs : List VTableDesc} {op : Operand} {ty : MirTy} {v w : Val}
    (arg : evalPrimitiveOperandTb tys ls ts s op = .ok (v, ls', ts', s'))
    (ok : evalUnOp .neg v = .ok w) :
    evalRvalueTb tm (some dst) tys ls ts s ty (.unaryOp .neg op) vs =
      .ok (w, .none, ls', ts', s') := by
  dsimp only [evalRvalueTb]
  rw [arg]
  simp only [ok]

theorem sign (key : Bool) {x : Nat} (small : x < 2 ^ 63) :
    if key then Negated 23 54 51 x else Negated 33 68 65 x := by
  cases key
  all_goals
    intro s
    apply path
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (GuardConvert.toSigned _ _ small rfl rfl) rfl
      (EditSigned.result_ok (signed_ok _)) (putLive rfl rfl) ?_
    refine steps 1 rfl ?_
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (EditSigned.resultUnwrap _ _ (signed_ok _) rfl) rfl
      (signed_ok _) (putLive rfl rfl) ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedArith.scalarBinary rfl rfl (notMin small)) rfl (putLive rfl rfl) rfl ?_
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl (negRvalue rfl (negate small))
      (signed_ok _) (putLive rfl rfl) rfl ?_
    exact .reached ⟨rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

end EraseCalc

namespace EraseCalc
open Spec LeafErase

variable {c : Config} {n limit : Nat} {ds : List Removal} {page : Bytes}

theorem strideBound (width : Option Nat) : stride width ≤ 4 := by
  cases width
  · exact Nat.le_refl _
  · exact Nat.zero_le _

private theorem fitsWord {n : Nat} (small : n < 2 ^ 63) : n < 2 ^ 64 :=
  Nat.lt_trans small (by decide)

private theorem addresses (le : ds.length ≤ n) (size : n < 65536) :
    Tables c n ds.length := by
  let k := stride c.keyWidth
  let v := stride c.valueWidth
  have hk : k ≤ 4 := strideBound _
  have hv : v ≤ 4 := strideBound _
  have kn := Nat.mul_le_mul hk (Nat.le_of_lt size)
  have kn' := Nat.add_le_add_left kn 4
  have fit := Nat.lt_trans size (by decide : 65536 < 2 ^ 64)
  have m := Nat.lt_of_le_of_lt le fit
  have ks := Nat.lt_of_le_of_lt hk (by decide : 4 < 2 ^ 64)
  have vs := Nat.lt_of_le_of_lt hv (by decide : 4 < 2 ^ 64)
  have kv := Nat.add_le_add hk hv
  have widths := Nat.lt_of_le_of_lt kv (by decide : 4 + 4 < 2 ^ 64)
  refine ⟨subtractCountChecked fit m le, sumWidthsChecked ks vs widths,
    timesCountChecked widths m (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul kv (Nat.le_trans le (Nat.le_of_lt size))) (by decide)),
    fun _ => ⟨baseProductChecked ks fit (Nat.lt_of_le_of_lt kn (by decide)),
      valueBaseChecked (Nat.lt_of_le_of_lt kn (by decide))
        (Nat.lt_of_le_of_lt kn' (by decide))⟩, ?_⟩
  intro i hi
  have idx := Nat.lt_trans hi fit
  have atMost := Nat.le_of_lt (Nat.lt_trans hi size)
  have key := Nat.mul_le_mul hk atMost
  have value := Nat.mul_le_mul hv atMost
  have ptr := Nat.add_le_add_left key 4
  have val := Nat.add_le_add kn' value
  have valFit := Nat.lt_of_le_of_lt val (by decide : 4 + 4 * 65536 + 4 * 65536 < 2 ^ 64)
  have keyFit := Nat.lt_of_le_of_lt key (by decide : 4 * 65536 < 2 ^ 64)
  have ptrFit := Nat.lt_of_le_of_lt ptr (by decide : 4 + 4 * 65536 < 2 ^ 64)
  have valueFit := Nat.lt_of_le_of_lt value (by decide : 4 * 65536 < 2 ^ 64)
  exact ⟨fun _ => ⟨keyProductChecked ks idx keyFit,
    keyStartAtChecked keyFit ptrFit,
    keyStopAtChecked ptrFit ks (Nat.lt_of_le_of_lt (Nat.add_le_add ptr hk)
      (by decide))⟩,
    fun _ => ⟨valueProductChecked vs idx valueFit,
      valueStartAtChecked (Nat.lt_of_le_of_lt kn' (by decide)) valueFit valFit,
      valueStopAtChecked valFit vs (Nat.lt_of_le_of_lt (Nat.add_le_add val hv)
        (by decide))⟩⟩

private theorem firstFits {x y : Nat} (sum : x + y < 2 ^ 63) : x < 2 ^ 63 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right x y) sum

private theorem secondFits {x y : Nat} (sum : x + y < 2 ^ 63) : y < 2 ^ 63 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left y x) sum

private theorem shifts (safe : Safe false c n limit ds page)
    (small : page.length < 2 ^ 63) : Deltas c ds := by
  intro pre rest cut p k b v
  let ⟨keys, values, total⟩ := safe.prefix_bound cut
  have count := Nat.lt_of_le_of_lt total small
  have base : p + b < 2 ^ 63 := firstFits count
  have start : p + k < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left keys p) base
  have endPos : p + b + v < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left values (p + b)) count
  have ptr := fitsWord (firstFits base)
  exact ⟨fun _ => ⟨keyShiftChecked ptr (fitsWord (secondFits start))
      (fitsWord start), sign true start⟩,
    fun _ => ⟨valueFixedChecked ptr (fitsWord (secondFits base)) (fitsWord base),
      valueShiftChecked (fitsWord base) (fitsWord (secondFits endPos))
        (fitsWord endPos), sign false endPos⟩⟩

private theorem sums (safe : Safe false c n limit ds page)
    (small : page.length < 2 ^ 63) : Totals ds := by
  intro pre d rest cut k v
  let ⟨keys, values, total⟩ :=
    safe.prefix_bound (pre := pre ++ [d]) (post := rest)
      (by rw [List.append_assoc]; exact cut)
  have count := Nat.lt_of_le_of_lt total small
  rw [total_append, LeafErase.total, LeafErase.total, Nat.add_zero] at keys values
  have key : k + d.key.len < 2 ^ 63 :=
    Nat.lt_of_le_of_lt keys (secondFits (firstFits count))
  have value : v + d.value.len < 2 ^ 63 :=
    Nat.lt_of_le_of_lt values (secondFits count)
  have size := Nat.lt_of_le_of_lt safe.1
    (Nat.lt_trans safe.2.1 (by decide : 65536 < 2 ^ 64))
  rw [cut, List.length_append, List.length_cons] at size
  have fits : pre.length + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.succ_le_succ
      (Nat.zero_le _)) _) size
  have ks := fitsWord (firstFits key)
  have vs := fitsWord (firstFits value)
  have dk := fitsWord (secondFits key)
  have dv := fitsWord (secondFits value)
  exact ⟨collectKeyChecked ks dk (fitsWord key),
    collectValueChecked vs dv (fitsWord value), scanKeyChecked ks dk (fitsWord key),
    scanValueChecked vs dv (fitsWord value), scanIndexChecked
      (Nat.lt_trans (Nat.lt_succ_self _) fits) fits⟩

theorem check (safe : Safe false c n limit ds page)
    (small : page.length < 2 ^ 63) : Checks c n ds :=
  ⟨addresses safe.1 safe.2.1, sums safe small, shifts safe small⟩

end EraseCalc

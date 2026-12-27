-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageInputSpec
import PageInputProofs
import CountSpec
import ReadMir
import Anneal.MirSymExec.V2.Program.Option
import Anneal.MirWp.LeBytesBridge
import Init.Data.List.TakeDrop
import Init.Data.UInt.Lemmas

namespace CountReceiver
open Trusted.MirAst Trusted.MirSemantics Count Spec PageInput ReadMir
open Anneal.MirSymExec.V2.ProgramExec Anneal.MirWp.LeBytesBridge
open Anneal.InitLemmas Anneal.MirWp

private theorem sliceBytes (xs : Bytes) :
    RoundTrip (.ref .shared (.slice (.int .i8 false))) (view xs) ⟨16, 3⟩ := by
  let len := UInt64.ofNat xs.length
  let addr := (encodeUInt profileV2TargetEndian 8 0).map
    (fun b => AllocByte.init b (some 1))
  let size := (encodeUInt profileV2TargetEndian 8 len.toNat).map
    (fun b => AllocByte.init b none)
  refine ⟨rfl, rfl, addr ++ size, rfl, rfl, ?_⟩
  change Except.ok (some (Val.slicePtr base
    (UInt64.ofNat (decodeUInt profileV2TargetEndian
      (encodeUInt profileV2TargetEndian 8 len.toNat))))) =
        Except.ok (ε := FaultKind) (some (.slicePtr base len))
  rw [decodeUInt_encodeUInt, nat_mod_eq_of_lt len.toNat_lt, UInt64.ofNat_toNat]

-- The count is a usize in the receiver. Its eight little-endian bytes
-- decode to the same number in MIR and in the page specification.
private theorem countBytes (n : Nat) (h : n < 65536) :
    let ty := MirTy.int .isize false
    checkValV2 (word n) ty = true ∧
    ∃ bs, encodeValV2 profileV2TargetEndian ty (word n) = .ok bs ∧
      bs.length = 8 ∧
      decodeValV2 profileV2TargetEndian ty bs = .ok (some (word n)) ∧
      tbBytesHaveNoProv bs = true ∧
      ∃ raw, initBytes? bs = some raw ∧ raw.length = 8 ∧
        n = readNat 8 (raw.map UInt8.toBitVec) := by
  intro ty
  let raw := encodeUInt profileV2TargetEndian 8 n
  let bs := raw.map (fun b => AllocByte.init b none)
  have small : n < Nat.pow 2 (8 * 8) := Nat.lt_trans h (by decide)
  have eq : decodeUInt profileV2TargetEndian raw = n :=
    (decodeUInt_encodeUInt _ _ _).trans (Nat.mod_eq_of_lt small)
  have dec := decodeVal_int_of_initBytes? profileV2TargetEndian .isize false
    (bs := bs) rfl (initBytes?_map_init raw)
  rw [eq] at dec
  have ok : checkVal (word n) ty = true := dec.2
  refine ⟨ok, bs, ?_, rfl, dec.1, rfl, raw, rfl, rfl, eq.symm⟩
  change (if !checkValV2 (word n) ty then Except.error FaultKind.unsupported
    else if !checkVal (word n) ty then .error .unsupported
    else .ok ((encodeUInt profileV2TargetEndian 8
      (BitVec.ofNat 128 n).toNat).map (fun b => AllocByte.init b none))) = _
  rw [show checkValV2 (word n) ty = true from ok, ok,
    show (BitVec.ofNat 128 n).toNat = n from
      Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
  rfl

-- Field order in memory is key width, value width, slice, then count.
-- The encoder visits the slice first and fills the preceding gap afterward.
private theorem encodeRecord {s k v c : List AllocByte} {page kw vw count : Val}
    (ok : checkValV2 (.tuple [page, kw, vw, count]) ty_2 = true)
    (hs : encodeValV2 profileV2TargetEndian
      (.ref .shared (.slice (.int .i8 false))) page = .ok s)
    (hk : encodeValV2 profileV2TargetEndian
      (.option (.int .isize false)) kw = .ok k)
    (hv : encodeValV2 profileV2TargetEndian
      (.option (.int .isize false)) vw = .ok v)
    (hc : encodeValV2 profileV2TargetEndian (.int .isize false) count = .ok c)
    (ls : s.length = 16) (lk : k.length = 16) (lv : v.length = 16)
    (lc : c.length = 8) :
    encodeValV2 profileV2TargetEndian ty_2 (.tuple [page, kw, vw, count]) =
      .ok (k ++ v ++ s ++ c) := by
  let pad := fun n => List.replicate n AllocByte.uninit
  have ws : overwriteBytesAt (pad 56) 32 s =
      some (pad 32 ++ (s ++ pad 8)) :=
    putField (pad 32) (pad 16) (pad 8) s rfl ls
  have wk : overwriteBytesAt (pad 32 ++ (s ++ pad 8)) 0 k =
      some (k ++ (pad 16 ++ (s ++ pad 8))) :=
    putField [] (pad 16) (pad 16 ++ (s ++ pad 8)) k rfl lk
  have wv := putField k (pad 16) (s ++ pad 8) v lk lv
  have prefixLen : (k ++ v ++ s).length = 48 := by
    rw [List.length_append, List.length_append, ls, lk, lv]
  have wc : overwriteBytesAt (k ++ (v ++ (s ++ pad 8))) 48 c =
      some (k ++ v ++ s ++ c) := by
    have h := putField (k ++ v ++ s) (pad 8) [] c prefixLen lc
    simp only [List.append_nil, List.append_assoc] at h ⊢
    exact h
  change (if !checkValV2 (.tuple [page, kw, vw, count]) ty_2
    then Except.error FaultKind.unsupported
    else encodeStructFieldsV2 profileV2TargetEndian (pad 56) [32, 0, 16, 48]
      [.ref .shared (.slice (.int .i8 false)), .option (.int .isize false),
        .option (.int .isize false), .int .isize false]
      [page, kw, vw, count]) = _
  rw [ok, ite_bool_false (b := !true) rfl]
  simp only [encodeStructFieldsV2, hs, hk, hv, hc, ws, wk, wv, wc]

private theorem decodeRecord {s k v c : List AllocByte} {page kw vw count : Val}
    (hs : decodeValV2 profileV2TargetEndian
      (.ref .shared (.slice (.int .i8 false))) s = .ok (some page))
    (hk : decodeValV2 profileV2TargetEndian
      (.option (.int .isize false)) k = .ok (some kw))
    (hv : decodeValV2 profileV2TargetEndian
      (.option (.int .isize false)) v = .ok (some vw))
    (hc : decodeValV2 profileV2TargetEndian (.int .isize false) c =
      .ok (some count))
    (ls : s.length = 16) (lk : k.length = 16) (lv : v.length = 16)
    (lc : c.length = 8) :
    let bs := k ++ v ++ s ++ c
    bs.length = 56 ∧ (bs.drop 48).take 8 = c ∧
      (bs.drop 0).take 16 = k ∧ (bs.drop 16).take 16 = v ∧
      (bs.drop 32).take 16 = s ∧
      decodeValV2 profileV2TargetEndian ty_2 bs =
        .ok (some (.tuple [page, kw, vw, count])) := by
  intro bs
  have widthsLen : (k ++ v).length = 32 := by rw [List.length_append, lk, lv]
  have prefixLen : (k ++ v ++ s).length = 48 := by
    rw [List.length_append, widthsLen, ls]
  have len : bs.length = 56 := by
    unfold bs
    rw [List.length_append, prefixLen, lc]
  have atCount : (bs.drop 48).take 8 = c := by
    unfold bs
    rw [← prefixLen, List.drop_left, List.take_of_length_le (Nat.le_of_eq lc)]
  have atSlice : (bs.drop 32).take 16 = s := by
    unfold bs
    rw [List.append_assoc (k ++ v), ← widthsLen, List.drop_left,
      ← ls, List.take_left]
  have atKey : (bs.drop 0).take 16 = k := by
    unfold bs
    rw [List.drop_zero, List.append_assoc, List.append_assoc,
      ← lk, List.take_left]
  have atValue : (bs.drop 16).take 16 = v := by
    unfold bs
    rw [List.append_assoc, List.append_assoc, ← lk, List.drop_left, lk,
      ← lv, List.take_left]
  refine ⟨len, atCount, atKey, atValue, atSlice, ?_⟩
  change (if !Nat.beq bs.length 56 then Except.error FaultKind.unsupported
    else match decodeStructFieldsV2 profileV2TargetEndian bs [32, 0, 16, 48]
      [.ref .shared (.slice (.int .i8 false)), .option (.int .isize false),
        .option (.int .isize false), .int .isize false] with
      | .error k => .error k
      | .ok none => .ok none
      | .ok (some vs) => .ok (some (Val.tuple vs))) = _
  rw [len, ite_bool_false (b := !Nat.beq 56 56) rfl]
  simp only [decodeStructFieldsV2,
    show layoutOfTyV2 (.ref .shared (.slice (.int .i8 false))) =
      some ⟨16, 3⟩ from rfl,
    show layoutOfTyV2 (.option (.int .isize false)) = some ⟨16, 3⟩ from rfl,
    show layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ from rfl,
    atSlice, atKey, atValue, atCount, hs, hk, hv, hc]

private theorem validEntry {xs : Bytes} {bs : List AllocByte}
    {kw vw : Option Nat} {n : Nat} (small : xs.length < isizeMaxBytes)
    (len : bs.length = 56)
    (dec : decodeValV2 profileV2TargetEndian ty_2 bs =
      .ok (some (.tuple [view xs, width kw, width vw, word n]))) :
    ValidEntryArgsTb body_3 (receiver xs bs) := by
  let m := entryMemoryWithCaller (receiver xs bs).callerMem
  let a : Allocation := ⟨2, 3, .shared, bs, true⟩
  let val := Val.tuple [view xs, width kw, width vw, word n]
  have room : checkRefAllocTb m 2 0 56 (some 3) .shared = .ok a := by
    change (if !true || !Nat.ble 56 bs.length || !true then
      Except.error FaultKind.undefined else .ok a) = _
    rw [len]
    rfl
  have whole : decodeValV2 profileV2TargetEndian ty_2
      ((a.bytes.drop 0).take 56) = .ok (some val) := by
    change decodeValV2 profileV2TargetEndian ty_2 (bs.take 56) = _
    rw [List.take_of_length_le (Nat.le_of_eq len)]
    exact dec
  have outer : refsValidInMemTb m (.ref .shared ty_2) (.ptr ptr)
      (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = .ok () := by
    change (match checkRefAllocTb m 2 0 56 (some 3) .shared with
      | .error k => Except.error k
      | .ok a => tbDecodeOwnedValid m false [2] ty_2
          ((a.bytes.drop 0).take 56)) = .ok ()
    rw [room]
    dsimp only [tbDecodeOwnedValid]
    rw [whole]
    cases kw <;> cases vw <;> rfl
  have load : tbLoadRefPointee m ty_2 (.ptr ptr) = .ok (some val) := by
    change (match decodeValV2 profileV2TargetEndian ty_2
        ((a.bytes.drop 0).take 56) with
      | .ok (some dv) => Except.ok (some dv)
      | .ok none => .error FaultKind.undefined
      | .error k => .error k) = _
    rw [whole]
  -- The slice still points at allocation 1 after adding allocation 2.
  have slice : refValidInMemTb m .shared (.slice (.int .i8 false))
      (view xs) { isFreeze := true } none = .ok () :=
    (supply .shared small).2.1
  have nested : tbEntryNestedRefsValid m (.ref .shared ty_2) (.ptr ptr) =
      .ok () := by
    change (match tbLoadRefPointee m ty_2 (.ptr ptr) with
      | .error k => Except.error k
      | .ok none => .ok ()
      | .ok (some dv) => tbNestedRefsValidAt m 2 ty_2 dv) = _
    rw [load]
    dsimp only [val, tbNestedRefsValidAt, tbNestedRefsWalk,
      tbNestedRefsWalkList]
    rw [tbNestedRefsWalk, slice]
    cases kw <;> cases vw <;> rfl
  -- The receiver and its borrowed slice are different allocations.
  -- Both the ownership check and the access-span check see the slice.
  have bytes : readBytes m ⟨2, 0⟩ 56 3 = .ok bs := by
    change (if !true || !Nat.ble 56 bs.length || !true then
      Except.error FaultKind.undefined else .ok (bs.take 56)) = _
    rw [len, List.take_of_length_le (Nat.le_of_eq len)]
    rfl
  have stored : loadNonemptySlotV2 m ty_2 ⟨2, 0⟩ = .ok (some val) := by
    change (match readBytes m ⟨2, 0⟩ 56 3 with
      | .error k => Except.error k
      | .ok data => decodeValV2 profileV2TargetEndian ty_2 data) = _
    rw [bytes]
    exact dec
  let arg := MirTy.ref .shared ty_2
  let spans := [(false, 1, 0, (UInt64.ofNat xs.length).toNat)]
  have loans : tbOwnerBorrowSpans m arg (.ptr ptr) = .ok spans := by
    have shape : spans = [(false, 1, 0, (UInt64.ofNat xs.length).toNat * 1)] := by
      rw [Nat.mul_one]
    unfold tbOwnerBorrowSpans
    rw [load, shape]
    cases kw <;> cases vw <;> rfl
  have viewSpan : addByteViewSpanV2 m (arg, .ptr ptr) [] = spans := by
    change (match loadNonemptySlotV2 m ty_2 ⟨2, 0⟩ with
      | .ok (some v) =>
        match byteViewSliceV2 ty_2 v with
        | some (_, q, z) =>
          match q.allocId with
          | some id => [(false, id, q.offsetBytes.toNat, z.toNat)]
          | none => []
        | none => []
      | _ => []) = _
    rw [stored]
    rfl
  let forest : List OwnedRootV2 := [(false, some 2, []), (false, some 1, [])]
  have roots : ownedRootsV2 m arg (.ptr ptr) = some forest := by
    change some ((false, some 2, []) :: embeddedRootsV2
      (addByteViewSpanV2 m (arg, .ptr ptr) [])) = _
    rw [viewSpan]
    rfl
  have owned : ownedRootsWithVTablesV2 [] m arg (.ptr ptr) = some forest := roots
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · change (true && Nat.blt bs.length isizeMaxBytes && true &&
      allocIdsValid [2] (supplied .shared xs).allocations) = true
    rw [len]
    exact (supply .shared small).1
  · change entryRefsValidTb {} m 1 [.ref .shared ty_2] [.ptr ptr] [] = true
    unfold entryRefsValidTb tbRefsValidList
    dsimp only
    rw [outer, nested, tbOwnerBorrowSpanList, loans, ownedRootsListWithVTablesV2, owned]
    rfl
  · intro _
    change spansPairwiseDisjoint (tbEntryValueSpans {} m 1 [arg] [.ptr ptr] []) = true
    unfold tbEntryValueSpans
    dsimp only
    rw [loans]
    rfl
  · change ownedTreeOkV2 m [arg] [.ptr ptr] = true
    rw [ownedTreeOkV2, ownedRootsListV2, roots]
    rfl

-- Retain the field facts used by subsequent calls through the receiver.
structure Fields (xs : Bytes) (kw vw : Option Nat) (n : Nat)
    (bs : List AllocByte) : Prop where
  length : bs.length = 56
  decoded : decodeValV2 profileV2TargetEndian ty_2 bs =
    .ok (some (.tuple [view xs, width kw, width vw, word n]))
  key : encodeValV2 profileV2TargetEndian (.option (.int .isize false))
    (width kw) = .ok ((bs.drop 0).take 16)
  value : encodeValV2 profileV2TargetEndian (.option (.int .isize false))
    (width vw) = .ok ((bs.drop 16).take 16)
  data : decodeValV2 profileV2TargetEndian
    (.ref .shared (.slice (.int .i8 false))) ((bs.drop 32).take 16) =
      .ok (some (view xs))
  lengthClean : tbBytesHaveNoProv ((((bs.drop 32).take 16).drop 8).take 8) =
    true
  count : decodeValV2 profileV2TargetEndian (.int .isize false)
    ((bs.drop 48).take 8) = .ok (some (word n))

/-- Storing the constructor's tuple beside its backing page establishes
the entry and provenance conditions for `num_pairs` and preserves the count. -/
theorem materialize (xs : Bytes) (kw vw : Option Nat) (n : Nat)
    (small : xs.length < 9223372036854775808) (hk : fits kw) (hv : fits vw)
    (bound : n < 65536) :
    ∃ bs, encodeValV2 profileV2TargetEndian ty_2
      (.tuple [view xs, width kw, width vw, word n]) = .ok bs ∧
      let q := receiver xs bs
      Fields xs kw vw n bs ∧ ValidEntryArgsTb body_3 q ∧
        Clean q.callerMem ptr ∧
        Cached q.callerMem ptr n := by
  let ⟨s, es, ls, ds⟩ := (sliceBytes xs).2.2
  let ⟨k, ek, lk, dk⟩ :=
    (readable_int_option .isize false (kw.map word) (width_ok hk)).1.2.2
  let ⟨v, ev, lv, dv⟩ :=
    (readable_int_option .isize false (vw.map word) (width_ok hv)).1.2.2
  let ⟨ok, c, ec, lc, dc, clean, raw, init, size, num⟩ := countBytes n bound
  have typed : checkValV2 (.tuple [view xs, width kw, width vw, word n])
      ty_2 = true := by
    change (true && (checkValV2 (width kw) (.option (.int .isize false)) &&
      (checkValV2 (width vw) (.option (.int .isize false)) &&
        (checkValV2 (word n) (.int .isize false) && true)))) = true
    rw [width_ok hk, width_ok hv, ok]
    rfl
  let bs := k ++ v ++ s ++ c
  let ⟨len, atCount, atKey, atValue, atSlice, dec⟩ :=
    decodeRecord ds dk dv dc ls lk lv lc
  have record : Fields xs kw vw n bs :=
    ⟨len, dec, by rw [atKey]; exact ek, by rw [atValue]; exact ev,
      by rw [atSlice]; exact ds,
      by
        rw [atSlice]
        have eq : s =
            (encodeUInt profileV2TargetEndian 8 0).map
              (fun b => AllocByte.init b (some 1)) ++
            (encodeUInt profileV2TargetEndian 8 (UInt64.ofNat xs.length).toNat).map
              (fun b => AllocByte.init b none) :=
          Except.ok.inj es.symm
        rw [eq]
        rfl,
      by rw [atCount]; exact dc⟩
  refine ⟨bs, encodeRecord typed es ek ev ec ls lk lv lc,
    record, validEntry (kw := kw) (vw := vw) small len dec, ?_, ?_⟩
  · intro id a aid found
    cases aid
    change some (Allocation.mk 2 3 .shared bs true) = some a at found
    cases found
    change tbBytesHaveNoProv ((bs.drop 48).take 8) = true
    rw [atCount]
    exact clean
  · refine ⟨2, ⟨2, 3, .shared, bs, true⟩, raw, rfl, rfl, ?_, size, num⟩
    change initBytes? ((bs.drop 48).take 8) = some raw
    rw [atCount]
    exact init

end CountReceiver

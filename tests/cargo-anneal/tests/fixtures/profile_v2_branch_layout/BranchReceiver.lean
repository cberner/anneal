-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchRecord
import PageInputProofs
import SharedHeap
import Anneal.MirSymExec.V2.Program.Option
import Anneal.MirWp.LeBytesBridge
import Init.Data.List.TakeDrop
import Init.Data.UInt.Lemmas

namespace BranchReceiver
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open BranchMir BranchInput Spec PageInput
open Anneal.MirSymExec.V2.ProgramExec Anneal.MirWp.LeBytesBridge
open Anneal.InitLemmas Anneal.MirWp

private theorem wrapperBytes (page : Bytes) :
    ∃ ws, encodeValV2 profileV2TargetEndian ty_0 (.tuple [view page]) = .ok ws ∧
      ws.length = 16 ∧
      decodeValV2 profileV2TargetEndian ty_0 ws =
        .ok (some (.tuple [view page])) ∧
      decodeValV2 profileV2TargetEndian (.ref .shared (.slice (.int .i8 false)))
        ws = .ok (some (view page)) ∧
      tbBytesHaveNoProv ((ws.drop 8).take 8) = true := by
  let len := UInt64.ofNat page.length
  let addr := (encodeUInt profileV2TargetEndian 8 0).map
    (fun b => AllocByte.init b base.allocId)
  let size := (encodeUInt profileV2TargetEndian 8 len.toNat).map
    (fun b => AllocByte.init b none)
  have roundTrip : UInt64.ofNat (decodeUInt profileV2TargetEndian
      (encodeUInt profileV2TargetEndian 8 len.toNat)) = len := by
    rw [decodeUInt_encodeUInt, nat_mod_eq_of_lt len.toNat_lt,
      UInt64.ofNat_toNat]
  refine ⟨addr ++ size, rfl, rfl, ?_, ?_, rfl⟩
  · exact congrArg (fun l => Except.ok (some (Val.tuple [.slicePtr base l])))
      roundTrip
  · exact congrArg (fun l => Except.ok (some (Val.slicePtr base l))) roundTrip

private theorem countBytes (n : Nat) (bound : n < 65536) :
    let ty := MirTy.int .isize false
    checkValV2 (word n) ty = true ∧
    ∃ bs, encodeValV2 profileV2TargetEndian ty (word n) = .ok bs ∧
      bs.length = 8 ∧
      decodeValV2 profileV2TargetEndian ty bs = .ok (some (word n)) ∧
      tbBytesHaveNoProv bs = true := by
  intro ty
  have ok : checkValV2 (word n) ty = true :=
    unsigned_ok (w := .isize) (x := BitVec.ofNat 128 n)
      (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_trans bound (by decide)))
  let ⟨bs, enc, len, dec⟩ :=
    Anneal.MirSymExec.V2.decodeValV2_encodeValV2_int
      (sv := ⟨.isize, false, BitVec.ofNat 128 n⟩) ok
  refine ⟨ok, bs, enc, len, dec, ?_⟩
  change (if !checkValV2 (word n) ty then Except.error FaultKind.unsupported
    else if !checkVal (word n) ty then .error .unsupported
    else .ok ((encodeUInt profileV2TargetEndian 8
      (BitVec.ofNat 128 n).toNat).map (fun b => AllocByte.init b none))) =
        Except.ok bs at enc
  rw [ok, show checkVal (word n) ty = true from ok] at enc
  cases enc
  rfl

private def pointerBytes := List.replicate 8 (AllocByte.init 0 wrapper.allocId)

-- The struct encoder writes the pointer and count before the key width.
-- Their offsets leave the first sixteen bytes available for the option.
private theorem encodeRecord {w : Option Nat} {n : Nat} {k c : List AllocByte}
    (hw : fits w) (ok : checkValV2 (word n) (.int .isize false) = true)
    (ek : encodeValV2 profileV2TargetEndian (.option (.int .isize false))
      (width w) = .ok k)
    (ec : encodeValV2 profileV2TargetEndian (.int .isize false)
      (word n) = .ok c)
    (lk : k.length = 16) (lc : c.length = 8) :
    encodeValV2 profileV2TargetEndian ty_2 (record n w) =
      .ok (k ++ (pointerBytes ++ c)) := by
  let pad := fun n => List.replicate n AllocByte.uninit
  have typed : checkValV2 (record n w) ty_2 = true := by
    change (true && (checkValV2 (word n) (.int .isize false) &&
      (checkValV2 (width w) (.option (.int .isize false)) && true))) = true
    rw [ok, width_ok hw]
    rfl
  have putCount : overwriteBytesAt (pad 16 ++ (pointerBytes ++ pad 8)) 24 c =
      some (pad 16 ++ (pointerBytes ++ c)) := by
    unfold overwriteBytesAt
    rw [lc]
    change some ((pad 16 ++ pointerBytes) ++ c ++ []) = _
    rw [List.append_nil, List.append_assoc]
  have putKey : overwriteBytesAt (pad 16 ++ (pointerBytes ++ c)) 0 k =
      some (k ++ (pointerBytes ++ c)) := by
    unfold overwriteBytesAt
    rw [lk, List.length_append, List.length_append, lc]
    rfl
  change (if !checkValV2 (record n w) ty_2 then
      Except.error FaultKind.unsupported
    else encodeStructFieldsV2 profileV2TargetEndian
      (pad 16 ++ (pointerBytes ++ pad 8)) [24, 0]
      [.int .isize false, .option (.int .isize false)]
      [word n, width w]) = _
  rw [typed, ite_bool_false (b := !true) rfl]
  simp only [encodeStructFieldsV2, ec, ek, putCount, putKey]

private theorem store (page : Bytes) (w : Option Nat) (n : Nat)
    (hw : fits w) (bound : n < 65536) :
    ∃ ws bs, encodeValV2 profileV2TargetEndian ty_0 (.tuple [view page]) =
        .ok ws ∧
      encodeValV2 profileV2TargetEndian ty_2 (record n w) = .ok bs ∧
      Fields page w n ws bs := by
  let ⟨ws, ew, lw, dw, slice, cleanLen⟩ := wrapperBytes page
  let ⟨k, ek, lk, dk⟩ :=
    (readable_int_option .isize false (w.map word) (width_ok hw)).1.2.2
  let ⟨ok, c, ec, lc, dc, clean⟩ := countBytes n bound
  let bs := k ++ (pointerBytes ++ c)
  have keyLen : k.length = 16 := lk
  have len : bs.length = 32 := by
    unfold bs
    rw [List.length_append, List.length_append, keyLen, lc]
    rfl
  have atKey : (bs.drop 0).take 16 = k := by
    unfold bs
    rw [List.drop_zero, ← keyLen, List.take_left]
  have atPtr : (bs.drop 16).take 8 = pointerBytes := by
    unfold bs
    rw [← keyLen, List.drop_left]
    rfl
  have atCount : (bs.drop 24).take 8 = c := by
    have size : (k ++ pointerBytes).length = 24 := by
      rw [List.length_append, keyLen]
      rfl
    unfold bs
    rw [← List.append_assoc, ← size, List.drop_left,
      List.take_of_length_le (Nat.le_of_eq lc)]
  refine ⟨ws, bs, ew, encodeRecord hw ok ek ec lk lc, lw, len, dw, ?_,
    slice, cleanLen, by rw [atPtr]; rfl, by rw [atCount]; exact dc,
    by rw [atCount]; exact clean, by rw [atKey]; exact ek⟩
  change (if !Nat.beq bs.length 32 then Except.error FaultKind.unsupported
    else match decodeStructFieldsV2 profileV2TargetEndian bs [16, 24, 0]
        [.ref .shared ty_0, .int .isize false, .option (.int .isize false)] with
      | .error k => .error k
      | .ok none => .ok none
      | .ok (some vs) => .ok (some (Val.tuple vs))) = _
  rw [len, ite_bool_false (b := !Nat.beq 32 32) rfl]
  simp only [decodeStructFieldsV2,
    show layoutOfTyV2 (.ref .shared ty_0) = some ⟨8, 3⟩ from rfl,
    show layoutOfTyV2 (.int .isize false) = some ⟨8, 3⟩ from rfl,
    show layoutOfTyV2 (.option (.int .isize false)) = some ⟨16, 3⟩ from rfl,
    atPtr, atCount, atKey, dc, dk]
  rfl

variable {page : Bytes} {w : Option Nat} {n : Nat} {ws bs : List AllocByte}
  {m : MemoryState}

-- The entry check decodes both structs twice. The shallow reference check
-- validates the whole value, then the nested walk loads it to follow pointers.
private theorem checkAndLoad {id size : Nat} {ty : MirTy} {v : Val}
    (found : findAllocation id m.allocations =
      some ⟨id, 3, .shared, bs, true⟩)
    (layout : layoutOfTyV2 ty = some ⟨size, 3⟩)
    (len : bs.length = size)
    (dec : decodeValV2 profileV2TargetEndian ty bs = .ok (some v))
    (fields : tbArcFieldsValid m ty v bs = true)
    (own : recOwnedValidFromV2 m false [id] ty v = .ok ()) :
    (match checkRefAllocTb m id 0 size (some 3) .shared with
      | .error k => Except.error k
      | .ok a => tbDecodeOwnedValid m false [id] ty
          ((a.bytes.drop 0).take size)) = .ok () ∧
    tbLoadRefPointee m ty (.ptr ⟨some id, 0, .isize⟩) = .ok (some v) := by
  have room : checkRefAllocTb m id 0 size (some 3) .shared =
      .ok ⟨id, 3, .shared, bs, true⟩ := by
    unfold checkRefAllocTb
    rw [found]
    change (if !true || !Nat.ble (0 + size) bs.length || !true then
      Except.error FaultKind.undefined else .ok _) = _
    rw [Nat.zero_add, len, nat_ble_true (Nat.le_refl _)]
    rfl
  constructor
  · rw [room]
    dsimp only [tbDecodeOwnedValid]
    rw [List.drop_zero, List.take_of_length_le (Nat.le_of_eq len), dec]
    dsimp only
    rw [fields]
    exact own
  · unfold tbLoadRefPointee
    rw [layout]
    dsimp only
    rw [found]
    dsimp only
    rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq len), dec]

theorem Fields.wrapperRef (f : Fields page w n ws bs)
    (found : findAllocation 2 m.allocations =
      some ⟨2, 3, .shared, ws, true⟩) :
    refValidInMemTb m .shared ty_0 (.ptr wrapper) {} none = .ok () ∧
    tbLoadRefPointee m ty_0 (.ptr wrapper) = .ok (some (.tuple [view page])) :=
  checkAndLoad found rfl f.wrapperLength f.wrapperDecoded rfl rfl

theorem Fields.accessorRef (f : Fields page w n ws bs)
    (found : findAllocation 3 m.allocations =
      some ⟨3, 3, .shared, bs, true⟩) :
    refValidInMemTb m .shared ty_2 (.ptr accessor) {} none = .ok () ∧
    tbLoadRefPointee m ty_2 (.ptr accessor) = .ok (some (record n w)) :=
  checkAndLoad found rfl f.length f.decoded rfl (by cases w <;> rfl)

theorem wrapperValid (f : Fields page w n ws bs)
    (found : findAllocation 2 m.allocations =
      some ⟨2, 3, .shared, ws, true⟩)
    (slice : refValidInMemTb m .shared (.slice (.int .i8 false))
      (view page) {} none = .ok ()) :
    refValidInMemTb m .shared ty_0 (.ptr wrapper) {} none = .ok () ∧
    tbEntryNestedRefsValid m (.ref .shared ty_0) (.ptr wrapper) = .ok () := by
  let ⟨outer, load⟩ := f.wrapperRef found
  refine ⟨outer, ?_⟩
  change (match tbLoadRefPointee m ty_0 (.ptr wrapper) with
    | .error k => Except.error k
    | .ok none => .ok ()
    | .ok (some dv) => tbNestedRefsValidAt m 2 ty_0 dv) = _
  rw [load]
  dsimp only [tbNestedRefsValidAt, tbNestedRefsWalk, tbNestedRefsWalkList]
  rw [tbNestedRefsWalk, slice]
  rfl

theorem Fields.wrapperLoans (f : Fields page w n ws bs)
    (found : findAllocation 2 m.allocations =
      some ⟨2, 3, .shared, ws, true⟩) :
    tbOwnerBorrowSpans m (.ref .shared ty_0) (.ptr wrapper) =
        .ok [(false, 1, 0, (UInt64.ofNat page.length).toNat)] ∧
      ownedRootsV2 m (.ref .shared ty_0) (.ptr wrapper) =
        some [(false, some 2, []), (false, some 1, [])] := by
  -- The receiver and its borrowed slice are different allocations.
  -- Both the ownership check and the access-span check see the slice.
  have room : isInBounds ⟨2, 3, .shared, ws, true⟩ 0 16 = true :=
    Nat.ble_eq_true_of_le (Nat.le_of_eq f.wrapperLength.symm)
  have bytes : readBytes m ⟨2, 0⟩ 16 3 = .ok ws := by
    rw [Anneal.MirWp.readBytes_ok_of_alloc found rfl room rfl]
    exact congrArg Except.ok
      (List.take_of_length_le (Nat.le_of_eq f.wrapperLength))
  have stored : loadNonemptySlotV2 m ty_0 ⟨2, 0⟩ = .ok (some (.tuple [view page])) := by
    change (match readBytes m ⟨2, 0⟩ 16 3 with
      | .error k => Except.error k
      | .ok data => decodeValV2 profileV2TargetEndian ty_0 data) = _
    rw [bytes]
    exact f.wrapperDecoded
  let arg := MirTy.ref .shared ty_0
  let spans := [(false, 1, 0, (UInt64.ofNat page.length).toNat)]
  have loans : tbOwnerBorrowSpans m arg (.ptr wrapper) = .ok spans := by
    have shape : spans = [(false, 1, 0, (UInt64.ofNat page.length).toNat * 1)] := by
      rw [Nat.mul_one]
    unfold tbOwnerBorrowSpans
    rw [(f.wrapperRef (m := m) found).2, shape]
    rfl
  have viewSpan : addByteViewSpanV2 m (arg, .ptr wrapper) [] = spans := by
    change (match loadNonemptySlotV2 m ty_0 ⟨2, 0⟩ with
      | .ok (some v) =>
        match byteViewSliceV2 ty_0 v with
        | some (_, q, z) =>
          match q.allocId with
          | some id => [(false, id, q.offsetBytes.toNat, z.toNat)]
          | none => []
        | none => []
      | _ => []) = _
    rw [stored]
    rfl
  let forest : List OwnedRootV2 := [(false, some 2, []), (false, some 1, [])]
  have roots : ownedRootsV2 m arg (.ptr wrapper) = some forest := by
    change some ((false, some 2, []) :: embeddedRootsV2
      (addByteViewSpanV2 m (arg, .ptr wrapper) [])) = _
    rw [viewSpan]
    rfl
  exact ⟨loans, roots⟩

private theorem validInput (small : page.length < isizeMaxBytes)
    (hw : fits w) (f : Fields page w n ws bs) :
    ValidEntryArgsTb body_4 (input page ws w) := by
  let m := entryMemoryWithCaller (input page ws w).callerMem
  let ⟨outer, nested⟩ := wrapperValid (m := m) f rfl (supply .shared small).2.1
  have ref : refsValidInMemTb m (.ref .shared ty_0) (.ptr wrapper)
      (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = .ok () := outer
  let arg := MirTy.ref .shared ty_0
  let forest : List OwnedRootV2 := [(false, some 2, []), (false, some 1, [])]
  let ⟨loans, roots⟩ := f.wrapperLoans (m := m) rfl
  have owned : ownedRootsWithVTablesV2 [] m arg (.ptr wrapper) = some forest := roots
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change (true && Nat.blt ws.length isizeMaxBytes && true &&
      allocIdsValid [2] (supplied .shared page).allocations) = true
    rw [f.wrapperLength]
    exact (supply .shared small).1
  · change (true && (checkValV2 (width w) (.option (.int .isize false)) &&
      true)) = true
    rw [width_ok hw]
    rfl
  · change entryRefsValidTb {} m 1
      [.ref .shared ty_0, .option (.int .isize false)]
      [.ptr wrapper, width w] [] = true
    unfold entryRefsValidTb tbRefsValidList
    dsimp only
    rw [ref, nested, tbOwnerBorrowSpanList, loans, ownedRootsListWithVTablesV2, owned]
    cases w <;> rfl
  · intro _
    change spansPairwiseDisjoint (tbEntryValueSpans {} m 1
      [arg, .option (.int .isize false)] [.ptr wrapper, width w] []) = true
    unfold tbEntryValueSpans
    dsimp only
    rw [loans]
    cases w <;> rfl
  · change ownedTreeOkV2 m [arg, .option (.int .isize false)]
      [.ptr wrapper, width w] = true
    rw [ownedTreeOkV2, ownedRootsListV2, roots]
    cases w <;> rfl

private theorem validQuery (small : page.length < isizeMaxBytes)
    (f : Fields page w n ws bs) :
    ValidEntryArgsTb body_5 (query page ws bs none) := by
  let m := entryMemoryWithCaller (query page ws bs none).callerMem
  have found : findAllocation 3 m.allocations =
      some ⟨3, 3, .shared, bs, true⟩ := rfl
  let ⟨outer, load⟩ := f.accessorRef found
  have ref : refsValidInMemTb m (.ref .shared ty_2) (.ptr accessor)
      (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = .ok () := outer
  let ⟨wrap, nested⟩ := wrapperValid (m := m) f rfl (supply .shared small).2.1
  have follow : tbNestedRefsWalk m true (tbNestedRefsValidAt m 2)
      (.ref .shared ty_0) (.ptr wrapper) = .ok () := by
    rw [tbNestedRefsWalk, wrap]
    exact nested
  have allRefs : tbEntryNestedRefsValid m (.ref .shared ty_2) (.ptr accessor) =
      .ok () := by
    change (match tbLoadRefPointee m ty_2 (.ptr accessor) with
      | .error k => Except.error k
      | .ok none => .ok ()
      | .ok (some dv) => tbNestedRefsValidAt m 3 ty_2 dv) = _
    rw [load]
    change tbNestedRefsWalkList m true (tbNestedRefsValidAt m 2)
      [.ref .shared ty_0, .int .isize false, .option (.int .isize false)]
      [.ptr wrapper, word n, width w] = _
    rw [tbNestedRefsWalkList, follow]
    cases w <;> rfl
  refine ⟨?_, rfl, ?_, fun _ => rfl, rfl⟩
  · change (true && Nat.blt bs.length isizeMaxBytes && true &&
      (true && Nat.blt ws.length isizeMaxBytes && true &&
        allocIdsValid [2, 3] (supplied .shared page).allocations)) = true
    rw [f.length, f.wrapperLength]
    exact (supply .shared small).1
  · change entryRefsValidTb {} m 1 [.ref .shared ty_2] [.ptr accessor] [] = true
    unfold entryRefsValidTb tbRefsValidList
    dsimp only
    rw [ref, allRefs]
    rfl

/-- Both calls share the same borrowed page. The accessor's bytes also
preserve the cached count and the optional key width. -/
theorem materialize (page : Bytes) (w : Option Nat) (n : Nat)
    (small : page.length < 9223372036854775808) (hw : PageInput.fits w)
    (bound : n < 65536) :
    ∃ ws bs, encodeValV2 profileV2TargetEndian ty_0
        (.tuple [PageInput.view page]) = .ok ws ∧
      ValidEntryArgsTb body_4 (BranchInput.input page ws w) ∧
      encodeValV2 profileV2TargetEndian ty_2 (BranchInput.record n w) = .ok bs ∧
      ValidEntryArgsTb body_5 (BranchInput.query page ws bs none) ∧
      Fields page w n ws bs := by
  let ⟨ws, bs, ew, eb, f⟩ := store page w n hw bound
  exact ⟨ws, bs, ew, validInput small hw f, eb, validQuery small f, f⟩

theorem seedInput (mem : m = entryMemoryWithCaller (input page ws w).callerMem)
    (f : Fields page w n ws bs) :
    tbSeedEntryMemTags [(1, 2), (2, 1)] m
      [.ref .shared ty_0, .option (.int .isize false)]
      [.ptr wrapper, width w] [] [] = [⟨2, 0, 2⟩] := by
  subst m
  let m := entryMemoryWithCaller (input page ws w).callerMem
  let roots := [(1, 2), (2, 1)]
  have stored : tbSeedDecodedPointeeAt roots m 4 [] 2 0 ty_0 [] =
      [⟨2, 0, 2⟩] := by
    change (match decodeValV2 profileV2TargetEndian ty_0 (ws.take 16) with
      | .ok (some v) => tbSeedPointeePtrTags roots
          (tbSeedDecodedPointeeAt roots m 3 [(2, 0)]) 2 0 v ty_0 []
      | _ => []) = _
    rw [List.take_of_length_le (Nat.le_of_eq f.wrapperLength), f.wrapperDecoded]
    rfl
  cases w <;> exact stored

-- Adding the accessor changes the page's root tag. The accessor points to
-- allocation 2, so seeding follows that pointer to the slice.
theorem seed (mem : m = entryMemoryWithCaller (query page ws bs none).callerMem)
    (f : Fields page w n ws bs) :
    tbSeedEntryMemTags [(1, 3), (2, 2), (3, 1)] m [.ref .shared ty_2]
      [.ptr accessor] [] [] = [⟨2, 0, 3⟩, ⟨3, 16, 2⟩] := by
  subst m
  let m := entryMemoryWithCaller (query page ws bs none).callerMem
  let roots := [(1, 3), (2, 2), (3, 1)]
  change (match decodeValV2 profileV2TargetEndian ty_2 (bs.take 32) with
    | .ok (some v) => tbSeedPointeePtrTags roots
        (tbSeedDecodedPointeeAt roots m 4 [(3, 0)]) 3 0 v ty_2 []
    | _ => []) = _
  rw [List.take_of_length_le (Nat.le_of_eq f.length), f.decoded]
  have stored : tbSeedDecodedPointeeAt roots m 4 [(3, 0)] 2 0 ty_0
      [⟨3, 16, 2⟩] = [⟨2, 0, 3⟩, ⟨3, 16, 2⟩] := by
    change (match decodeValV2 profileV2TargetEndian ty_0 (ws.take 16) with
      | .ok (some v) => tbSeedPointeePtrTags roots
          (tbSeedDecodedPointeeAt roots m 3 [(2, 0), (3, 0)]) 2 0 v ty_0
          [⟨3, 16, 2⟩]
      | _ => [⟨3, 16, 2⟩]) = _
    rw [List.take_of_length_le (Nat.le_of_eq f.wrapperLength), f.wrapperDecoded]
    rfl
  cases w <;> exact stored

theorem seedIndex
    (mem : m = entryMemoryWithCaller (query page ws bs none).callerMem)
    (f : Fields page w n ws bs) (j : Nat) :
    tbSeedEntryMemTags [(1, 3), (2, 2), (3, 1)] m
      [.ref .shared ty_2, .int .isize false]
      [.ptr accessor, word j] [] [] = [⟨2, 0, 3⟩, ⟨3, 16, 2⟩] :=
  seed mem f

end BranchReceiver

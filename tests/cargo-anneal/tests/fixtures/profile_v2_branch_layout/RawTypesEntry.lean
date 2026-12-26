-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawMir
import SharedTypes
import RawShape
import SharedArith
import WriterSupported

namespace RawTypes
open RawMir Trusted.MirAst Trusted.MirSemantics

-- Split the longest local list at the capture's append so each recursive
-- type check stays within Lean's reduction depth.
theorem all : programRecTysAdmittedV2 program = true := by
  have valid : ∃ t, recAdmitWalkListV2 none (bodiesLocalTysV2 program.bodies)
      (.leaf, .leaf) = some t := by
    dsimp only [program, bodiesLocalTysV2]
    exact ⟨_, ReadTypes.joinWalk rfl (ReadTypes.joinWalk rfl
      (ReadTypes.joinWalk (ReadTypes.joinWalk rfl rfl)
        (ReadTypes.joinWalk rfl (ReadTypes.joinWalk rfl rfl))))⟩
  let ⟨_, ok⟩ := valid
  rw [programRecTysAdmittedV2, ite_eq_left
    (show program.vtables.isEmpty = true from rfl), recTysAdmittedV2, ok]

theorem first : BodyStaticAdmittedTb program body_1 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem nth : BodyStaticAdmittedTb program body_2 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  unfold storageAnnotationsInBounds
  rw [all, show body_2.locals.length = 158 from rfl]
  rfl

theorem finish : BodyStaticAdmittedTb program body_3 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

theorem replace : BodyStaticAdmittedTb program body_4 = true := by
  unfold BodyStaticAdmittedTb programRecTysAndVTablesAdmittedV2
  rw [all]
  rfl

end RawTypes

namespace RawTypes
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open RawMir RawInput RawShape Spec PageInput
open LeafInput (arg builder)
open Anneal.MirWp (intWidthModulus blt_true_of_lt)
open Anneal.MirSymExec.V2.ProgramExec (unsigned_ok)

variable {kind : Kind} {w : Option Nat} {n i : Nat} {page xs : Bytes}
  {bs : List AllocByte} {m : MemoryState}

-- Shared methods can borrow the receiver again after a write. Decoding
-- allocation 2 depends only on the receiver bytes, even if the page changed.
theorem receiverRef (mode : Mutability) (h : Stored kind page bs)
    (found : findAllocation 2 m.allocations = some ⟨2, 3, .mut, bs, true⟩) :
    refValidInMemTb m mode kind.ty (.ptr builder) {} none = .ok () ∧
    tbLoadRefPointee m kind.ty (.ptr builder) =
      .ok (some (kind.record page)) := by
  have bounds : checkRefAllocTb m 2 0 kind.size (some 3) mode =
      .ok ⟨2, 3, .mut, bs, true⟩ := by
    have size : isInBounds ⟨2, 3, .mut, bs, true⟩ 0 kind.size = true :=
      Nat.ble_eq_true_of_le
        (Nat.le_of_eq ((Nat.zero_add _).trans h.length.symm))
    simp only [checkRefAllocTb, found, size]
    cases mode <;> cases kind <;> rfl
  have whole : decodeValV2 profileV2TargetEndian kind.ty (bs.take kind.size) =
      .ok (some (kind.record page)) := by
    rw [List.take_of_length_le (Nat.le_of_eq h.length), h.decoded]
  constructor
  · have outer : refValidInMemTb m mode kind.ty (.ptr builder) {} none =
        (match checkRefAllocTb m 2 0 kind.size (some 3) mode with
        | .error k => Except.error k
        | .ok a => tbDecodeOwnedValid m (mode.beq .mut) [2] kind.ty
            ((a.bytes.drop 0).take kind.size)) := by
      cases kind <;> cases mode <;> rfl
    rw [outer, bounds]
    dsimp only [tbDecodeOwnedValid]
    rw [List.drop_zero, whole]
    cases kind with
    | branch w _ _ => cases w <;> rfl
    | mutator => rfl
  · have layout : layoutOfTyV2 kind.ty = some ⟨kind.size, 3⟩ := by
      cases kind <;> rfl
    unfold tbLoadRefPointee
    rw [layout]
    dsimp only [builder]
    rw [found]
    dsimp only
    rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero, whole]

theorem nested {mode : Mutability}
    (load : tbLoadRefPointee m kind.ty (.ptr builder) =
      .ok (some (kind.record page)))
    (slice : refValidInMemTb m .mut (.slice (.int .i8 false))
      (view page) {} none = .ok ()) :
    tbEntryNestedRefsValid m (.ref mode kind.ty) (.ptr builder) = .ok () := by
  have follow : tbEntryNestedRefsValid m (.ref mode kind.ty) (.ptr builder) =
      (match tbLoadRefPointee m kind.ty (.ptr builder) with
      | .error k => Except.error k
      | .ok none => .ok ()
      | .ok (some dv) => tbNestedRefsValidAt m 2 kind.ty dv) := by
    cases kind <;> rfl
  rw [follow, load]
  cases kind <;>
    dsimp only [Kind.record, Kind.ty, tbNestedRefsValidAt, tbNestedRefsWalk,
      tbNestedRefsWalkList] <;>
    rw [tbNestedRefsWalk, slice]
  case branch w _ _ => cases w <;> rfl
  case mutator => rfl

private theorem receiver (h : Stored kind page bs) (key : Option Bytes) :
    let m := entryMemoryWithCaller (caller page bs key)
    refsValidInMemTb m (.ref .mut kind.ty) (.ptr builder)
      (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = .ok () ∧
    tbEntryNestedRefsValid m (.ref .mut kind.ty) (.ptr builder) = .ok () := by
  intro m
  let ⟨outer, load⟩ := receiverRef (m := m) .mut h rfl
  exact ⟨outer, nested load
    (LeafTypes.sliceRef (m := m) (mode := .mut) (id := 1) rfl h.small)⟩

private theorem fitsStorage (small : xs.length < 2 ^ 63) :
    Nat.blt (storage xs).length isizeMaxBytes = true := by
  rw [show (storage xs).length = xs.length from List.length_map _]
  exact blt_true_of_lt small

private theorem validMemory (h : Stored kind page bs) {key : Option Bytes}
    (ids : allocIdsValid [1, 2] (extra key) = true) :
    validCallerMemory (caller page bs key) = true := by
  change (true && Nat.blt bs.length isizeMaxBytes && true &&
    (true && Nat.blt (storage page).length isizeMaxBytes && true &&
      allocIdsValid [1, 2] (extra key))) = true
  rw [h.length, fitsStorage h.small, ids]
  cases kind <;> rfl

theorem pageTyped {p : Page} (valid : p.valid) :
    checkValV2 (pageVal p) ty_6 = true := by
  have index : p.index < 1048576 := Nat.lt_of_succ_le
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))
      valid.2.2)
  have region : p.region < intWidthModulus .i32 :=
    Nat.lt_trans valid.1 (by decide)
  have slot : p.index < intWidthModulus .i32 := Nat.lt_trans index (by decide)
  have order : p.order < intWidthModulus .i8 :=
    Nat.lt_of_le_of_lt valid.2.1 (by decide)
  exact Bool.and_eq_true_iff.mpr
    ⟨unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) region),
      Bool.and_eq_true_iff.mpr
        ⟨unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) slot),
          Bool.and_eq_true_iff.mpr
            ⟨unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) order), rfl⟩⟩⟩

theorem sumTyped (sum : BitVec 128) :
    checkValV2 (check sum) (.int .i128 false) = true :=
  unsigned_ok sum.isLt

theorem firstSpans (m : MemoryState) (p : Page) (sum : BitVec 128) :
    spansPairwiseDisjoint (tbEntryValueSpans {} m 1
      [.ref .mut ty_2, ty_6, .int .i128 false]
      [.ptr builder, pageVal p, check sum] []) = true := rfl

-- Only the receiver and the key contribute spans. Their allocation IDs
-- differ even when the key is empty.
theorem nthSpans (m : MemoryState) (xs : Bytes) (p : Page) (sum : BitVec 128)
    (i : Nat) :
    spansPairwiseDisjoint (tbEntryValueSpans {} m 1
      [.ref .mut ty_2, .ref .shared (.slice (.int .i8 false)), ty_6,
        .int .i128 false, .int .isize false]
      [.ptr builder, arg 3 xs, pageVal p, check sum, word i] []) = true := by
  change spansPairwiseDisjoint
    [(true, 2, 0, 48), (false, 3, 0, (UInt64.ofNat xs.length).toNat * 1)] = true
  simp only [spansPairwiseDisjoint, spanDisjointWith, spanDisjoint,
    show (!Nat.beq 2 3) = true from rfl, Bool.or_true]
  rfl

theorem finishSpans (m : MemoryState) :
    spansPairwiseDisjoint (tbEntryValueSpans {} m 1
      [.ref .mut ty_2] [.ptr builder] []) = true := rfl

theorem replaceSpans (m : MemoryState) (i : Nat) (p : Page) (sum : BitVec 128) :
    spansPairwiseDisjoint (tbEntryValueSpans {} m 1
      [.ref .mut ty_10, .int .isize false, ty_6, .int .i128 false]
      [.ptr builder, word i, pageVal p, check sum] []) = true := rfl

theorem validFirst (h : Stored (.branch w n i) page bs)
    (p : Page) (valid : p.valid) (sum : BitVec 128) :
    ValidEntryArgsTb body_1 (RawInput.first page bs p sum) := by
  let m := entryMemoryWithCaller (caller page bs none)
  let ⟨outer, inner⟩ := receiver h none
  refine ⟨validMemory h rfl, ?_, ?_, fun _ => firstSpans m p sum, rfl⟩
  · change checkArgsMatchV2 [pageVal p, check sum]
      [ty_6, .int .i128 false] = true
    simp only [checkArgsMatchV2, pageTyped valid, sumTyped]
    rfl
  · change entryRefsValidTb {} m 1 [.ref .mut ty_2, ty_6, .int .i128 false]
      [.ptr builder, pageVal p, check sum] [] = true
    dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [outer, inner]
    rfl

theorem validNth (h : Stored (.branch w n i) page bs)
    (xs : Bytes) (small : xs.length < 2 ^ 63)
    (p : Page) (valid : p.valid) (sum : BitVec 128) :
    ValidEntryArgsTb body_2 (RawInput.nth page bs xs p sum i) := by
  let m := entryMemoryWithCaller (caller page bs (some xs))
  let ⟨outer, inner⟩ := receiver h (some xs)
  let ty := MirTy.ref .shared (.slice (.int .i8 false))
  have key : refsValidInMemTb m ty (arg 3 xs) (lookupLocalFacts 2 [])
      (lookupPointeeSize 2 []) [] [] = .ok () :=
    LeafTypes.sliceRef (m := m) (mode := .shared) (id := 3) rfl small
  have bound : i < 2 ^ 64 :=
    Nat.lt_of_le_of_lt h.fields.2.2.1 (Nat.lt_trans h.fields.2.1 (by decide))
  refine ⟨validMemory h ?_, ?_, ?_, fun _ => nthSpans m xs p sum i, rfl⟩
  · change (true && Nat.blt (storage xs).length isizeMaxBytes && true &&
      true) = true
    rw [fitsStorage small]
    rfl
  · change checkArgsMatchV2 [pageVal p, check sum, word i]
      [ty_6, .int .i128 false, .int .isize false] = true
    simp only [checkArgsMatchV2, pageTyped valid, sumTyped,
      SharedArith.word_ok bound]
    rfl
  · change entryRefsValidTb {} m 1
      [.ref .mut ty_2, ty, ty_6, .int .i128 false, .int .isize false]
      [.ptr builder, arg 3 xs, pageVal p, check sum, word i] [] = true
    dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [outer, inner, key]
    rfl

theorem validFinish (h : Stored (.branch w n i) page bs) :
    ValidEntryArgsTb body_3 (RawInput.finish page bs) := by
  let m := entryMemoryWithCaller (caller page bs none)
  let ⟨outer, inner⟩ := receiver h none
  refine ⟨validMemory h rfl, rfl, ?_, fun _ => finishSpans m, rfl⟩
  change entryRefsValidTb {} m 1 [.ref .mut ty_2] [.ptr builder] [] = true
  dsimp only [entryRefsValidTb, tbRefsValidList]
  rw [outer, inner]
  rfl

theorem validReplace (h : Stored .mutator page bs)
    (i : Nat) (bound : i < 2 ^ 64)
    (p : Page) (valid : p.valid) (sum : BitVec 128) :
    ValidEntryArgsTb body_4 (RawInput.replace page bs i p sum) := by
  let m := entryMemoryWithCaller (caller page bs none)
  let ⟨outer, inner⟩ := receiver h none
  refine ⟨validMemory h rfl, ?_, ?_, fun _ => replaceSpans m i p sum, rfl⟩
  · change checkArgsMatchV2 [word i, pageVal p, check sum]
      [.int .isize false, ty_6, .int .i128 false] = true
    simp only [checkArgsMatchV2, SharedArith.word_ok bound, pageTyped valid,
      sumTyped]
    rfl
  · change entryRefsValidTb {} m 1
      [.ref .mut ty_10, .int .isize false, ty_6, .int .i128 false]
      [.ptr builder, word i, pageVal p, check sum] [] = true
    dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [outer, inner]
    rfl

-- Registration visits the receiver before its backing page. The page
-- pointer is the only stored reference, so seeding writes just its root tag
-- at the offset selected by the receiver's captured layout.
private theorem seedReceiver (h : Stored kind page bs) (key : Option Bytes)
    (roots : List (AllocId × Nat)) (root : tbLookupRootTag 1 roots = some 2) :
    let m := entryMemoryWithCaller (caller page bs key)
    tbSeedEntryMemTags roots m [.ref .mut kind.ty] [.ptr builder] [] [] =
      [⟨2, kind.offset, 2⟩] := by
  intro m
  have seed : tbSeedEntryMemTags roots m [.ref .mut kind.ty] [.ptr builder]
      [] [] =
      (match decodeValV2 profileV2TargetEndian kind.ty (bs.take kind.size) with
      | .ok (some v) => tbSeedPointeePtrTags roots
          (tbSeedDecodedPointeeAt roots m (m.allocations.length + 1) [(2, 0)])
          2 0 v kind.ty []
      | _ => []) := by
    cases kind <;> rfl
  rw [seed, List.take_of_length_le (Nat.le_of_eq h.length), h.decoded]
  have tag : (match tbLookupRootTag 1 roots with
      | some t => [MemPtrTag.mk 2 kind.offset t]
      | none => []) = [⟨2, kind.offset, 2⟩] := by rw [root]
  cases kind with
  | branch w _ _ => cases w <;> exact tag
  | mutator => exact tag

theorem seedFirst (h : Stored (.branch w n i) page bs) (p : Page)
    (sum : BitVec 128) :
    let q := RawInput.first page bs p sum
    tbSeedEntryMemTags [(1, 2), (2, 1)] (entryMemoryWithCaller q.callerMem)
      ((body_1.locals.drop 1).take body_1.argumentCount) q.args [] [] =
      [⟨2, 16, 2⟩] :=
  seedReceiver h none [(1, 2), (2, 1)] rfl

theorem seedNth (h : Stored (.branch w n i) page bs) (xs : Bytes)
    (p : Page) (sum : BitVec 128) :
    let q := RawInput.nth page bs xs p sum i
    tbSeedEntryMemTags [(3, 3), (1, 2), (2, 1)]
      (entryMemoryWithCaller q.callerMem)
      ((body_2.locals.drop 1).take body_2.argumentCount) q.args [] [] =
      [⟨2, 16, 2⟩] :=
  seedReceiver h (some xs) [(3, 3), (1, 2), (2, 1)] rfl

theorem seedFinish (h : Stored (.branch w n i) page bs) :
    let q := RawInput.finish page bs
    tbSeedEntryMemTags [(1, 2), (2, 1)] (entryMemoryWithCaller q.callerMem)
      ((body_3.locals.drop 1).take body_3.argumentCount) q.args [] [] =
      [⟨2, 16, 2⟩] :=
  seedReceiver h none [(1, 2), (2, 1)] rfl

theorem seedReplace (h : Stored .mutator page bs) (i : Nat)
    (p : Page) (sum : BitVec 128) :
    let q := RawInput.replace page bs i p sum
    tbSeedEntryMemTags [(1, 2), (2, 1)] (entryMemoryWithCaller q.callerMem)
      ((body_4.locals.drop 1).take body_4.argumentCount) q.args [] [] =
      [⟨2, 0, 2⟩] :=
  seedReceiver h none [(1, 2), (2, 1)] rfl

end RawTypes

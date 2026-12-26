-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafTypes
import LeafInputSpec
import SharedSeed
import Anneal.MirWp.V2Memory.Core
import Init.Data.List.TakeDrop

namespace LeafTypes
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open LeafInput LeafMir LeafBuild Spec PageInput
open Anneal.MirWp

-- The initialization guard in SharedEntry tests a subset of the static
-- checks. Reuse admission so entry does not reduce the whole body again.
theorem supported {p : Program} {b : Body}
    (ok : BodyStaticAdmittedTb p b = true) : SharedEntry.Supported b := by
  unfold BodyStaticAdmittedTb at ok
  simp only [Bool.and_assoc, Bool.and_eq_true_iff, Bool.not_eq_true'] at ok
  let ⟨_, _, _, concrete, count, bounds, discr, casts, cond, _, types, _,
    mixed, _⟩ := ok
  unfold SharedEntry.Supported
  rw [concrete, count, bounds, discr, casts, cond, types, mixed]
  rfl

-- The backing page and both inputs are whole allocations. The same
-- check covers mutable and shared byte slices, including empty slices.
theorem sliceRef {m : MemoryState} {id : Nat} {mode : Mutability} {xs : Bytes}
    (found : findAllocation id m.allocations =
      some ⟨id, 0, mode, storage xs, true⟩)
    (small : xs.length < isizeMaxBytes) :
    refValidInMem m mode (.slice (.int .i8 false)) (arg id xs) = .ok () := by
  have init (ys : Bytes) : isSliceAllInit (storage ys) = true := by
    induction ys with
    | nil => rfl
    | cons _ _ ih => exact ih
  have size : (storage xs).length = xs.length := List.length_map _
  have bound : isInBounds ⟨id, 0, mode, storage xs, true⟩ 0 xs.length =
      true := by
    change Nat.ble (0 + xs.length) (storage xs).length = true
    rw [Nat.zero_add, size]
    exact Nat.ble_eq_true_of_le (Nat.le_refl _)
  have mutOk : (mode.beq .mut && Nat.blt 0 xs.length && !mode.beq .mut) =
      false := by
    cases mode with
    | shared => rfl
    | «mut» =>
      rw [show (!Mutability.beq .mut .mut) = false from rfl, Bool.and_false]
  unfold arg
  apply refValidInMem_of_sliceCheck (v := arg id xs)
  unfold sliceFromRawPartsCheck sliceRefRawCheck
  dsimp only
  rw [toNat_uint64_ofNat_lt (Nat.lt_trans small (by decide)), Nat.mul_one,
    blt_true_of_lt small, found]
  dsimp only
  rw [show (0 : UInt64).toNat = 0 from rfl, bound, mutOk]
  change (if !isSliceAllInit ((storage xs).take xs.length)
    then Except.error FaultKind.undefined else .ok (arg id xs)) = _
  rw [isSliceAllInit_take _ _ (init xs)]
  rfl

theorem builderRef {m : MemoryState} (mode : Mutability) (s : LeafBuild.State) (l : Layout)
    (bs : List AllocByte) (len : bs.length = 72)
    (decoded : decodeValV2 profileV2TargetEndian ty_2 bs =
      .ok (some (record l s)))
    (found : findAllocation 2 m.allocations = some ⟨2, 3, .mut, bs, true⟩) :
    refValidInMemTb m mode ty_2 (.ptr builder) {} none = .ok () ∧
    tbLoadRefPointee m ty_2 (.ptr builder) = .ok (some (record l s)) := by
  have bounds : checkRefAllocTb m 2 0 72 (some 3) mode =
      .ok ⟨2, 3, .mut, bs, true⟩ := by
    unfold checkRefAllocTb
    rw [found]
    cases mode <;> change (if !true || !Nat.ble 72 bs.length || !true then
      Except.error FaultKind.undefined else .ok _) = _
    all_goals rw [len]; rfl
  have whole : decodeValV2 profileV2TargetEndian ty_2 (bs.take 72) =
      .ok (some (record l s)) := by
    rw [List.take_of_length_le (Nat.le_of_eq len), decoded]
  constructor
  · cases mode <;> change (match checkRefAllocTb m 2 0 72 (some 3) _ with
      | .error k => Except.error k
      | .ok a => tbDecodeOwnedValid m _ [2] ty_2
          ((a.bytes.drop 0).take 72)) = .ok ()
    all_goals
      rw [bounds]
      dsimp only [tbDecodeOwnedValid]
      rw [List.drop_zero, whole]
      unfold record
      cases l.config.keyWidth <;> cases l.config.valueWidth <;> rfl
  · unfold tbLoadRefPointee
    rw [show layoutOfTyV2 ty_2 = some ⟨72, 3⟩ from rfl]
    dsimp only [builder]
    rw [found]
    dsimp only
    rw [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero, whole]

-- The outer check decodes the entire builder. The nested check then
-- follows its page pointer, even when there are no other arguments.
theorem receiver (s : LeafBuild.State) (l : Layout) (bs : List AllocByte)
    (len : bs.length = 72)
    (decoded : decodeValV2 profileV2TargetEndian ty_2 bs =
      .ok (some (record l s)))
    (small : s.page.length < 9223372036854775808) (rest : List Allocation) :
    let m := entryMemoryWithCaller (memory s.page bs rest)
    refsValidInMemTb m (.ref .mut ty_2) (.ptr builder)
      (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = .ok () ∧
    tbEntryNestedRefsValid m (.ref .mut ty_2) (.ptr builder) = .ok () := by
  intro m
  let ⟨outer, load⟩ := builderRef (m := m) .mut s l bs len decoded rfl
  refine ⟨outer, ?_⟩
  have slice : refValidInMemTb m .mut (.slice (.int .i8 false))
      (view s.page) {} none = .ok () :=
    sliceRef (m := m) (mode := .mut) (id := 1) rfl small
  change (match tbLoadRefPointee m ty_2 (.ptr builder) with
    | .error k => Except.error k
    | .ok none => .ok ()
    | .ok (some dv) => tbNestedRefsValidAt m 2 ty_2 dv) = _
  rw [load]
  dsimp only [record, tbNestedRefsValidAt, tbNestedRefsWalk,
    tbNestedRefsWalkList]
  rw [tbNestedRefsWalk, slice]
  cases l.config.keyWidth <;> cases l.config.valueWidth <;> rfl

private theorem fitsStorage {xs : Bytes}
    (small : xs.length < 9223372036854775808) :
    Nat.blt (storage xs).length isizeMaxBytes = true := by
  rw [show (storage xs).length = xs.length from List.length_map _]
  exact blt_true_of_lt small

private theorem validMemory {page : Bytes} {bs : List AllocByte}
    {rest : List Allocation} (len : bs.length = 72)
    (small : page.length < 9223372036854775808)
    (ids : allocIdsValid [1, 2] rest = true) :
    validCallerMemory (memory page bs rest) = true := by
  change (true && Nat.blt bs.length isizeMaxBytes && true &&
    (true && Nat.blt (storage page).length isizeMaxBytes && true &&
      allocIdsValid [1, 2] rest)) = true
  rw [len, fitsStorage small, ids]
  rfl

theorem validFinish (s : LeafBuild.State) (l : Layout) (bs : List AllocByte)
    (len : bs.length = 72)
    (decoded : decodeValV2 profileV2TargetEndian ty_2 bs =
      .ok (some (record l s)))
    (small : s.page.length < 9223372036854775808) :
    ValidEntryArgsTb body_2 (finish s.page bs) := by
  let ⟨outer, nested⟩ := receiver s l bs len decoded small []
  refine ⟨validMemory len small rfl, rfl, ?_, fun _ => rfl, rfl⟩
  change entryRefsValidTb {} (entryMemoryWithCaller (memory s.page bs [])) 1
    [.ref .mut ty_2] [.ptr builder] [] = true
  dsimp only [entryRefsValidTb, tbRefsValidList]
  rw [outer, nested]
  rfl

-- The inputs and the receiver have distinct allocation IDs, so their
-- spans are disjoint even when either slice has length zero.
theorem appendSpans (m : MemoryState) (e : Entry) :
    spansPairwiseDisjoint (tbEntryValueSpans {} m 1
      [.ref .mut ty_2, .ref .shared (.slice (.int .i8 false)),
        .ref .shared (.slice (.int .i8 false))]
      [.ptr builder, arg 3 e.1, arg 4 e.2] []) = true := by
  let k := (UInt64.ofNat e.1.length).toNat * 1
  let v := (UInt64.ofNat e.2.length).toNat * 1
  change spansPairwiseDisjoint
    [(true, 2, 0, 72), (false, 3, 0, k), (false, 4, 0, v)] = true
  simp only [spansPairwiseDisjoint, spanDisjointWith, spanDisjoint,
    show (!Nat.beq 2 3) = true from rfl, show (!Nat.beq 2 4) = true from rfl,
    Bool.or_true]
  rfl

theorem validAppend (s : LeafBuild.State) (l : Layout) (bs : List AllocByte)
    (len : bs.length = 72)
    (decoded : decodeValV2 profileV2TargetEndian ty_2 bs =
      .ok (some (record l s)))
    (small : s.page.length < 9223372036854775808) (e : Entry)
    (ks : e.1.length < 9223372036854775808)
    (vs : e.2.length < 9223372036854775808) :
    ValidEntryArgsTb body_1 (LeafInput.append s.page bs e) := by
  let m := entryMemoryWithCaller (memory s.page bs (inputs e))
  let ⟨outer, nested⟩ := receiver s l bs len decoded small (inputs e)
  let ty := MirTy.ref .shared (.slice (.int .i8 false))
  have key : refsValidInMemTb m ty (arg 3 e.1) (lookupLocalFacts 2 [])
      (lookupPointeeSize 2 []) [] [] = .ok () :=
    sliceRef (m := m) (mode := .shared) (id := 3) rfl ks
  have value : refsValidInMemTb m ty (arg 4 e.2) (lookupLocalFacts 3 [])
      (lookupPointeeSize 3 []) [] [] = .ok () :=
    sliceRef (m := m) (mode := .shared) (id := 4) rfl vs
  refine ⟨validMemory len small ?_, rfl, ?_, fun _ => appendSpans m e, rfl⟩
  · change (true && Nat.blt (storage e.1).length isizeMaxBytes && true &&
      (true && Nat.blt (storage e.2).length isizeMaxBytes && true &&
        true)) = true
    rw [fitsStorage ks, fitsStorage vs]
    rfl
  · change entryRefsValidTb {} m 1 [.ref .mut ty_2, ty, ty]
      [.ptr builder, arg 3 e.1, arg 4 e.2] [] = true
    dsimp only [entryRefsValidTb, tbRefsValidList]
    rw [outer, nested, key, value]
    rfl

-- Registration visits the builder first and the page second. Appending
-- adds two roots after them. Only the page reference stored at byte 32
-- contributes a tag to memory.
private theorem seedBuilder (s : LeafBuild.State) (l : Layout)
    (bs : List AllocByte) (len : bs.length = 72)
    (decoded : decodeValV2 profileV2TargetEndian ty_2 bs =
      .ok (some (record l s)))
    (rest : List Allocation) (roots : List (AllocId × Nat))
    (page : tbLookupRootTag 1 roots = some 2) :
    let m := entryMemoryWithCaller (memory s.page bs rest)
    tbSeedEntryMemTags roots m [.ref .mut ty_2] [.ptr builder] [] [] =
      [⟨2, 32, 2⟩] := by
  intro m
  change (match decodeValV2 profileV2TargetEndian ty_2 (bs.take 72) with
    | .ok (some v) => tbSeedPointeePtrTags roots
        (tbSeedDecodedPointeeAt roots m (m.allocations.length + 1) [(2, 0)])
        2 0 v ty_2 []
    | _ => []) = _
  rw [List.take_of_length_le (Nat.le_of_eq len), decoded]
  have tag : (match tbLookupRootTag 1 roots with
      | some t => [MemPtrTag.mk 2 32 t]
      | none => []) = [⟨2, 32, 2⟩] := by rw [page]
  unfold record
  cases l.config.keyWidth <;> cases l.config.valueWidth <;> exact tag

theorem seedFinish (s : LeafBuild.State) (l : Layout) (bs : List AllocByte)
    (len : bs.length = 72)
    (decoded : decodeValV2 profileV2TargetEndian ty_2 bs =
      .ok (some (record l s))) :
    tbSeedEntryMemTags [(1, 2), (2, 1)]
      (entryMemoryWithCaller (finish s.page bs).callerMem)
      [.ref .mut ty_2] [.ptr builder] [] [] = [⟨2, 32, 2⟩] :=
  seedBuilder s l bs len decoded [] [(1, 2), (2, 1)] rfl

theorem seedAppend (s : LeafBuild.State) (l : Layout) (bs : List AllocByte)
    (len : bs.length = 72)
    (decoded : decodeValV2 profileV2TargetEndian ty_2 bs =
      .ok (some (record l s))) (e : Entry) :
    tbSeedEntryMemTags [(4, 4), (3, 3), (1, 2), (2, 1)]
      (entryMemoryWithCaller (LeafInput.append s.page bs e).callerMem)
      [.ref .mut ty_2, .ref .shared (.slice (.int .i8 false)),
        .ref .shared (.slice (.int .i8 false))]
      [.ptr builder, arg 3 e.1, arg 4 e.2] [] [] = [⟨2, 32, 2⟩] :=
  seedBuilder s l bs len decoded (inputs e)
    [(4, 4), (3, 3), (1, 2), (2, 1)] rfl

end LeafTypes

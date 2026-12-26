-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterHeap
import CountRoots
import LeafBuildSpec
import PageInputSpec
import Anneal.MirSymExec.V2.MemLawsBytes
import Init.Data.List.TakeDrop

namespace WriterBytes
open SharedHeap Trusted.MirAst Trusted.MirSemantics Spec PageInput
open Anneal.MirWp Anneal.MirSymExec.V2

variable {m : MemoryState} {x : WriterHeap.Heap} {id off align : Nat}
  {mode : Mutability} {page next xs : Bytes}

-- Allocation 1 is the whole page. Keep the builder, both inputs and any
-- temporary stack allocations in their original positions.
noncomputable def update (m : MemoryState) (page : Bytes) : MemoryState :=
  { m with allocations :=
      replaceAllocation ⟨1, 0, .mut, storage page, true⟩ m.allocations }

theorem findPage {a : Allocation}
    (dst : findAllocation 1 m.allocations = some a) (next : Bytes) :
    findAllocation 1 (update m next).allocations =
      some ⟨1, 0, .mut, storage next, true⟩ :=
  findAllocation_replaceAllocation_same _ a
    ⟨1, 0, .mut, storage next, true⟩ dst

theorem findOther (ne : id ≠ 1) (m : MemoryState) (next : Bytes) :
    findAllocation id (update m next).allocations =
      findAllocation id m.allocations :=
  findAllocation_replaceAllocation_ne _ _ (Ne.symm ne) _

private theorem foundAt {a : Allocation}
    (hit : findAllocation id m.allocations = some a) (size : Nat) :
    Found m id size ↔ a.live = true ∧ a.bytes.length = size := by
  have get := (CountRoots.miriFindAllocation_eq id _).trans hit
  constructor
  · intro h
    let ⟨b, lookup, ok⟩ := h
    have eq := Option.some.inj (lookup.symm.trans get)
    subst b
    exact ok
  · exact fun ok => ⟨a, get, ok⟩

-- WriterHeap tracks live allocation sizes. A byte replacement of the
-- same length leaves that evidence valid even for protected allocations.
theorem validReplace {a : Allocation} {bs : List AllocByte}
    (h : WriterHeap.Valid m x)
    (lookup : findAllocation id m.allocations = some a)
    (len : bs.length = a.bytes.length) :
    WriterHeap.Valid
      {m with
        allocations := replaceAllocation {a with bytes := bs} m.allocations}
      x := by
  have hit : findAllocation a.allocId m.allocations = some a := by
    rw [findAllocation_allocId_eq lookup, lookup]
  let b := {a with bytes := bs}
  let after := {m with allocations := replaceAllocation b m.allocations}
  have same (i n : Nat) : Found after i n ↔ Found m i n := by
    cases Decidable.em (a.allocId = i) with
    | inl e =>
      have get : findAllocation a.allocId after.allocations = some b :=
        findAllocation_replaceAllocation_same _ _ b hit
      rw [← e, foundAt get, foundAt hit]
      change a.live = true ∧ bs.length = n ↔ _
      rw [len]
    | inr ne =>
      have get : miriFindAllocation i after.allocations =
          miriFindAllocation i m.allocations := by
        rw [CountRoots.miriFindAllocation_eq, CountRoots.miriFindAllocation_eq]
        exact findAllocation_replaceAllocation_ne i b ne _
      unfold Found
      rw [get]
  refine ⟨h.frames, fun i n f => h.bound i n ((same i n).mp f),
    fun i n f => h.tracks i n ((same i n).mp f), ?_⟩
  intro i t protectedTag
  let ⟨⟨n, found⟩, live⟩ := h.locks i t protectedTag
  exact ⟨⟨n, (same i n).mpr found⟩, live⟩

theorem validUpdate (h : WriterHeap.Valid m x)
    (dst : findAllocation 1 m.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (len : next.length = page.length) : WriterHeap.Valid (update m next) x := by
  apply validReplace (bs := storage next) h dst
  dsimp only [storage]
  rw [List.length_map, List.length_map, len]

theorem validWrite (h : WriterHeap.Valid m x)
    (dst : findAllocation 1 m.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (bound : off + xs.length ≤ page.length) :
    WriterHeap.Valid (update m (LeafBuild.write page off xs)) x :=
  validUpdate h dst (listSplice_length bound)

private theorem replaceSelf (a : Allocation) :
    ∀ allocs : List Allocation, findAllocation a.allocId allocs = some a →
      replaceAllocation a allocs = allocs
  | [], h => by cases h
  | b :: rest, h => by
    cases e : Nat.beq b.allocId a.allocId with
    | true =>
      rw [findAllocation_cons_eq e] at h
      rw [replaceAllocation_cons_eq e, Option.some.inj h]
    | false =>
      rw [findAllocation_cons_ne_beq e] at h
      rw [replaceAllocation_cons_ne e, replaceSelf a rest h]

-- The zero-byte branch returns the original memory directly. The same
-- update expression therefore works for empty keys and values.
theorem updateEmpty (dst : findAllocation 1 m.allocations =
    some ⟨1, 0, .mut, storage page, true⟩) (off : Nat) :
    update m (LeafBuild.write page off []) = m := by
  have empty : LeafBuild.write page off [] = page := by
    unfold LeafBuild.write
    rw [List.append_nil]
    exact List.take_append_drop off page
  rw [empty, update, replaceSelf ⟨1, 0, .mut, storage page, true⟩ _ dst]

private theorem storageLength (xs : Bytes) :
    (storage xs).length = xs.length := List.length_map _

private theorem inBounds (id align : Nat) (mode : Mutability)
    {len : Nat} (room : off + len ≤ page.length) :
    isInBounds ⟨id, align, mode, storage page, true⟩ off len = true := by
  change Nat.ble (off + len) (storage page).length = true
  rw [storageLength]
  exact Nat.ble_eq_true_of_le room

private theorem plain (xs : Bytes) :
    anyByteHasProv (storage xs) = false ∧
    isSliceAllInit (storage xs) = true := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => exact ih

private theorem readSource
    (src : findAllocation id m.allocations =
      some ⟨id, align, mode, storage xs, true⟩) :
    readBytes m ⟨id, 0⟩ xs.length 0 = .ok (storage xs) := by
  have room : 0 + xs.length ≤ xs.length := Nat.le_of_eq (Nat.zero_add _)
  rw [readBytes_ok_of_alloc src rfl (inBounds _ _ _ room) (isAligned_zero _ _)]
  exact congrArg Except.ok (List.take_of_length_le
    (Nat.le_of_eq (storageLength xs)))

theorem writePage
    (dst : findAllocation 1 m.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (bound : off + xs.length ≤ page.length) :
    writeBytes m ⟨1, off⟩ 0 (storage xs) =
      .ok (update m (LeafBuild.write page off xs)) := by
  have room : off + (storage xs).length ≤ page.length := by
    rw [storageLength]
    exact bound
  rw [writeBytes_ok_of_alloc dst rfl rfl (inBounds _ _ _ room)
    (isAligned_zero _ _)]
  dsimp only
  rw [storageLength]
  cases e : Nat.beq xs.length 0 with
  | true =>
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_of_beq_eq_true e),
      updateEmpty dst]
    rfl
  | false =>
    unfold update LeafBuild.write storage
    rw [List.map_append, List.map_append, List.map_take, List.map_drop]
    rfl

private theorem zeroPtr {a : Allocation} {pos : UInt64}
    (hit : findAllocation id m.allocations = some a)
    (room : pos.toNat ≤ a.bytes.length) (write : Bool) :
    checkZeroByteCopyPtr m write 0 ⟨some id, pos, .isize⟩ = .ok () := by
  dsimp only [checkZeroByteCopyPtr]
  rw [hit]
  dsimp only
  rw [Nat.ble_eq_true_of_le room]
  cases write <;> dsimp only [readBytes, writeBytes] <;> rw [hit] <;>
    dsimp only <;> rw [isAligned_zero] <;> rfl

private theorem address {n : Nat} (lt : n < 9223372036854775808) :
    (UInt64.ofNat n).toNat = n :=
  toNat_uint64_ofNat_lt (Nat.lt_trans lt (by decide))

-- The shared reference may point into a mutable stack allocation holding
-- an encoded offset. The byte read works for either allocation mutability.
theorem copy
    (src : findAllocation id m.allocations =
      some ⟨id, align, mode, storage xs, true⟩)
    (dst : findAllocation 1 m.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (bound : off + xs.length ≤ page.length)
    (small : page.length < 9223372036854775808) :
    execPtrCopy m (.int .i8 false) ⟨some id, 0, .isize⟩
      ⟨some 1, UInt64.ofNat off, .isize⟩ xs.length =
      .ok (.unit, update m (LeafBuild.write page off xs)) := by
  have start := Nat.le_trans (Nat.le_add_right off xs.length) bound
  have pos := address (Nat.lt_of_le_of_lt start small)
  have len : xs.length < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) bound) small
  unfold execPtrCopy
  rw [show layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [Nat.mul_one, blt_true_of_lt len]
  cases e : Nat.beq xs.length 0 with
  | true =>
    have inPage : (UInt64.ofNat off).toNat ≤ (storage page).length := by
      rw [pos, storageLength]
      exact start
    rw [zeroPtr (pos := 0) src (Nat.zero_le _) false,
      zeroPtr dst inPage true,
      List.eq_nil_of_length_eq_zero (Nat.eq_of_beq_eq_true e), updateEmpty dst]
    rfl
  | false =>
    rw [show (0 : UInt64).toNat = 0 from rfl, pos, readSource src]
    dsimp only
    rw [(plain xs).1, writePage dst bound]
    rfl

theorem copyNonoverlapping
    (src : findAllocation id m.allocations =
      some ⟨id, align, mode, storage xs, true⟩)
    (dst : findAllocation 1 m.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (ne : id ≠ 1) (bound : off + xs.length ≤ page.length)
    (small : page.length < 9223372036854775808) :
    execPtrCopyNonoverlapping m (.int .i8 false) ⟨some id, 0, .isize⟩
      ⟨some 1, UInt64.ofNat off, .isize⟩ xs.length =
      .ok (.unit, update m (LeafBuild.write page off xs)) := by
  have diff : Nat.beq id 1 = false :=
    Bool.eq_false_iff.mpr fun h => ne (Nat.eq_of_beq_eq_true h)
  refine Eq.trans ?_ (copy src dst bound small)
  dsimp only [execPtrCopyNonoverlapping, execPtrCopy]
  rw [diff]
  rfl

theorem sliceRef {req : Mutability} {len : Nat}
    (hit : findAllocation id m.allocations =
      some ⟨id, align, mode, storage xs, true⟩)
    (writable : req = .mut → mode = .mut)
    (bound : off + len ≤ xs.length)
    (small : xs.length < 9223372036854775808) :
    refValidInMem m req (.slice (.int .i8 false))
      (.slicePtr ⟨some id, UInt64.ofNat off, .isize⟩ (UInt64.ofNat len)) =
      .ok () := by
  have endLt := Nat.lt_of_le_of_lt bound small
  have pos := address (Nat.lt_of_le_of_lt (Nat.le_add_right off len) endLt)
  have count : len < isizeMaxBytes :=
    Nat.lt_of_le_of_lt (Nat.le_add_left len off) endLt
  have allowed : (req.beq .mut && Nat.blt 0 len && !mode.beq .mut) = false := by
    cases req with
    | shared => rfl
    | «mut» =>
      rw [writable rfl, show (!Mutability.beq .mut .mut) = false from rfl,
        Bool.and_false]
  let v := Val.slicePtr ⟨some id, UInt64.ofNat off, .isize⟩ (UInt64.ofNat len)
  apply refValidInMem_of_sliceCheck (v := v)
  dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck]
  rw [pos, address count, Nat.mul_one, blt_true_of_lt count, hit]
  dsimp only
  rw [inBounds _ _ _ bound, isAligned_zero, allowed]
  change (if !isSliceAllInit (((storage xs).drop off).take len)
    then Except.error FaultKind.undefined else .ok v) = _
  rw [isSliceAllInit_take len _ (isSliceAllInit_drop off _ (plain xs).2)]
  rfl

-- The slice call validates both references before copying. execPtrCopyTb
-- passes this result to tbFinishCopy for the borrow checks and tag updates.
theorem copyFromSlice
    (src : findAllocation id m.allocations =
      some ⟨id, align, mode, storage xs, true⟩)
    (dst : findAllocation 1 m.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (ne : id ≠ 1) (bound : off + xs.length ≤ page.length)
    (small : page.length < 9223372036854775808) :
    execCoreCallOpWithMemOutcome m (.sliceCopyFromSlice (.int .i8 false))
      [(.ref .mut (.slice (.int .i8 false)),
        .slicePtr ⟨some 1, UInt64.ofNat off, .isize⟩ (UInt64.ofNat xs.length)),
       (.ref .shared (.slice (.int .i8 false)),
        .slicePtr ⟨some id, 0, .isize⟩ (UInt64.ofNat xs.length))] .unit =
      .ok .unit (update m (LeafBuild.write page off xs)) := by
  have count := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) bound)
    small
  have source := sliceRef (req := .shared) src (fun h => nomatch h)
    (Nat.le_of_eq (Nat.zero_add xs.length)) count
  rw [show UInt64.ofNat 0 = 0 from rfl] at source
  have dest := sliceRef (req := .mut) dst (fun _ => rfl) bound small
  have dispatch (args : List (MirTy × Val)) :
      execCoreCallOpWithMemOutcome m (.sliceCopyFromSlice (.int .i8 false))
        args .unit = execSliceCopyFromSlice m (.int .i8 false) args .unit := rfl
  rw [dispatch]
  dsimp only [execSliceCopyFromSlice]
  rw [dest, source]
  dsimp only
  rw [Nat.beq_refl, address count, copyNonoverlapping src dst ne bound small]
  rfl

end WriterBytes

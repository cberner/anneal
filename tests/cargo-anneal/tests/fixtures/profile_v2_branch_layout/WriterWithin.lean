-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterBytes
import WriterEntry
import SharedArith
import SharedUse
import Init.Data.List.Nat.TakeDrop

namespace WriterWithin
open Trusted.MirAst Trusted.MirSemantics WriterHeap Anneal.MirWp
open SharedHeap (Found Short)
open WriterEntry (byte slice)
open PageInput (base view storage)
open SharedUse (usize)
open Spec (Bytes word)
open TbTrace (tag)

variable {m : MemoryState} {s : StateTb} {x y : Heap} {page : Bytes}
  {i j k n t : Nat}

private theorem offset (small : n < isizeMaxBytes) :
    (UInt64.ofNat n).toNat = n :=
  toNat_uint64_ofNat_lt (Nat.lt_trans small (by decide))

-- Both addresses come from the same checked reference. Even for an empty
-- range the destination may be at most one past the last byte.
private theorem region
    (hit : findAllocation 1 m.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (order : i ≤ j) (stop : j ≤ page.length)
    (room : k + (j - i) ≤ page.length) (small : page.length < isizeMaxBytes) :
    sliceCopyWithinRegion m byte
      [(slice .mut, view page),
       (.range usize, .range (UInt64.ofNat i) (UInt64.ofNat j)),
       (usize, word k)] .unit =
      .ok (some (⟨some 1, UInt64.ofNat i, .isize⟩,
        ⟨some 1, UInt64.ofNat k, .isize⟩, j - i)) := by
  have valid := WriterBytes.sliceRef (req := .mut) hit (fun _ => rfl)
    (Nat.le_of_eq (Nat.zero_add page.length)) small
  rw [show UInt64.ofNat 0 = 0 from rfl] at valid
  have addr (off : Nat) (bound : off ≤ page.length) :
      ptrAddInMem m 1 base off = .ok ⟨some 1, UInt64.ofNat off, .isize⟩ := by
    have step := ptrAddInMem_u8_of_sliceCheck off
      (sliceCheck_of_refValidInMem valid) (by rw [offset small]; exact bound)
    rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at step
    exact step
  have start := Nat.le_trans order stop
  have dest := Nat.le_trans (Nat.le_add_right _ _) room
  have fits : k < 18446744073709551616 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt dest small) (by decide)
  have bits := Anneal.InitLemmas.bv_toNat_ofNat_of_lt
    (Nat.lt_of_lt_of_le fits (intWidthModulus_le_pow_128 .isize))
  have ok := SharedArith.word_ok fits
  dsimp only [sliceCopyWithinRegion, slice, byte, view, usize, word] at ok ⊢
  rw [ok, valid, show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [offset (Nat.lt_of_le_of_lt start small),
    offset (Nat.lt_of_le_of_lt stop small), offset small,
    Nat.ble_eq_true_of_le order, Nat.ble_eq_true_of_le stop, bits,
    Nat.ble_eq_true_of_le (Nat.le_sub_of_add_le room), addr i start,
    addr k dest]
  rfl

-- Read the whole source from the original page before splicing the bytes.
-- The destination may overlap either end of the source.
private theorem copyBytes
    (hit : findAllocation 1 m.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (src : i + n ≤ page.length)
    (dst : k + ((page.drop i).take n).length ≤ page.length)
    (small : page.length < isizeMaxBytes) :
    execPtrCopy m byte ⟨some 1, UInt64.ofNat i, .isize⟩
        ⟨some 1, UInt64.ofNat k, .isize⟩ n =
      .ok (.unit, WriterBytes.update m
        (LeafBuild.write page k ((page.drop i).take n))) := by
  have start := Nat.le_trans (Nat.le_add_right _ _) src
  have dest := Nat.le_trans (Nat.le_add_right _ _) dst
  have pos := offset (Nat.lt_of_le_of_lt start small)
  have out := offset (Nat.lt_of_le_of_lt dest small)
  have count := Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
    (Nat.lt_of_le_of_lt src small)
  have read : readBytes m ⟨1, i⟩ n 0 =
      .ok (storage ((page.drop i).take n)) := by
    have bound : isInBounds ⟨1, 0, .mut, storage page, true⟩ i n = true := by
      change Nat.ble (i + n) (storage page).length = true
      rw [storage, List.length_map, Nat.ble_eq_true_of_le src]
    rw [readBytes_ok_of_alloc hit rfl bound (isAligned_zero _ _)]
    unfold storage
    rw [List.map_take, List.map_drop]
  have write := WriterBytes.writePage hit dst
  unfold execPtrCopy
  rw [show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [Nat.mul_one, blt_true_of_lt count]
  cases e : Nat.beq n 0 with
  | true =>
    have zero := Nat.eq_of_beq_eq_true e
    subst n
    dsimp only [checkZeroByteCopyPtr]
    rw [hit]
    dsimp only
    have len : (storage page).length = page.length := List.length_map _
    rw [pos, out, len,
      Nat.ble_eq_true_of_le start, Nat.ble_eq_true_of_le dest]
    change writeBytes m ⟨1, k⟩ 0 [] = _ at write
    rw [read, write, List.take_zero, WriterBytes.updateEmpty hit]
    rfl
  | false =>
    have plain (xs : Bytes) : anyByteHasProv (storage xs) = false := by
      induction xs with
      | nil => rfl
      | cons _ _ ih => exact ih
    rw [pos, out, read]
    dsimp only
    rw [plain, write]
    rfl

-- Trimming changes only the ghost path. The interpreter still retags the
-- whole page and protects that fresh writer through both accesses.
private theorem enter (valid : Valid s.mem x) (exclusive : Exclusive x 1 t)
    (found : Found s.mem 1 page.length) (write : WritableAlloc s.mem 1)
    (small : page.length < isizeMaxBytes) :
    ∃ y, tbBeginTransientSliceCall {} {} (x.apply s) (slice .mut) (view page)
        (tag t) [] = .ok (x.frame, y.apply s, tag x.next) ∧
      Valid s.mem y ∧
      Fork (beginHeap (x.trim 1 t)) y 1 .mutable (some x.frame) := by
  have trimmed : Valid s.mem (x.trim 1 t) := cut rules valid found exclusive
  have active : WriterTree.Kind ((x.trim 1 t).path 1) t .mutable := by
    rw [trim_at]
    exact .inr ⟨rfl, rfl, fun _ h => h⟩
  let ⟨y, step, ok, first⟩ :=
    fork (ptr := base) (frame := some x.frame) (mode := .fnEntry)
      (len := page.length) rules (beginFrame trimmed).2 found active
      (fun _ => write) rfl (Nat.le_of_eq (Nat.zero_add _)) true
      (checkFrame valid.frames) rfl rfl
  refine ⟨y, ?_, ok, first⟩
  have retag : tbReborrowVal ((beginHeap x).apply s) (some x.frame)
      .fnEntry true (slice .mut) (view page) (tag t) {} none [] [] =
        .ok (y.apply s, tag x.next) := by
    change tbReborrowOnePtr ((beginHeap x).apply s) (some x.frame)
      .fnEntry true .mutable false base (tag t) {}
        ((UInt64.ofNat page.length).toNat * 1) = _
    rw [offset small, Nat.mul_one]
    exact step
  dsimp only [tbBeginTransientSliceCall, Heap.apply]
  rw [(beginFrame valid).1]
  dsimp only [beginHeap, Heap.apply] at retag ⊢
  rw [retag]

-- Read and write through the same loan. The read preserves the path and
-- the protector stack, so the write can use the original access evidence.
private theorem finish {size : Nat} (valid : Valid s.mem y)
    (found : Found s.mem 1 size)
    (writer : WriterTree.Access (y.path 1) t .write .visitChildrenOfAccessed)
    (src : i + n ≤ size) (dst : k + n ≤ size) (small : size < isizeMaxBytes)
    (tags : ∀ o n, tbClearMemTagsRange 1 o n s.memTags = s.memTags) (m' : MemoryState) :
    ∃ tree, tbFinishCopy (y.apply s) byte ⟨some 1, UInt64.ofNat i, .isize⟩
        ⟨some 1, UInt64.ofNat k, .isize⟩ (tag t) (tag t) n (.ok .unit m') =
        (.ok .unit m', .none, {y with tree}.apply {s with mem := m'}) ∧
      Valid s.mem {y with tree} ∧ Preserves y {y with tree} := by
  unfold tbFinishCopy
  rw [show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [Nat.mul_one]
  cases Nat.beq n 0 with
  | true => exact ⟨y.tree, rfl, valid, Preserves.refl y⟩
  | false =>
    let ⟨r, readStep, tracked, frames, away⟩ :=
      rules.ranged 1 size _ _ (valid.tracks 1 size found) (valid.protected 1)
        t .read .visitChildrenOfAccessed i n
        ⟨writer.start, fun h => nomatch h⟩ src
    have locked : WriterTree.Protected 1 (y.path 1) r := by
      unfold WriterTree.Protected
      rw [frames]
      exact valid.protected 1
    let ⟨w, writeStep, tracked', frames', away'⟩ :=
      rules.ranged 1 size _ _ tracked locked t .write _ k n writer dst
    have same : SharedTree.Same 1 y.tree w :=
      fun a ne => (away' a ne).trans (away a ne)
    refine ⟨w, ?_, valid.preserve found tracked' same (frames'.trans frames)
      rfl rfl rfl⟩
    have clear : tbClearMemTagsRange 1 k n s.memTags = s.memTags :=
      tags _ _
    have addr {off : Nat} (bound : off + n ≤ size) :
        (UInt64.ofNat off).toNat = off :=
      offset (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
        (Nat.lt_of_le_of_lt bound small))
    dsimp only [tbExtractPtrTag?, tag, tbAccessMem, Heap.apply]
    rw [addr src, readStep]
    dsimp only
    rw [addr dst, writeStep]
    dsimp only
    rw [clear]
    rfl

-- The only protector to release is the temporary page writer. Trimming
-- its path back to the caller's tag preserves all older writers.
private theorem leave {tree : MiriTbState}
    (earlier : Short x.tree.frames x.frame)
    (first : Fork (beginHeap (x.trim 1 t)) y 1 .mutable (some x.frame))
    (valid : Valid m {y with tree}) (kept : Preserves y {y with tree}) :
    ∃ result, miriExitCallFrame m tree x.frame = .ok result ∧
      Valid m {y with tree := result} ∧
      Preserves (x.trim 1 t) ({y with tree := result}.trim 1 t) := by
  have stack : tree.frames = ⟨x.frame, [(1, x.next)]⟩ :: x.tree.frames :=
    kept.stack.trans (first.register (tags := []) rfl earlier)
  have noReaders : ∀ a u, (a, u) ∈ [(1, x.next)] → (y.path a).writer u →
      ∀ v, ¬ (y.path a).reader v := by
    intro a u mem _
    cases List.mem_singleton.mp mem
    rw [first.here]
    exact fun _ r => r
  let ⟨result, step, frames, ok, fresh⟩ :=
    WriterExit.exit rules valid stack earlier noReaders
  have paths (a : Nat) :
      let before := (x.trim 1 t).path a
      let after := (y.trim 1 t).path a
      after.tip = before.tip ∧ (∀ u, before.writer u → after.writer u) ∧
        (∀ u, before.reader u → after.reader u) := by
    cases Decidable.em (1 = a) with
    | inl eq =>
      subst a
      rw [trim_at, trim_at, first.here]
      dsimp only [beginHeap]
      rw [trim_at]
      exact ⟨rfl, fun _ h => ⟨.inl h, h.2⟩, fun _ h => h⟩
    | inr ne =>
      rw [trim_away y ne, first.away ne]
      exact ⟨rfl, fun _ h => h, fun _ h => h⟩
  refine ⟨result, step, ok, frames, ?_, fun a => (paths a).1,
    fun a => (paths a).2.1, fun a => (paths a).2.2,
    fun a f => fresh a (kept.fresh a (first.fresh a f))⟩
  change x.frame ≤ y.frame
  rw [first.frameEq]
  exact Nat.le_succ _

-- The receiver is the entire mutable page. The source range [i, j) and
-- destination starting at k can overlap in either direction or be empty.
theorem copyWithin (dstIdx : Nat) (valid : Valid s.mem x)
    (exclusive : Exclusive x 1 t)
    (hit : findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (order : i ≤ j) (stop : j ≤ page.length)
    (room : k + (j - i) ≤ page.length)
    (small : page.length < 9223372036854775808)
    (tags : ∀ o n, tbClearMemTagsRange 1 o n s.memTags = s.memTags) :
    let m' := WriterBytes.update s.mem
      (LeafBuild.write page k ((page.drop i).take (j - i)))
    ∃ y, execCoreCallTb {} dstIdx {} (x.apply s) (.sliceCopyWithin byte)
        [(slice .mut, view page),
         (.range usize, .range (UInt64.ofNat i) (UInt64.ofNat j)),
         (usize, word k)]
        [tag t, .none, .none] .unit [] =
          (.ok .unit m', .none, y.apply {s with mem := m'}) ∧
      Valid m' y ∧ Preserves (x.trim 1 t) (y.trim 1 t) := by
  intro m'
  have src : i + (j - i) ≤ page.length := by
    rw [Nat.add_sub_of_le order]
    exact stop
  have dst : k + ((page.drop i).take (j - i)).length ≤ page.length :=
    Nat.le_trans (Nat.add_le_add_left (List.length_take_le _ _) k) room
  have found : Found s.mem 1 page.length :=
    ⟨_, (CountRoots.miriFindAllocation_eq 1 _).trans hit, rfl,
      List.length_map _⟩
  let ⟨y, start, validY, first⟩ :=
    enter valid exclusive found (WriterEntry.writable hit rfl) small
  have writer : WriterTree.Access (y.path 1) x.next .write
      .visitChildrenOfAccessed := by
    rw [first.here]
    exact ⟨.inl (.inl rfl), fun _ => ⟨.inr rfl, fun _ h => h⟩⟩
  let ⟨tree, effect, good, kept⟩ :=
    finish validY found writer src room small tags m'
  let ⟨result, released, ok, preserved⟩ :=
    leave valid.frames first (WriterBytes.validWrite good hit dst) kept
  refine ⟨{y with tree := result}, ?_, ok, preserved⟩
  have checked := region hit order stop room small
  dsimp only [execCoreCallTb, slice, byte, view] at start checked ⊢
  rw [start]
  dsimp only
  rw [show (y.apply s).mem = s.mem from rfl, checked]
  dsimp only
  rw [copyBytes hit src dst small]
  dsimp only [CoreCallOutcome.ofExcept]
  rw [effect]
  dsimp only [tbEndTransientSliceCall, Heap.apply]
  rw [released]
  rfl

end WriterWithin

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

namespace WriterCopy
open Trusted.MirAst Trusted.MirSemantics WriterHeap
open SharedHeap (Found Short)
open CountRoots (miriFindAllocation_eq)
open Anneal.MirWp (toNat_uint64_ofNat_lt)
open WriterEntry (byte slice ptr)
open TbTrace (tag)
open Spec (Bytes)
open PageInput (storage)

variable {s : StateTb} {x a b : Heap} {id t u size len off : Nat}
  {pos n : UInt64}

-- Both arguments use the same transient frame. Retire the old page
-- aliases before borrowing the destination, leaving the source active.
private theorem enter (valid : Valid s.mem x)
    (exclusive : Exclusive x 1 t) (known : (x.path id).active u)
    (src : Found s.mem id n.toNat) (dst : Found s.mem 1 size)
    (write : WritableAlloc s.mem 1) (ne : id ≠ 1)
    (bound : pos.toNat + n.toNat ≤ size) :
    ∃ a b : Heap,
      tbBeginTransientSliceCall {} {} (x.apply s) (slice .mut)
          (.slicePtr ⟨some 1, pos, .isize⟩ n) (tag t) [] =
        .ok (x.frame, a.apply s, tag x.next) ∧
      tbReborrowVal (a.apply s) (some x.frame) .fnEntry true (slice .shared)
          (.slicePtr (ptr id) n) (tag u) {} none [] [] =
        .ok (b.apply s, tag a.next) ∧
      Valid s.mem b ∧
      Fork (beginHeap (x.trim 1 t)) a 1 .mutable (some x.frame) ∧
      Fork a b id .shared (some x.frame) := by
  have old : Exclusive (beginHeap x) 1 t := by
    refine ⟨exclusive.1, ?_⟩
    intro v lock
    let ⟨f, mem, held⟩ := lock
    cases mem with
    | head => cases held
    | tail _ prior => exact exclusive.2 v ⟨f, prior, held⟩
  let d : PtrVal := ⟨some 1, pos, .isize⟩
  let ⟨a, loaned, va, first⟩ :=
    loan (ptr := d) (frame := some x.frame) (mode := .fnEntry)
      rules (beginFrame valid).2 dst old write rfl bound true
      (checkFrame valid.frames) rfl rfl
  have stack := first.register (tags := []) rfl valid.frames
  have check : miriCheckFrameOpt (some x.frame) a.tree.frames = .ok () := by
    rw [stack]
    exact checkFrame valid.frames
  have active : (a.path id).active u := by
    rw [first.away (Ne.symm ne), trim_away _ (Ne.symm ne)]
    exact known
  let ⟨b, shared, vb, second⟩ :=
    fork (ptr := ptr id) (kind := .shared) (mode := .fnEntry) (len := n.toNat)
      rules va src (.inl ⟨rfl, active⟩) (fun e => nomatch e) rfl
      (Nat.le_of_eq (Nat.zero_add _)) true check rfl rfl
  refine ⟨a, b, ?_, ?_, vb, first, second⟩
  · have retag : tbReborrowVal ((beginHeap x).apply s) (some x.frame)
        .fnEntry true (slice .mut) (.slicePtr d n) (tag t) {} none [] [] =
          .ok (a.apply s, tag x.next) := by
      change tbReborrowOnePtr ((beginHeap x).apply s) (some x.frame)
        .fnEntry true .mutable false d (tag t) {} (n.toNat * 1) = _
      rw [Nat.mul_one]
      exact loaned
    dsimp only [tbBeginTransientSliceCall, Heap.apply]
    rw [(beginFrame valid).1]
    dsimp only [Heap.apply, beginHeap, d] at retag ⊢
    rw [retag]
  · change tbReborrowOnePtr (a.apply s) (some x.frame) .fnEntry true
      .shared false (ptr id) (tag u) {} (n.toNat * 1) = _
    rw [Nat.mul_one]
    exact shared

-- Retain the exact paths through the read and write. Release needs to
-- know that the destination still has no readers.
private theorem accessTree {kind : MiriAccessKind} (valid : Valid s.mem x)
    (found : Found s.mem id size)
    (ok : WriterTree.Access (x.path id) t kind .visitChildrenOfAccessed)
    (room : off + len ≤ size) :
    ∃ tree, tbAccessMem (x.apply s) (some id) (some t) off len kind =
        .ok ({x with tree}.apply s) ∧
      Valid s.mem {x with tree} ∧ Preserves x {x with tree} := by
  let ⟨tree, step, keep, frames, same⟩ := rules.ranged id size _ _
    (valid.tracks id size found) (valid.protected id) t kind _ off len ok room
  refine ⟨tree, ?_, valid.preserve found keep same frames rfl rfl rfl⟩
  dsimp only [tbAccessMem, Heap.apply]
  rw [step]

private theorem finish (valid : Valid s.mem x)
    (src : Found s.mem id len) (dst : Found s.mem 1 size)
    (reader : (x.path id).reader u)
    (writer : WriterTree.Access (x.path 1) t .write .visitChildrenOfAccessed)
    (bound : pos.toNat + len ≤ size)
    (tags : ∀ o n, tbClearMemTagsRange 1 o n s.memTags = s.memTags)
    (m : MemoryState) :
    ∃ tree, tbFinishCopy (x.apply s) byte (ptr id) ⟨some 1, pos, .isize⟩
        (tag u) (tag t) len (.ok .unit m) =
          (.ok .unit m, .none, {x with tree}.apply {s with mem := m}) ∧
      Valid s.mem {x with tree} ∧ Preserves x {x with tree} := by
  unfold tbFinishCopy
  rw [show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [Nat.mul_one]
  cases Nat.beq len 0 with
  | true => exact ⟨x.tree, rfl, valid, Preserves.refl x⟩
  | false =>
    let ⟨r, readStep, vr, kr⟩ :=
      accessTree (off := 0) (kind := .read) valid src
        ⟨.inl (.inr reader), fun h => nomatch h⟩
        (Nat.le_of_eq (Nat.zero_add len))
    let ⟨w, writeStep, vw, kw⟩ := accessTree vr dst writer bound
    refine ⟨w, ?_, vw, kr.trans kw⟩
    dsimp only [tbExtractPtrTag?, tag, ptr]
    rw [show (0 : UInt64).toNat = 0 from rfl, readStep]
    dsimp only
    rw [writeStep]
    have clear : tbClearMemTagsRange 1 pos.toNat len s.memTags = s.memTags :=
      tags _ _
    dsimp only [Heap.apply]
    rw [clear]
    rfl

-- After releasing both protectors, cut the page path back to the
-- caller's writer. The new shared tag lives on a different allocation.
private theorem leave {tree : MiriTbState} {m : MemoryState}
    (earlier : Short x.tree.frames x.frame)
    (first : Fork (beginHeap (x.trim 1 t)) a 1 .mutable (some x.frame))
    (second : Fork a b id .shared (some x.frame))
    (ne : id ≠ 1) (shared : ¬ (b.path id).writer a.next)
    (valid : Valid m {b with tree}) (kept : Preserves b {b with tree}) :
    ∃ result, miriExitCallFrame m tree x.frame = .ok result ∧
      Valid m {b with tree := result} ∧
      Preserves (x.trim 1 t) ({b with tree := result}.trim 1 t) := by
  have stack : tree.frames =
      ⟨x.frame, [(1, x.next), (id, a.next)]⟩ :: x.tree.frames :=
    kept.stack.trans (second.register
      (first.register (tags := []) rfl earlier) earlier)
  have page : b.path 1 = ((x.path 1).cut t).push x.next := by
    rw [second.away ne, first.here]
    change ((x.trim 1 t).path 1).push x.next = _
    rw [trim_at]
  have release : ∀ i v, (i, v) ∈ [(1, x.next), (id, a.next)] →
      (b.path i).writer v → ∀ w, ¬ (b.path i).reader w := by
    intro i v mem
    cases mem with
    | head =>
      rw [page]
      exact fun _ _ h => h
    | tail _ rest =>
      cases List.mem_singleton.mp rest
      exact fun writer => False.elim (shared writer)
  let ⟨result, step, frames, ok, fresh⟩ :=
    WriterExit.exit rules valid stack earlier release
  have paths (i : Nat) :
      ((b.trim 1 t).path i).tip = ((x.trim 1 t).path i).tip ∧
      (∀ v, ((x.trim 1 t).path i).writer v →
        ((b.trim 1 t).path i).writer v) ∧
      (∀ v, ((x.trim 1 t).path i).reader v →
        ((b.trim 1 t).path i).reader v) := by
    cases Decidable.em (1 = i) with
    | inl eq =>
      subst i
      rw [trim_at, trim_at, page]
      exact ⟨rfl, fun _ h => ⟨.inl h, h.2⟩, fun _ h => h⟩
    | inr other =>
      rw [trim_away _ other, trim_away _ other]
      have old : a.path i = x.path i := by
        rw [first.away other]
        exact trim_away _ other _
      cases Decidable.em (id = i) with
      | inl eq =>
        subst i
        rw [second.here, old]
        exact ⟨rfl, fun _ h => h, fun _ h => .inl h⟩
      | inr diff =>
        rw [second.away diff, old]
        exact ⟨rfl, fun _ h => h, fun _ h => h⟩
  refine ⟨result, step, ok, frames, ?_, fun i => (paths i).1,
    fun i => (paths i).2.1, fun i => (paths i).2.2, ?_⟩
  · change x.frame ≤ b.frame
    rw [second.frameEq, first.frameEq]
    exact Nat.le_succ _
  · intro i h
    exact fresh i (kept.fresh i (second.fresh i (first.fresh i h)))

-- The source can be a key, a value, or an encoded offset on the stack.
-- Even an empty copy retags both slices and releases their protectors.
theorem copyFromSlice {page xs : Bytes} {align : Nat} {mode : Mutability}
    (dstIdx : Nat) (valid : Valid s.mem x)
    (exclusive : Exclusive x 1 t) (known : (x.path id).active u)
    (src : findAllocation id s.mem.allocations =
      some ⟨id, align, mode, storage xs, true⟩)
    (dst : findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (ne : id ≠ 1) (bound : off + xs.length ≤ page.length)
    (small : page.length < 9223372036854775808)
    (tags : ∀ o n, tbClearMemTagsRange 1 o n s.memTags = s.memTags) :
    let m' := WriterBytes.update s.mem (LeafBuild.write page off xs)
    ∃ y, execCoreCallTb {} dstIdx {} (x.apply s) (.sliceCopyFromSlice byte)
        [(slice .mut, .slicePtr ⟨some 1, UInt64.ofNat off, .isize⟩
          (UInt64.ofNat xs.length)),
         (slice .shared, .slicePtr (ptr id) (UInt64.ofNat xs.length))]
        [tag t, tag u] .unit [] =
          (.ok .unit m', .none, y.apply {s with mem := m'}) ∧
      Valid m' y ∧ Preserves (x.trim 1 t) (y.trim 1 t) := by
  intro m'
  have lt : off + xs.length < Nat.pow 2 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt bound small) (by decide)
  have count := toNat_uint64_ofNat_lt
    (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) lt)
  have room : (UInt64.ofNat off).toNat + (UInt64.ofNat xs.length).toNat ≤
      page.length := by
    rw [toNat_uint64_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) lt),
      count]
    exact bound
  have pageFound : Found s.mem 1 page.length :=
    ⟨_, (miriFindAllocation_eq _ _).trans dst, rfl, List.length_map _⟩
  have srcFound : Found s.mem id (UInt64.ofNat xs.length).toNat := by
    rw [count]
    exact ⟨_, (miriFindAllocation_eq _ _).trans src, rfl, List.length_map _⟩
  let ⟨a, b, start, borrow, vb, first, second⟩ :=
    enter valid exclusive known srcFound pageFound
      (WriterEntry.writable dst rfl) ne room
  have reader : (b.path id).reader a.next := by
    rw [second.here]
    exact .inr rfl
  have writer : WriterTree.Access (b.path 1) x.next .write
      .visitChildrenOfAccessed := by
    rw [second.away ne, first.here]
    exact ⟨.inl (.inl rfl), fun _ => ⟨.inr rfl, fun _ h => h⟩⟩
  let ⟨tree, effect, good, kept⟩ :=
    finish vb srcFound pageFound reader writer room tags m'
  let ⟨_, shape⟩ := vb.shape srcFound
  let ⟨result, released, ok, preserved⟩ :=
    leave valid.frames first second ne (fun w => shape.separate _ w reader)
      (WriterBytes.validWrite good dst bound) kept
  refine ⟨{b with tree := result}, ?_, ok, preserved⟩
  dsimp only [execCoreCallTb, slice, byte] at start borrow ⊢
  rw [start]
  dsimp only
  rw [borrow]
  dsimp only [execPtrCopyTb]
  rw [show (b.apply s).mem = s.mem from rfl,
    WriterBytes.copyFromSlice src dst ne bound small]
  rw [effect]
  dsimp only [tbEndTransientSliceCall, Heap.apply]
  rw [released]
  rfl

end WriterCopy

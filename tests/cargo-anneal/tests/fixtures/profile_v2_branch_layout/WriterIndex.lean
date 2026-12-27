-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterEntry
import WriterBytes
import WriterSteps

namespace WriterIndex
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp PageInput TbTrace
open WriterHeap
open WriterEntry (byte slice writable)
open SharedUse (usize)
open SharedHeap (Found)

variable {s : StateTb} {x y z : Heap} {page : Spec.Bytes} {t k n : Nat}

private theorem offset {i : Nat} (h : i < isizeMaxBytes) :
    (UInt64.ofNat i).toNat = i :=
  toNat_uint64_ofNat_lt (Nat.lt_trans h (by decide))

private theorem subslice {m : MemoryState}
    (hit : findAllocation 1 m.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (bound : k + n ≤ page.length) (small : page.length < isizeMaxBytes) :
    execCoreCallOpWithMemOutcome m (.sliceIndexRange .mut byte)
      [(slice .mut, view page),
       (.range usize, .range (UInt64.ofNat k) (UInt64.ofNat (k + n)))]
      (slice .mut) = .ok
        (.slicePtr ⟨some 1, UInt64.ofNat k, .isize⟩ (UInt64.ofNat n)) m := by
  have valid := WriterBytes.sliceRef (req := .mut) hit (fun _ => rfl)
    (Nat.le_of_eq (Nat.zero_add page.length)) small
  rw [show UInt64.ofNat 0 = 0 from rfl] at valid
  have start := Nat.le_add_right k n
  have hi := Nat.lt_of_le_of_lt bound small
  have add := ptrAddInMem_u8_of_sliceCheck k (sliceCheck_of_refValidInMem valid)
    (by rw [offset small]; exact Nat.le_trans start bound)
  change execSliceSubsliceOutcome m .mut .mut byte base
    (UInt64.ofNat page.length) (UInt64.ofNat k).toNat
    (UInt64.ofNat (k + n)).toNat = _
  unfold execSliceSubsliceOutcome
  rw [offset hi, offset (Nat.lt_of_le_of_lt start hi),
    ite_bool_false (b := !(isSizedNoRefV2Ty byte || isSharedRecord byte &&
      Mutability.beq .mut .shared && Mutability.beq .mut .shared)) rfl,
    ite_bool_false (b := Mutability.beq .mut .shared &&
      Mutability.beq .mut .mut) rfl, valid]
  dsimp only
  rw [offset small, Nat.ble_eq_true_of_le start, Nat.ble_eq_true_of_le bound,
    show layoutOfTyV2 byte = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [add]
  dsimp only
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add,
    Nat.add_sub_cancel_left]
  rfl

private theorem retagSlice {st st' : StateTb} {frame : Option Nat}
    {mode : MiriRetagMode} {writes : Bool} {p : PtrVal} {a b : TbTagVal}
    (small : n < isizeMaxBytes)
    (step : tbReborrowOnePtr st frame mode writes .mutable false p a {} n =
      .ok (st', b)) :
    tbReborrowVal st frame mode writes (slice .mut)
      (.slicePtr p (UInt64.ofNat n)) a {} none [] = .ok (st', b) := by
  change tbReborrowOnePtr st frame mode writes .mutable false p a {}
    ((UInt64.ofNat n).toNat * 1) = _
  rw [offset small, Nat.mul_one, step]

-- The entry protector covers the entire receiver even when the requested
-- range is empty. Its frame starts empty, so the caller still has exclusive
-- access through `t` when the interpreter creates the first loan.
private theorem protectPage (valid : Valid s.mem x)
    (found : Found s.mem 1 page.length) (old : Exclusive x 1 t)
    (write : WritableAlloc s.mem 1) (small : page.length < isizeMaxBytes) :
    ∃ y, tbBeginTransientSliceCall {} {} (x.apply s) (slice .mut) (view page)
        (tag t) [] = .ok (x.frame, y.apply s, tag x.next) ∧
      Valid s.mem y ∧
      Fork ((beginHeap x).trim 1 t) y 1 .mutable (some x.frame) := by
  have exclusive : Exclusive (beginHeap x) 1 t := by
    refine ⟨old.1, ?_⟩
    intro u lock
    let ⟨f, mem, protectedTag⟩ := lock
    cases mem with
    | head => cases protectedTag
    | tail _ hf => exact old.2 u ⟨f, hf, protectedTag⟩
  let ⟨y, step, ok, first⟩ :=
    loan (frame := some x.frame) (mode := .fnEntry) (ptr := base)
      (len := page.length) rules (beginFrame valid).2 found exclusive write rfl
      (Nat.le_of_eq (Nat.zero_add _)) true (checkFrame valid.frames) rfl rfl
  refine ⟨y, ?_, ok, first⟩
  have retag := retagSlice small step
  dsimp only [tbBeginTransientSliceCall, Heap.apply]
  rw [(beginFrame valid).1]
  dsimp only [beginHeap, Heap.apply, view] at retag ⊢
  rw [retag]

-- Only the receiver has a protector in this frame. Releasing it leaves
-- the unprotected result at the tip of the writer path.
private theorem finish {size : Nat} (valid : Valid s.mem x)
    (found : Found s.mem 1 size) (old : Exclusive x 1 t)
    (first : Fork ((beginHeap x).trim 1 t) y 1 .mutable (some x.frame))
    (second : Fork y z 1 .mutable none) (validZ : Valid s.mem z) (v : Val) :
    ∃ w, tbEndTransientSliceCall x.frame (.ok v s.mem, tag y.next, z.apply s) =
        (.ok v s.mem, tag y.next, w.apply s) ∧
      Valid s.mem w ∧ Exclusive w 1 y.next ∧
      Preserves (x.trim 1 t) (w.trim 1 t) ∧ t ≤ y.next := by
  have stack : z.tree.frames = ⟨x.frame, [(1, x.next)]⟩ :: x.tree.frames :=
    second.stack.trans (first.register (tags := []) rfl valid.frames)
  have noReaders : ∀ i u, (i, u) ∈ [(1, x.next)] → (z.path i).writer u →
      ∀ r, ¬ (z.path i).reader r := by
    intro i u mem _
    cases List.mem_singleton.mp mem
    rw [second.here]
    exact fun _ r => r
  let ⟨tree, exit, popped, ok, fresh⟩ :=
    WriterExit.exit rules validZ stack valid.frames noReaders
  let w := {z with tree}
  have here : w.path 1 = (((x.path 1).cut t).push x.next).push y.next := by
    dsimp only [w]
    rw [second.here, first.here, trim_at]
    rfl
  have keep (u : Nat) (h : (x.path 1).writer u ∧ u ≤ t) :
      (w.path 1).writer u := by
    rw [here]
    exact .inl (.inl h)
  have tip : (w.path 1).tip = y.next := by
    rw [here]
    rfl
  let ⟨_, shape⟩ := ok.shape found
  have le : t ≤ y.next := tip ▸ shape.last t (keep t ⟨old.1, Nat.le_refl _⟩)
  have exclusive : Exclusive w 1 y.next := by
    refine ⟨tip ▸ shape.tip, ?_⟩
    intro u lock
    have prev : Protects x.tree.frames 1 u := popped ▸ lock
    have prior := old.2 u prev
    exact ⟨keep u prior, Nat.le_trans prior.2 le⟩
  have paths (i : Nat) :
      let a := (x.trim 1 t).path i
      let b := (w.trim 1 t).path i
      b.tip = a.tip ∧ (∀ u, a.writer u → b.writer u) ∧
        (∀ u, a.reader u → b.reader u) := by
    cases Decidable.em (1 = i) with
    | inl eq =>
      rw [← eq, trim_at, trim_at]
      exact ⟨rfl, fun u h => ⟨keep u h, h.2⟩, fun _ h => h⟩
    | inr ne =>
      rw [trim_away w ne, trim_away x ne]
      dsimp only [w]
      rw [second.away ne, first.away ne, trim_away _ ne]
      exact ⟨rfl, fun _ h => h, fun _ h => h⟩
  have frame : x.frame ≤ w.frame := by
    dsimp only [w]
    rw [second.frameEq, first.frameEq]
    exact Nat.le_succ _
  refine ⟨w, ?_, ok, exclusive, ⟨popped, frame, fun i => (paths i).1,
    fun i => (paths i).2.1, fun i => (paths i).2.2,
    fun i f => fresh i (second.fresh i (first.fresh i f))⟩, le⟩
  dsimp only [tbEndTransientSliceCall, Heap.apply]
  rw [exit]

-- The caller can reborrow through `u` or retire the subslice by trimming
-- back to `t`. Trimming changes only the proof's record of usable tags.
theorem sliceIndexRange (dst : Nat) (valid : Valid s.mem x)
    (old : Exclusive x 1 t)
    (hit : findAllocation 1 s.mem.allocations =
      some ⟨1, 0, .mut, storage page, true⟩)
    (bound : k + n ≤ page.length) (small : page.length < 9223372036854775808) :
    ∃ y u, execCoreCallTb {} dst {} (x.apply s) (.sliceIndexRange .mut byte)
        [(slice .mut, view page),
         (.range usize, .range (UInt64.ofNat k) (UInt64.ofNat (k + n)))]
        [tag t, .none] (slice .mut) [] =
        (.ok (.slicePtr ⟨some 1, UInt64.ofNat k, .isize⟩ (UInt64.ofNat n))
          s.mem, tag u, y.apply s) ∧
      Valid s.mem y ∧ Exclusive y 1 u ∧
      Preserves (x.trim 1 t) (y.trim 1 t) ∧ t ≤ u := by
  have found : Found s.mem 1 page.length :=
    ⟨_, (CountRoots.miriFindAllocation_eq 1 _).trans hit, rfl,
      List.length_map _⟩
  have write := writable hit rfl
  let ⟨y, start, validY, first⟩ := protectPage valid found old write small
  have active : WriterTree.Kind (y.path 1) x.next .mutable := by
    rw [first.here]
    exact .inr ⟨rfl, rfl, fun _ r => r⟩
  let p : PtrVal := ⟨some 1, UInt64.ofNat k, .isize⟩
  have hi := Nat.lt_of_le_of_lt bound small
  have room : p.offsetBytes.toNat + n ≤ page.length := by
    dsimp only [p]
    rw [offset (Nat.lt_of_le_of_lt (Nat.le_add_right k n) hi)]
    exact bound
  let ⟨z, step, validZ, second⟩ :=
    fork (mode := .default_) (frame := none) (ptr := p) rules validY found
      active (fun _ => write) rfl room false rfl rfl rfl
  have borrow := retagSlice (Nat.lt_of_le_of_lt (Nat.le_add_left n k) hi) step
  let ⟨w, done, post⟩ := finish valid found old first second validZ
    (.slicePtr p (UInt64.ofNat n))
  have result := subslice hit bound small
  refine ⟨w, y.next, ?_, post⟩
  dsimp only [execCoreCallTb, slice, view, lookupLocalFacts, p]
    at start result borrow ⊢
  rw [start]
  dsimp only
  rw [show (y.apply s).mem = s.mem from rfl, result]
  dsimp only
  rw [show { y.apply s with mem := s.mem } = y.apply s from rfl, borrow]
  exact done

end WriterIndex

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafPlan
import LeafTemp
import WriterCompare
import WriterLive

namespace LeafCheckWidths
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open LeafContext LeafState WriterHeap
open LeafWidth (Field)
open LeafArgument (input)
open LeafPlan (Attempt)
open LeafSlots (head checks dead blank tags tail initial)
open WriterSpill (pointer)
open WriterCompare (WordAt pair pairTags)
open SharedArith (binary word_ok)

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap} {i j n t u : Nat}

-- Each width check occupies six blocks and 23 locals. The last nine
-- locals belong to the untaken assertion failure path.
private abbrev start : Field → Nat
  | .key => 0
  | .value => 6

private abbrev slots (f : Field) (a : Entry) (ls : Slots) :=
  let group := ls ++ ([blank, slot .unit, blank] ++
    List.replicate 6 (slot .unit))
  match f with
  | .key => head a ++ (group ++ (checks ++ tail))
  | .value => head a ++ (checks ++ (group ++ tail))

private abbrev firstLocal : Field → Nat
  | .key => 4
  | .value => 27

-- Block 6 first discards the result of the key check.
private abbrev mentionIdx : Field → Nat
  | .key => 1
  | .value => 2

private abbrev discriminant (b : Bool) :=
  Val.scalar ⟨.isize, true, BitVec.ofNat 128 b.toNat⟩

private abbrev active (f : Field) (a : Entry) :=
  (initial a).set (firstLocal f) (slot .unit)

private abbrev tested (f : Field) (a : Entry) (b : Bool) :=
  (active f a).set (firstLocal f + 1) (slot (discriminant b))

private theorem checked (b : Bool) :
    checkValV2 (discriminant b) (.int .isize true) = true := by
  cases b <;> rfl

private theorem readDiscriminant (f : Field)
    (h : Running d (some a) d.page s x) (tip : (x.path 1).tip = 2)
    (next : ∀ y, Running d (some a) d.page s y → (y.path 1).tip = 2 →
      LeafPlan.run d a s y (start f) (mentionIdx f + 2)
        (tested f a (f.width d).isSome)) :
    LeafPlan.run d a s x (start f) (mentionIdx f) (active f a) := by
  let field := f
  cases f <;> (
    refine LeafWidth.mention h.ready field rfl rfl rfl rfl rfl rfl rfl rfl ?_
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafWidth.discriminant h.ready (h.live tip) field rfl rfl rfl)
      (checked _) (LeafSlice.putLive rfl rfl) rfl ?_
    intro y valid grows _
    exact next y (h.extend valid grows) ((grows.tip 1).trans tip))

private noncomputable abbrev spill (i n : Nat) :=
  WriterSpill.allocation i ⟨8, 3⟩ (LeafRecord.wordBytes n)

-- Blocks 2 and 8 move the references into a tuple, copy its fields and
-- load the two words. Track slots and tags just before the tuple
-- assignment, the projection sequence and the equality test.
private abbrev borrowed (f : Field) (a : Entry) (i j : Nat) :=
  slots f a ([slot .unit, blank, .indirect ⟨i, 0⟩, slot .unit, blank,
    slot (.ptr (pointer i)), slot (.ptr (pointer j)), .indirect ⟨j, 0⟩] ++
    dead 6)

private abbrev borrowedTags (f : Field) (t u : Nat) :=
  let i := firstLocal f
  (tags.set (i + 5) (tag t)).set (i + 6) (tag u)

private abbrev paired (f : Field) (a : Entry) (i j : Nat) :=
  slots f a ([slot .unit, blank, .indirect ⟨i, 0⟩, slot .unit,
    slot (pair (pointer i) (pointer j)), .dead, .dead, .indirect ⟨j, 0⟩] ++
    dead 6)

private abbrev pairedTags (f : Field) (k : Nat) :=
  tags.set (firstLocal f + 4) (pairTags k (k + 1))

private abbrev loaded (f : Field) (a : Entry) (i j n : Nat) :=
  let p := pointer i
  let q := pointer j
  slots f a [slot .unit, blank, .indirect ⟨i, 0⟩, slot .unit,
    slot (pair p q), .dead, .dead, .indirect ⟨j, 0⟩, .dead, slot (.ptr p),
    slot (.ptr q), blank, slot (word n), slot (word n)]

private abbrev loadedTags (f : Field) (k t u : Nat) :=
  let i := firstLocal f
  ((pairedTags f k).set (i + 9) (tag t)).set (i + 10) (tag u)

private theorem bothRetired {l r : Allocation} (ne : r.allocId ≠ l.allocId) :
    ∀ b, b ∈ replaceAllocation (retired l)
      (replaceAllocation (retired r) [l, r]) → b.live = false := by
  intro b mem
  simp only [replaceAllocation, retired, SharedBorrow.beq_false (Ne.symm ne),
    Nat.beq_refl, ite_true, Bool.false_eq_true, ite_false] at mem
  cases mem with
  | head => rfl
  | tail _ rest =>
    cases List.mem_singleton.mp rest
    rfl

-- The length slot dies first. Its deallocation must preserve the root
-- needed by StorageDead on the width slot.
private theorem release (f : Field) (k : Nat)
    (h : Running d (some a) d.page s x [spill i n, spill j n])
    (ne : j ≠ i) (lo : 4 < i) (hi : 4 < j)
    (left : Held x s (spill i n) t) (right : Held x s (spill j n) u)
    (next : ∀ st y, Running d (some a) d.page st y → (y.path 1).tip = 2 →
      LeafPlan.run d a st y (start f + 6) 1 (initial a)) :
    LeafPlan.run d a s x (start f + 3) 6 (paired f a i j)
      (pairedTags f k) := by
  have goneBoth := bothRetired (l := spill i n) (r := spill j n) ne
  cases f <;> (
    refine h.dead right rfl rfl hi rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _) ?_
    intro y hy xy
    have held := left.keepOther right ne xy
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl rfl
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine hy.dead held rfl rfl lo rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _) ?_
    intro z hz _
    let ⟨ok, tip⟩ := (hz.collect goneBoth).resetPage
    exact steps 2 rfl (next (dispose (dispose s (spill j n)) (spill i n))
      (z.trim 1 2) ok tip))

private theorem branchEqual (f : Field) (k l r : Nat) (fit : n < 2 ^ 64)
    (next : LeafPlan.run d a s x (start f + 3) 6 (paired f a i j)
      (pairedTags f k)) :
    LeafPlan.run d a s x (start f + 2) 15 (loaded f a i j n)
      (loadedTags f k l r) := by
  have equal := SharedArith.eq fit fit
  rw [decide_eq_true (Eq.refl n)] at equal
  cases f <;> (
    refine TbTrace.assign rfl rfl rfl rfl rfl (binary rfl rfl equal)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    -- The true edge discards the operands and both projected references.
    refine steps 3 rfl ?_
    dsimp only [advance, jump, WriterHeap.Heap.apply]
    refine steps 3 rfl ?_
    dsimp only [advance, jump, WriterHeap.Heap.apply]
    exact steps 1 rfl next)

-- Once the two references have moved into the tuple, each projection
-- receives its own tag. The two loads use those tags in operand order.
private theorem operands (f : Field) (k : Nat)
    (l : WordAt s.mem i 0 n) (r : WordAt s.mem j 0 n) (ok : Valid s.mem x)
    (p : (x.path i).reader k) (q : (x.path j).reader (k + 1))
    (next : ∀ y m, Valid s.mem y → Preserves x y →
      LeafPlan.run d a s y (start f + 2) 15 (loaded f a i j n)
        (loadedTags f k x.next m)) :
    LeafPlan.run d a s x (start f + 2) 6 (paired f a i j)
      (pairedTags f k) := by
  cases f <;> (
    refine steps 1 rfl ?_
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (WriterCompare.useField l ok (.inr p) rfl rfl rfl rfl rfl)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro w vw xw fst
    refine steps 1 rfl ?_
    refine WriterSteps.read (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (WriterCompare.useField r vw (xw.keep (.inr q)) rfl rfl rfl
        rfl rfl) rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro y vy wy snd
    refine steps 2 rfl ?_
    refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (WriterCompare.deref l vy (wy.keep (.inr fst)) rfl rfl rfl)
      l.checked (LeafSlice.putLive rfl rfl) rfl ?_
    intro b vb yb _
    refine steps 1 rfl ?_
    refine WriterSteps.read (x := b) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (WriterCompare.deref r vb (yb.keep (.inr snd)) rfl rfl rfl)
      r.checked (LeafSlice.putLive rfl rfl) rfl ?_
    intro c vc bc _
    exact next c w.next vc (((xw.trans wy).trans yb).trans bc))

private theorem compare (f : Field)
    (h : Running d (some a) d.page s x [spill i n, spill j n])
    (fit : n < 2 ^ 64) (ne : j ≠ i) (lo : 4 < i) (hi : 4 < j)
    (left : Held x s (spill i n) t) (right : Held x s (spill j n) u)
    (ltag : (x.path i).reader (t + 1)) (rtag : (x.path j).reader (u + 1))
    (next : ∀ st y, Running d (some a) d.page st y → (y.path 1).tip = 2 →
      LeafPlan.run d a st y (start f + 6) 1 (initial a)) :
    LeafPlan.run d a s x (start f + 2) 2 (borrowed f a i j)
      (borrowedTags f (t + 1) (u + 1)) := by
  have l := WordAt.spill left.lookup fit
  have r := WordAt.spill right.lookup fit
  let frame := SharedFrame.Stack.frame {id := 1} 1 (start f + 2) 2
    (borrowed f a i j) (borrowedTags f (t + 1) (u + 1))
  let ⟨z, vz, xz, p, q, step⟩ := WriterCompare.aggregate
    (s := {s with frames := [frame]}) l r h.valid (.inr ltag) (.inr rtag)
  have rest : LeafPlan.run d a s z (start f + 2) 6
      (paired f a i j) (pairedTags f x.next) := by
    refine operands f x.next l r vz p q ?_
    intro c m vc zc
    have kept := xz.trans zc
    exact branchEqual f x.next z.next m fit
      (release f x.next (h.extend vc kept) ne lo hi
        (left.extend kept) (right.extend kept) next)
  cases f <;> (
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (step (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl)))
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    exact steps 3 rfl rest)

-- The plan equates the width with the slice length. Spill that word twice
-- and keep the first reader live across the call and the second spill.
private theorem fixed (f : Field)
    (h : Running d (some a) d.page s x) (tip : (x.path 1).tip = 2)
    (width : f.width d = some (input f a).length)
    (small : (input f a).length < 9223372036854775808)
    (next : ∀ st y, Running d (some a) d.page st y → (y.path 1).tip = 2 →
      LeafPlan.run d a st y (start f + 6) 1 (initial a)) :
    LeafPlan.run d a s x (start f) (mentionIdx f + 2) (tested f a true) := by
  have fit : (input f a).length < 2 ^ 64 := Nat.lt_trans small (by decide)
  let field := f
  cases f <;> (
    refine steps 2 rfl ?_
    refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafWidth.payload h.ready (h.live tip) field width rfl rfl rfl)
      (word_ok fit) (LeafSlice.putLive rfl rfl) rfl ?_
    intro y vy xy _
    refine steps 3 rfl ?_
    refine (h.extend vy xy).hold (.word fit) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl (LeafSlice.setLive rfl _)
      (LeafSlice.setLive rfl _) rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro z first
    have hz := first.running
    let st := WriterSpill.state s y.next ⟨8, 3⟩
      (LeafRecord.wordBytes (input field a).length)
    refine steps 3 rfl ?_
    refine WriterSteps.read (x := z) (m := st.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafArgument.borrow hz field small rfl rfl rfl)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro w vw zw reader
    refine WriterSteps.call (x := w) (m := st.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl) rfl rfl rfl
      (LeafArgument.length (hz.extend vw zw) field small reader _)
      (word_ok fit) (LeafSlice.putLive rfl rfl) ?_
    intro b vb wb
    refine steps 1 rfl ?_
    have kept := zw.trans wb
    refine (hz.extend vb kept).hold (.word fit) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl (LeafSlice.setLive rfl _)
      (LeafSlice.setLive rfl _) rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro c second
    have ne : st.mem.nextAllocId ≠ s.mem.nextAllocId :=
      Nat.ne_of_gt (Nat.lt_succ_self _)
    have left := second.other (first.held.extend kept) ne
    have readable : (c.path s.mem.nextAllocId).reader (y.next + 1) := by
      rw [WriterSpill.path_away second.forked ne]
      exact kept.reader _ _ first.reader
    let st' := WriterSpill.state st b.next ⟨8, 3⟩
      (LeafRecord.wordBytes (input field a).length)
    exact compare (s := st') (x := c) (i := s.mem.nextAllocId)
      (j := st.mem.nextAllocId) (t := y.next) (u := b.next)
      field second.running fit ne h.next hz.next left second.held
      readable second.reader next)

private theorem check (f : Field)
    (h : Running d (some a) d.page s x) (tip : (x.path 1).tip = 2)
    (p : Attempt d a)
    (next : ∀ st y, Running d (some a) d.page st y → (y.path 1).tip = 2 →
      LeafPlan.run d a st y (start f + 6) 1 (initial a)) :
    LeafPlan.run d a s x (start f) (mentionIdx f) (active f a) := by
  refine readDiscriminant f h tip ?_
  intro y hy ty
  cases width : f.width d with
  | none =>
    -- No payload to compare. Assign unit and discard the result.
    cases f <;> exact steps 4 rfl (next s y hy ty)
  | some n =>
    have same : n = (input f a).length := by
      cases f with
      | key => exact p.key.width width
      | value => exact p.value.width width
    rw [same] at width
    refine fixed f hy ty width ?_ next
    cases f with
    | key => exact p.keySmall
    | value => exact p.valueSmall

/-- At the first place mention, StorageLive has initialized local 4. -/
theorem afterStorageLive (h : Running d (some a) d.page s x)
    (tip : (x.path 1).tip = 2) (p : Attempt d a)
    (next : ∀ u y, Running d (some a) d.page u y → (y.path 1).tip = 2 →
      LeafPlan.run d a u y 12 1 (initial a)) :
    LeafPlan.run d a s x 0 1 ((initial a).set 4 (slot .unit)) := by
  refine check (s := s) .key h tip p ?_
  intro u y hy ty
  exact steps 1 rfl (check (s := u) .value hy ty p next)

/-- Both width checks restore the entry slots and the page tag at bb12:1.
Each fixed-width check leaves two retired allocations in memory. -/
theorem run (h : Running d (some a) d.page s x) (tip : (x.path 1).tip = 2)
    (p : Attempt d a)
    (next : ∀ u y, Running d (some a) d.page u y → (y.path 1).tip = 2 →
      LeafPlan.run d a u y 12 1 (initial a)) :
    LeafPlan.run d a s x 0 0 (initial a) := by
  exact steps 1 rfl (afterStorageLive (s := s) h tip p next)

end LeafCheckWidths

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafKeyEnd
import LeafPanicking
import LeafReturn
import LeafSlots
import LeafTemp
import WriterCompare

namespace LeafDrop
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open LeafContext LeafInput LeafMir LeafCall LeafState WriterHeap
open SharedArith WriterCompare
open LeafSlots (blank dead)
open LeafPanicking (tags)

variable {d : Data} {s : StateTb} {x : Heap}

private abbrev runsFrom (d : Data) (s : StateTb) (x : Heap)
    (pc stmt : Nat) (ls : Slots) (ts : TbTrace.Tags := tags) :=
  Runs (api 2) tbProgramMeta (LeafStart.post (cm none d.page d.bs))
    (atFrame s {id := 1} x 2 pc stmt ls ts)

-- The switch consumes the flag in local 2. The first assertion leaves
-- locals 3 through 11 dead before the second one opens local 21.
private abbrev afterCount : Slots :=
  [slot .unit, slot (.ptr builder), blank] ++ dead 9 ++
    [blank, slot .unit, blank] ++ List.replicate 7 (slot .unit)

private abbrev assertionTail : Slots :=
  dead 5 ++ [blank, slot .unit, blank] ++ List.replicate 6 (slot .unit) ++
    List.replicate 4 blank

private abbrev unusedFrom29 : Slots := dead 5 ++ [blank] ++ assertionTail

private abbrev beforeSection : Slots :=
  afterCount ++ List.replicate 5 blank ++ [.dead, blank] ++ unusedFrom29

-- The first assertion borrows two fields of the same receiver. The
-- aggregate and both field copies retag these references before use.
private theorem checkCount (h : Running d none d.page s x)
    (tip : (x.path 1).tip = 2) (count : d.index = d.count)
    (next : ∀ y, Running d none d.page s y → (y.path 1).tip = 2 →
      runsFrom d s y 3 14 beforeSection) :
    runsFrom d s x 1 0 LeafPanicking.slots := by
  have live := h.live tip
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.borrowWritten h.ready live rfl rfl rfl) rfl rfl rfl ?_
  intro a va xa written
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.borrowCount h.ready (live.extend va xa) rfl rfl rfl)
    rfl rfl rfl ?_
  intro b vb ab total
  have ready := h.ready
  have l : WordAt s.mem 2 64 d.index :=
    ⟨_, ready.found, rfl, Nat.le_of_eq ready.stored.length.symm, rfl,
      ready.stored.written⟩
  have r : WordAt s.mem 2 48 d.count :=
    ⟨_, ready.found, rfl, Nat.le_trans (show 56 ≤ 72 by decide)
      (Nat.le_of_eq ready.stored.length.symm), rfl, ready.stored.count⟩
  let ls := [slot .unit, slot (.ptr builder), blank, slot .unit, blank,
    slot (.ptr (SharedSteps.ptr 64)), slot (.ptr (SharedSteps.ptr 48))] ++
    LeafPanicking.slots.drop 7
  let ts := (tags.set 5 (tag x.next)).set 6 (tag a.next)
  let st := atFrame s {id := 1} b 2 2 6 ls ts
  let ⟨c, vc, bc, left, right, step⟩ := aggregate (s := st) l r vb
    (ab.keep (.inr written)) (.inr total)
  refine TbTrace.assign rfl rfl rfl rfl rfl (step rfl) rfl rfl rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := c) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (useField l vc (.inr left) rfl rfl rfl rfl rfl) rfl rfl rfl ?_
  intro y vy cy first
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (useField r vy (cy.keep (.inr right)) rfl rfl rfl rfl rfl)
    rfl rfl rfl ?_
  intro z vz yz second
  refine steps 2 rfl ?_
  refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (deref l vz (yz.keep (.inr first)) rfl rfl rfl) l.checked rfl rfl ?_
  intro u vu zu _
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := u) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (deref r vu (zu.keep (.inr second)) rfl rfl rfl)
    r.checked rfl rfl ?_
  intro v vv uv _
  have small : d.count < 2 ^ 64 := Nat.lt_trans h.stored.narrow (by decide)
  have same := SharedArith.eq (Nat.lt_of_le_of_lt h.stored.bound small) small
  rw [decide_eq_true count] at same
  refine TbTrace.assign rfl rfl rfl rfl rfl (binary rfl rfl same) rfl rfl rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  have xv := xa.trans (ab.trans (bc.trans (cy.trans (yz.trans (zu.trans uv)))))
  exact next v (h.extend vv xv) ((xv.tip _).trans tip)

private abbrev beforeHold (d : Data) : Slots :=
  afterCount ++ [blank, blank, slot (word d.layout.values.base)] ++
    dead 3 ++ [blank] ++ unusedFrom29

-- The first operand of the second assertion is the end of the entire
-- reserved key region. Its bound follows from the last written key.
private theorem sectionEnd (h : Running d none d.page s x)
    (tip : (x.path 1).tip = 2) (fit : d.layout.values.base < 2 ^ 64)
    (next : ∀ y, Running d none d.page s y → (y.path 1).tip = 2 →
      runsFrom d s y 6 3 (beforeHold d)) :
    runsFrom d s x 3 14 beforeSection := by
  change keyStart d.c d.count + d.budget < 2 ^ 64 at fit
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) fit
  have live := h.live tip
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.reborrow h.ready live rfl rfl rfl) rfl rfl rfl ?_
  intro a va xa receiver
  refine LeafCall.invoke h.accessible (live.extend va xa) (.inr receiver)
    (LeafSection.run h.ready) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl ?_
  intro b vb ab
  refine steps 2 rfl ?_
  refine WriterSteps.read (x := b) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.readBudget h.ready (live.extend vb (xa.trans ab))
      rfl rfl rfl) (word_ok h.stored.budget) rfl rfl ?_
  intro y vy budget _
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start h.stored.budget fit)) (pair_ok fit) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fit) rfl rfl ?_
  refine steps 2 rfl ?_
  have xy := xa.trans (ab.trans budget)
  exact next y (h.extend vy xy) ((xy.tip _).trans tip)

private noncomputable abbrev temp (d : Data) (i : Nat) :=
  WriterSpill.allocation i ⟨8, 3⟩ (LeafRecord.wordBytes d.layout.values.base)

private noncomputable abbrev promoted (d : Data) (s : StateTb) (t : Nat) :=
  WriterSpill.state s t ⟨8, 3⟩ (LeafRecord.wordBytes d.layout.values.base)

private abbrev heldSlots (i : Nat) : Slots :=
  afterCount ++ [blank, slot (.ptr (WriterSpill.pointer i)),
    .indirect ⟨i, 0⟩] ++ dead 3 ++ [blank]

private abbrev returned (d : Data) (i : Nat) : Slots :=
  heldSlots i ++ [blank, slot (word d.layout.values.base)] ++ dead 3 ++
    [blank] ++ assertionTail

variable {i j t u : Nat}

-- Local 24 stays indirect across key_end. The call preserves both the
-- writer for this allocation and the reader in local 23.
private theorem keyEnd (h : Running d none d.page s x [temp d i])
    (tip : (x.path 1).tip = 2) (pos : 0 < d.count)
    (last : LeafEnds.Endpoint d d.layout.keys (d.count - 1))
    (eq : d.layout.keys.endAt d.page (d.count - 1) = d.layout.values.base)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      runsFrom d s y 8 2 (returned d i) (tags.set 23 (tag t))) :
    runsFrom d s x 6 4 (heldSlots i ++ unusedFrom29) (tags.set 23 (tag t)) := by
  have count : d.count < 2 ^ 64 := Nat.lt_trans h.stored.narrow (by decide)
  have small := Nat.lt_of_le_of_lt (Nat.sub_le d.count 1) count
  have live := h.live tip
  refine steps 3 rfl ?_
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.reborrow h.ready live rfl rfl rfl) rfl rfl rfl ?_
  intro a va xa receiver
  refine steps 2 rfl ?_
  refine WriterSteps.read (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafScalar.readCount h.ready (live.extend va xa) rfl rfl rfl)
    (word_ok count) rfl rfl ?_
  intro b vb ab _
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (sub count (by decide) pos)) (pair_ok small) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  refine steps 1 rfl ?_
  have key := LeafKeyEnd.run ⟨h.ready, h.backing⟩ last
  rw [eq] at key
  refine LeafCall.invoke h.accessible (live.extend vb (xa.trans ab))
    (ab.keep (.inr receiver)) key rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl ?_
  intro y vy called
  refine steps 2 rfl ?_
  exact next y vy (xa.trans (ab.trans called))

private abbrev compared (i j : Nat) : Slots :=
  afterCount ++ [slot (pair (WriterSpill.pointer i) (WriterSpill.pointer j)),
    .dead, .indirect ⟨i, 0⟩] ++ dead 3 ++
    [blank, .dead, .indirect ⟨j, 0⟩] ++ dead 3 ++ [blank] ++ assertionTail

-- Rust retires the spills in reverse order. The allocation list retains
-- both dead entries in creation order, outside the returned caller image.
private theorem cleanup {v : Nat} (h : Running d none d.page s x
    [temp d i, temp d j]) (a : Held x s (temp d i) t)
    (b : Held x s (temp d j) u) (hi : 2 < i) (hj : 2 < j) (ne : j ≠ i) :
    runsFrom d s x 9 6 (compared i j) (tags.set 22 (pairTags v (v + 1))) := by
  refine h.dead b rfl rfl hj rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro y hy keep
  refine hy.dead (a.keepOther b ne keep) rfl rfl hi
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z hz _
  have both : replaceAllocation (retired (temp d i))
      (replaceAllocation (retired (temp d j)) [temp d i, temp d j]) =
      [retired (temp d i), retired (temp d j)] := by
    simp only [replaceAllocation, retired, temp, WriterSpill.allocation,
      SharedBorrow.beq_false (Ne.symm ne), Nat.beq_refl, Bool.false_eq_true,
      ite_false, ite_true]
  rw [both] at hz
  have done := hz.collect (by
    intro slot mem
    cases mem with
    | head => rfl
    | tail _ tail => cases List.mem_singleton.mp tail; rfl)
  let out := dispose (dispose s (temp d j)) (temp d i)
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 (t := atFrame out {id := 1} z 2 12 1
    (LeafPanicking.slots.set 2 .dead) tags) rfl ?_
  exact LeafReturn.finish done.toImage done.toSaved done.valid
    done.stored.length rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

private abbrev operands (i j : Nat) : Slots :=
  heldSlots i ++ [slot (.ptr (WriterSpill.pointer j)), .indirect ⟨j, 0⟩] ++
    dead 3 ++ [blank] ++ assertionTail

private abbrev operandTags (t u : Nat) :=
  (tags.set 23 (tag (t + 1))).set 29 (tag (u + 1))

private theorem checkEnd (h : Running d none d.page s x [temp d i, temp d j])
    (a : Held x s (temp d i) t) (b : Held x s (temp d j) u)
    (ra : (x.path i).reader (t + 1)) (rb : (x.path j).reader (u + 1))
    (hi : 2 < i) (hj : 2 < j) (ne : j ≠ i)
    (fit : d.layout.values.base < 2 ^ 64) :
    runsFrom d s x 8 3 (operands i j) (operandTags t u) := by
  have l := WordAt.spill (m := s.mem) (id := i) a.lookup fit
  have r := WordAt.spill (m := s.mem) (id := j) b.lookup fit
  let st := atFrame s {id := 1} x 2 8 3 (operands i j) (operandTags t u)
  let ⟨c, vc, xc, left, right, step⟩ := aggregate (s := st) l r h.valid
    (.inr ra) (.inr rb)
  refine TbTrace.assign rfl rfl rfl rfl rfl (step rfl) rfl rfl rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := c) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (useField l vc (.inr left) rfl rfl rfl rfl rfl) rfl rfl rfl ?_
  intro y vy cy first
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (useField r vy (cy.keep (.inr right)) rfl rfl rfl rfl rfl)
    rfl rfl rfl ?_
  intro z vz yz second
  refine steps 2 rfl ?_
  refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (deref l vz (yz.keep (.inr first)) rfl rfl rfl) l.checked rfl rfl ?_
  intro w vw zw _
  refine steps 1 rfl ?_
  refine WriterSteps.read (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (deref r vw (zw.keep (.inr second)) rfl rfl rfl)
    r.checked rfl rfl ?_
  intro v vv wv _
  have same := SharedArith.eq fit fit
  rw [decide_eq_true rfl] at same
  refine TbTrace.assign rfl rfl rfl rfl rfl (binary rfl rfl same) rfl rfl rfl ?_
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  have xv := xc.trans (cy.trans (yz.trans (zw.trans wv)))
  exact cleanup (s := s) (v := x.next) (h.extend vv xv)
    (a.extend xv) (b.extend xv) hi hj ne

/-- On a completed nonempty leaf, the captured Drop returns unit and
preserves the entire caller memory, including the builder record. -/
theorem run (h : LeafRecord.Stored d.layout d.state d.bs)
    (count : d.index = d.count) (pos : 0 < d.count)
    (last : LeafEnds.Endpoint d d.layout.keys (d.count - 1))
    (eq : d.layout.keys.endAt d.page (d.count - 1) = d.layout.values.base) :
    LeafExec.Returns 2 LeafExec.dropName (LeafInput.finish d.page d.bs)
      (cm none d.page d.bs) := by
  have bound := last.bound
  rw [eq] at bound
  have fit : d.layout.values.base < 2 ^ 64 :=
    Nat.lt_of_le_of_lt bound (Nat.lt_trans h.small (by decide))
  refine LeafStart.drop h ?_
  intro s x hx tip
  refine LeafPanicking.run hx ?_
  intro y hy xy
  refine checkCount hy ((xy.tip _).trans tip) count ?_
  intro z hz tipZ
  refine sectionEnd hz tipZ fit ?_
  intro a ha tipA
  refine ha.hold (.word fit) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro b left
  have tipB := (congrArg WriterTree.Path.tip left.path).trans tipA
  let st := promoted d s a.next
  refine keyEnd (s := st) (t := a.next + 1) left.running tipB pos last eq ?_
  intro c vc bc
  have hc := left.running.extend vc bc
  have held := left.held.extend bc
  have reader := bc.reader _ _ left.reader
  refine hc.hold (.word fit) rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro w right
  have ne : s.mem.nextAllocId + 1 ≠ s.mem.nextAllocId :=
    Nat.ne_of_gt (Nat.lt_succ_self _)
  refine checkEnd (s := promoted d st c.next) right.running
    (right.other held ne) right.held ?_ right.reader ha.next hc.next ne fit
  rw [WriterSpill.path_away right.forked ne]
  exact reader

end LeafDrop

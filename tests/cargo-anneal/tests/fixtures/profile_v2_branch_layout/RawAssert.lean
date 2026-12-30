-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawIncrement
import WriterLive

namespace RawAssert
open SharedHeap Trusted.MirAst Trusted.MirSemantics TbTrace Spec
open RawContext RawState RawMir WriterHeap WriterCompare
open RawFlow (Kept)
open RawPlace (Args blank pageTag run wordAt)
open RawIncrement (enter)

private abbrev tags := RawPlace.tags .nthSum .none

-- At entry local 5 holds the row index itself. The other slots match the
-- frame after the assertions, when local 5 points to its spill.
private abbrev initial (a : Args) := (enter a).set 5 (wordAt a.i)

-- Split each initialization at known local indices so that reduction
-- only has to check a short prefix of the 158 slots or tags at once.
private theorem chunk {α : Type} {actual expected : List α} (n : Nat)
    (rest : List α) (head : actual = expected.take n ++ rest)
    (tail : rest = expected.drop n) : actual = expected := by
  rw [head, tail, List.take_append_drop]

private theorem init (d : Data) (a : Args) :
    initLocalsLoop body_2 (RawInput.nth d.page d.bs a.key a.p a.sum a.i).args
      0 body_2.locals = initial a := by
  let args := (RawInput.nth d.page d.bs a.key a.p a.sum a.i).args
  let rest := fun i => initLocalsLoop body_2 args i (body_2.locals.drop i)
  exact chunk 40 (rest 40) rfl
    (chunk 40 (rest 80) rfl (chunk 40 (rest 120) rfl rfl))

private abbrev argTags := [tag 4, tag 5, pageTag, .none, .none]

private theorem initTags :
    tbInitCallLocalTags body_2.argumentCount argTags 0 body_2.locals = tags :=
  chunk 80 (tbInitCallLocalTags body_2.argumentCount argTags 80
    (body_2.locals.drop 80)) rfl rfl

variable {d : Data} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}

private abbrev operands (a : Args) :=
  let ls := ((enter a).set 11 (slot .unit)).set 12 blank
  (ls.set 13 (slot (.ptr (WriterSpill.pointer a.row.id)))).set 14
    (slot (.ptr (SharedSteps.ptr 40)))

private abbrev operandTags (t u : Nat) := (tags.set 13 (tag t)).set 14 (tag u)

-- Forming the tuple retags both references. Copying each field gives it
-- another tag, which the corresponding load must use.
private theorem compareIndex (a : Args) {t u : Nat}
    (l : WordAt s.mem a.row.id 0 a.i) (r : WordAt s.mem 2 40 a.i)
    (fit : a.i < 2 ^ 64) (ok : WriterHeap.Valid s.mem x)
    (index : (x.path a.row.id).reader t) (written : (x.path 2).reader u)
    (next : ∀ y, WriterHeap.Valid s.mem y → Preserves x y →
      run .nthSum post s y 3 8 (enter a) tags) :
    run .nthSum post s x 1 11 (operands a) (operandTags t u) := by
  let st := atFrame s {id := 1} x 2 1 11 (operands a) (operandTags t u)
  let ⟨b, vb, xb, left, right, step⟩ := aggregate (s := st) l r ok
    (.inr index) (.inr written)
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (step (argument rfl rfl rfl rfl (argument rfl rfl rfl rfl rfl)))
    rfl (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := b) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (useField l vb (.inr left) rfl rfl rfl rfl rfl)
    rfl (LeafSlice.putLive rfl rfl) rfl ?_
  intro c vc bc first
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := c) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (useField r vc (bc.keep (.inr right)) rfl rfl rfl rfl rfl)
    rfl (LeafSlice.putLive rfl rfl) rfl ?_
  intro w vw cw second
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]

  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (deref l vw (cw.keep (.inr first)) rfl rfl rfl)
    l.checked (LeafSlice.putLive rfl rfl) rfl ?_
  intro y vy wy _
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (deref r vy (wy.keep (.inr second)) rfl rfl rfl)
    r.checked (LeafSlice.putLive rfl rfl) rfl ?_
  intro z vz yz _
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]

  have same := SharedArith.eq fit fit
  rw [decide_eq_true rfl] at same
  refine TbTrace.assign rfl rfl rfl rfl rfl (SharedArith.binary rfl rfl same)
    rfl (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  exact steps 3 rfl (next z vz (xb.trans (bc.trans (cw.trans (wy.trans yz)))))

-- The spill belongs to this frame. Its root remains active for direct
-- copies of local 5 after the comparison drops the shared references.
private theorem keepIndex {key : Bytes} {i : Nat} {y : Heap}
    (made : Promoted d (some key) d.page s x [] ⟨8, 3⟩
      (LeafRecord.wordBytes i) y) :
    let row : RawFlow.Index := ⟨s.mem.nextAllocId, x.next, i⟩
    Kept (some row) [row.slot]
      (WriterSpill.state s x.next ⟨8, 3⟩ (LeafRecord.wordBytes i)) y := by
  intro row
  refine ⟨⟨[], (fun _ h => nomatch h), rfl⟩, ?_, ?_, ?_⟩
  · intro j eq
    cases eq
    exact ⟨made.before.next, made.held⟩
  · intro b mem
    rw [List.mem_singleton.mp mem]
    exact Nat.lt_succ_self _
  · intro j eq
    cases eq
    exact (WriterSpill.shared_path made.forked).2.1

/-- Execute both assertions of `write_nth_key` up to the checked increment.
The row now lives in a stack allocation, while the page keeps its root tag. -/
theorem start (w : Option Nat) (n i : Nat) (key : Bytes) (p : Page)
    (sum : BitVec 128) (start : Nat) (h : Running d (some key) d.page s x)
    (kind : d.kind = .branch w n i) (lt : i < n) (tip : (x.path 1).tip = 2)
    (next : ∀ s' y id root,
      let a : Args := ⟨w, n, ⟨id, root, i⟩, p, sum, key, start⟩
      Running d (some key) d.page s' y [a.row.slot] →
      Kept (some a.row) [a.row.slot] s' y → (y.path 1).tip = 2 →
      run .nthSum post s' y 3 8 (enter a) (RawPlace.tags .nthSum .none)) :
    Runs (api 2) tbProgramMeta post
      (RawContext.first s {id := 1} x 2 body_2
        (RawInput.nth d.page d.bs key p sum i).args
        [tag 4, tag 5, pageTag, .none, .none]) := by
  have stored := h.stored
  rw [kind] at stored
  have small : n < 2 ^ 64 := Nat.lt_trans stored.fields.2.1 (by decide)
  have fit := Nat.lt_trans lt small
  let entry : Args := ⟨w, n, ⟨s.mem.nextAllocId, x.next, i⟩, p, sum, key, start⟩
  unfold RawContext.first SharedFrame.first
  rw [init d entry, initTags]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (SharedArith.word_ok fit)
    (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.readCount (mode := .mut) h.ready (h.live tip) kind
      rfl rfl rfl)
    (SharedArith.word_ok small) (LeafSlice.putLive rfl rfl) rfl ?_
  intro b vb xb _
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  have bound := SharedArith.lt fit small
  rw [decide_eq_true lt] at bound
  refine TbTrace.assign rfl rfl rfl rfl rfl (SharedArith.binary rfl rfl bound)
    rfl (LeafSlice.putLive rfl rfl) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [advance, jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_

  -- Taking the address of the row for `assert_eq!` allocates its spill.
  refine (h.extend vb xb).hold (.word fit) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (LeafSlice.setLive rfl _)
    (LeafSlice.setLive rfl _) rfl (LeafSlice.putLive rfl rfl) rfl ?_
  intro c made
  let st := WriterSpill.state s b.next ⟨8, 3⟩ (LeafRecord.wordBytes i)
  let a : Args := ⟨w, n, ⟨s.mem.nextAllocId, b.next, i⟩, p, sum, key, start⟩
  have hc : Running d (some key) d.page st c [a.row.slot] := made.running
  have tc : (c.path 1).tip = 2 := by rw [made.path, xb.tip, tip]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := c) (m := st.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.borrowWritten (mode := .mut) hc.ready (hc.live tc)
      kind rfl rfl rfl) rfl (LeafSlice.putLive rfl rfl) rfl ?_
  intro y vy cy written
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  have l := WordAt.spill (m := st.mem) (id := a.row.id) made.held.lookup fit
  refine compareIndex (s := st) (x := y) a l (RawScalar.writtenAt hc.ready kind)
    fit vy (cy.reader _ _ made.reader) written ?_
  intro z vz yz
  have kept := cy.trans yz
  exact next st z a.row.id a.row.root (hc.extend vz kept)
    ((keepIndex made).extend kept) ((kept.tip 1).trans tc)

end RawAssert

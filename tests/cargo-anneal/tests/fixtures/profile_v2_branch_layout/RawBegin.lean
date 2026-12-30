-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawReturn
import RawPure
import RawScalar
import RawPlace
import WriterLive
import RawMaterial
import RawStart
import RawRecord
import BranchBuildProofs

namespace RawReturn
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open RawMir RawContext RawState WriterHeap WriterCompare
open LeafInput (builder)
open SharedSteps (ptr)
open SharedUse (usize)

variable {d : Data} {s : StateTb} {x : Heap} {w : Option Nat} {n t u : Nat}

private abbrev blank := LocalSlot.immediate none

private abbrev slots (flag : LocalSlot) : Slots :=
  [slot .unit, slot (.ptr builder), flag] ++ List.replicate 9 .dead ++
    [blank, slot .unit, blank] ++ List.replicate 6 (slot .unit) ++
    [blank, blank]

private abbrev tags : TbTrace.Tags :=
  [.none, tag 3] ++ List.replicate 21 .none

private abbrev operands : Slots :=
  [slot .unit, slot (.ptr builder), blank, slot .unit, blank,
    slot (.ptr (ptr 40)), slot (.ptr (ptr 32))] ++ (slots blank).drop 7

private abbrev operandTags (t u : Nat) := (tags.set 5 (tag t)).set 6 (tag u)

-- The assertion retags the two references as a pair, then retags each
-- field again. Both reads must still reach the completed count.
private theorem compareCounts (h : Running d none d.page s x)
    (l : WordAt s.mem 2 40 n) (r : WordAt s.mem 2 32 n) (fit : n < 2 ^ 64)
    (written : (x.path 2).reader t) (total : (x.path 2).reader u) :
    Runs (api 3) tbProgramMeta (post (RawInput.caller d.page d.bs none))
      (atFrame s {id := 1} x 3 2 6 operands (operandTags t u)) := by
  let st := atFrame s {id := 1} x 3 2 6 operands (operandTags t u)
  let ⟨a, va, xa, left, right, step⟩ := aggregate (s := st) l r h.valid
    (.inr written) (.inr total)
  refine TbTrace.assign rfl rfl rfl rfl rfl (step rfl) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (useField l va (.inr left) rfl rfl rfl rfl rfl) rfl rfl rfl ?_
  intro b vb ab first
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := b) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (useField r vb (ab.keep (.inr right)) rfl rfl rfl rfl rfl)
    rfl rfl rfl ?_
  intro c vc bc second
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := c) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (deref l vc (bc.keep (.inr first)) rfl rfl rfl) l.checked rfl rfl ?_
  intro y vy cy _
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (deref r vy (cy.keep (.inr second)) rfl rfl rfl)
    r.checked rfl rfl ?_
  intro z vz yz _
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  have same := SharedArith.eq fit fit
  rw [decide_eq_true rfl] at same
  refine TbTrace.assign rfl rfl rfl rfl rfl (SharedArith.binary rfl rfl same)
    rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 (t := atFrame s {id := 1} z 3 6 1 (slots .dead) tags) rfl ?_
  have saved := h.toSaved.extend (xa.trans (ab.trans (bc.trans (cy.trans yz))))
  exact finish h.toImage saved vz h.stored.length rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)

/-- A completed builder takes the success branch of the count assertion.
The destructor returns unit and preserves the page and receiver bytes
from the running frame. -/
theorem drop (h : Running d none d.page s x) (tip : (x.path 1).tip = 2)
    (kind : d.kind = .branch w n n) :
    Runs (api 3) tbProgramMeta (post (RawInput.caller d.page d.bs none))
      (first s {id := 1} x 3 body_3 [.ptr builder] [tag 3]) := by
  have stored := h.stored
  rw [kind] at stored
  have narrow := stored.fields.2.1
  have l := RawScalar.writtenAt h.ready kind
  have r := RawScalar.countAt h.ready kind
  refine steps 1 (t := atFrame s {id := 1} x 3 0 1 (slots blank) tags) rfl ?_
  refine RawPure.panicking h.valid rfl rfl rfl rfl rfl rfl rfl ?_
  intro a va xa
  have live := (h.live tip).extend va xa
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.borrowWritten h.ready live kind rfl rfl rfl) rfl rfl rfl ?_
  intro b vb ab left
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := b) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.borrowCount h.ready (live.extend vb ab) kind
      rfl rfl rfl) rfl rfl rfl ?_
  intro c vc bc right
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact compareCounts (x := c) (s := s) (t := a.next) (u := b.next)
    (h.extend vc (xa.trans (ab.trans bc))) l r
    (Nat.lt_trans narrow (by decide)) (bc.reader _ _ left) right

end RawReturn

namespace RawFirst
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open RawMir RawContext RawState RawPlace Spec TbTrace SharedArith
open WriterHeap (Heap)

variable {d : Data} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}
  {page : Bytes} {ls : List Allocation}

theorem start (a : Args) (_kind : d.kind = .branch a.width a.n 0)
    (_h : Running d none d.page s x) (_tip : (x.path 1).tip = 2)
    (next : before .firstSum a d post s x) :
    Runs (api 1) tbProgramMeta post
      (RawContext.first s {id := 1} x 1 body_1
        (RawInput.first d.page d.bs a.p a.sum).args
        [tag 3, pageTag, .none]) := by
  exact steps 2 rfl next

-- The first child pointer follows all n + 1 checksums. The receiver read
-- can update its borrow tree while preserving the page tip and stack.
theorem between (a : Args) (kind : d.kind = .branch a.width a.n 0)
    (h : Running d none page s x ls) (tip : (x.path 1).tip = 2)
    (next : ∀ y, Running d none page s y ls → (y.path 1).tip = 2 →
      before .firstPage a d post s y) :
    after .firstSum a d post s x := by
  have fields := h.stored.fields
  rw [kind] at fields
  have narrow : a.n + 1 ≤ 65536 := fields.2.1
  have count : a.n < 2 ^ 64 := Nat.lt_trans fields.2.1 (by decide)
  have children : a.n + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt narrow (by decide)
  have tableBound : 16 * (a.n + 1) ≤ 16 * 65536 :=
    Nat.mul_le_mul_left 16 narrow
  have size : 16 * (a.n + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt tableBound (by decide)
  have offset : 8 + 16 * (a.n + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left tableBound 8) (by decide)

  -- The size_of call puts the checksum width in local 22.
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawScalar.readCount (mode := .mut) h.ready (h.live tip) kind
      rfl rfl rfl) (word_ok count) rfl rfl ?_
  intro y valid grows _
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]

  -- Each assert moves the overflow flag. The next block moves the value
  -- out of the remaining field, emptying the tuple slot.
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add count (by decide) children)) (pair_ok children)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok children) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) children size)) (pair_ok size)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok size) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) size offset)) (pair_ok offset)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok offset) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  exact next y (h.extend valid grows) ((grows.tip 1).trans tip)

theorem endStep (a : Args) (_kind : d.kind = .branch a.width a.n 0)
    (h : Running d none page s x) (_tip : (x.path 1).tip = 2) :
    after .firstPage a d (RawReturn.post (RawInput.caller page d.bs none))
      s x := by
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact RawReturn.finish (s := s) (x := x) (fn := 1) (pc := 14) (stmt := 9)
    h.toImage h.toSaved h.valid h.stored.length
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

end RawFirst

namespace RawProof
open Trusted.MirAst Trusted.MirSemantics Spec RawExec BranchBuild
open RawPlace (Args)

theorem bounds {n i cap : Nat} (hi : i ≤ n) (room : endAt n 0 ≤ cap) :
    checksumAt i + 16 ≤ cap ∧ pointerAt n i + 8 ≤ cap :=
  let ⟨_, stop, start, last⟩ := child_bounds hi
  let bound := Nat.le_trans last room
  ⟨Nat.le_trans (Nat.le_trans stop start)
    (Nat.le_trans (Nat.le_add_right _ _) bound), bound⟩

variable {w : Option Nat} {n : Nat} {page : Bytes} {p : Page}

theorem first (fit : PageInput.fits w) (narrow : n < 65536)
    (small : page.length < 2 ^ 63) (room : endAt n 0 ≤ page.length)
    (ok : p.valid) (sum : BitVec 128) : First w n page p sum := by
  let a : Args := ⟨w, n, ⟨0, 0, 0⟩, p, sum, [], 0⟩
  let ⟨bs, stored⟩ := RawRecord.branch page w n 0 fit narrow (Nat.zero_le _) small
  let d : RawContext.Data := ⟨.branch w n 0, page, bs, bs⟩
  let ⟨left, right⟩ := bounds (Nat.zero_le _) room
  have len := (child_lengths (Nat.zero_le _) room p sum).2
  refine ⟨bs, stored.encoded, (RawRecord.sameLength stored len).encoded, ?_⟩
  refine RawStart.first stored p ok sum ?_
  intro s x h tip
  refine RawFirst.start (d := d) a rfl h tip ?_
  refine RawMaterial.write .firstSum a h (RawFlow.empty _ _) rfl tip
    (fun eq => nomatch eq) ok left ?_
  intro u y ls hy ky tipY
  refine RawFirst.between (d := d) a rfl (hy.collect ky.gone) tipY ?_
  intro z hz tipZ
  refine RawMaterial.write .firstPage a hz (RawFlow.empty _ _) rfl tipZ
    (fun eq => nomatch eq) ok ?_ ?_
  · rw [hz.length]
    exact right
  intro v r ls hr kr tipR
  exact RawFirst.endStep (d := d) a rfl (hr.collect kr.gone) tipR

theorem finish (fit : PageInput.fits w) (narrow : n < 65536)
    (small : page.length < 2 ^ 63) : Finalized w n page := by
  let ⟨bs, stored⟩ := RawRecord.branch page w n n fit narrow (Nat.le_refl _) small
  refine ⟨bs, stored.encoded, RawStart.finish stored ?_⟩
  intro s x h tip
  exact RawReturn.drop h tip rfl

end RawProof

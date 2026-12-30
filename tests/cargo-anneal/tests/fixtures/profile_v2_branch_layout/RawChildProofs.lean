-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawCall
import RawSlice
import WriterSlice
import RawPlace
import RawRecord
import RawPure
import RawReturn
import WriterLive
import RawBegin
import FieldBounds

namespace RawCount
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open RawMir Spec TbTrace

/-- `BranchMutator::num_keys` reads the two-byte count through a shared
reborrow of the mutable page and returns it as an untagged `usize`. -/
theorem run {d : RawContext.Data} {s : StateTb} {n : Nat}
    (h : RawContext.Backing d s) (kind : d.kind = .mutator)
    (field : Fields.WordAt d.page 2 2 n) :
    RawCall.Call RawMir.ty_10 s 10 body_10 none (word n) .none := by
  have small : n < 2 ^ 64 := Nat.lt_trans field.fits (by decide)
  have plain := SharedReturn.Plain.word small
  refine ⟨by constructor <;> rfl, (fun _ eq => nomatch eq), plain, ?_⟩
  intro root x t live stack post next
  have page := RawSlice.pageRef h.toReady h.page rfl
  have backing : WriterSlice.PageBacking d.page s := ⟨h.page, h.stored.small⟩

  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine RawSlice.copy (mode := .shared) h.toReady live page rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl (by rw [kind]; rfl) rfl rfl rfl ?_
  intro a va xa
  refine WriterSteps.read (x := a) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (RawSlice.borrow (live.extend va xa) page rfl rfl rfl)
    rfl rfl rfl ?_
  intro y vy ay whole
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSlice.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (WriterSlice.sliceIndexRange (l := 2) (r := 4) backing vy whole
      (by decide) field.bound) rfl ?_
  intro z u vz yz part

  -- The range call released its protector. Reborrow the returned slice
  -- through its own tag for the two-byte copy.
  refine ⟨_, _, LeafSlice.putLive rfl rfl, ?_⟩
  refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (WriterSlice.refDeref backing vz part field.bound rfl rfl rfl)
    rfl rfl rfl ?_
  intro w vw zw bytes
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.call (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (WriterSlice.copyWord backing vw bytes field (by decide) _)
    (SharedArray.result_ok 2 n) rfl ?_
  intro q vq wq

  -- The owned array carries no references. Unwrapping and decoding it
  -- leave the borrow trees unchanged up to the return instruction.
  refine steps 1 rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.unwrapWord _ _ 2 n) rfl (SharedArray.array_ok 2 n) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.intFromLeBytes _ _ .i16 field.fits) rfl
    (SharedArray.int_ok .i16 field.fits) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedArith.cast_u16 field.fits rfl) plain.typed rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  exact next q vq (((xa.trans ay).trans yz).trans (zw.trans wq)) 4 4 _ _ _
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)

end RawCount

namespace RawReplace
open SharedHeap (Found)
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open RawMir RawContext RawState RawPlace WriterHeap SharedArith
open LeafInput (builder)

variable {d : Data} {s : StateTb} {x : Heap} {post : TerminalOut → Prop}
  {page : Bytes} {ls : List Allocation}

/-- The captured debug assertion switches on false. The first use of
the child index computes the checked offset of its checksum. -/
theorem start (a : Args) (_kind : d.kind = .mutator)
    (_h : Running d none d.page s x) (_tip : (x.path 1).tip = 2)
    (idx : a.i ≤ a.n) (narrow : a.n < 65536)
    (next : before .replaceSum a d post s x) :
    Runs (api 4) tbProgramMeta post
      (RawContext.first s {id := 1} x 4 body_4
        (RawInput.replace d.page d.bs a.i a.p a.sum).args
        [tag 3, .none, pageTag, .none]) := by
  have small := Nat.lt_of_le_of_lt idx narrow
  have fit : a.i < 2 ^ 64 := Nat.lt_trans small (by decide)
  have pos : 8 + 16 * a.i < 2 ^ 64 :=
    Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.le_of_lt small)) 8)
      (by decide)
  have skip := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) pos

  -- The overflow assertions move the flag before the next block takes
  -- the value from the other field of the same tuple.
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) fit skip)) (pair_ok skip)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok skip) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) skip pos)) (pair_ok pos)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  exact steps 1 rfl next

-- The shared reference for num_keys spans the mutator's slice descriptor.
-- Borrowing the page itself happens inside the callee.
private theorem reborrow {locals : Slots} {ts : TbTrace.Tags}
    {bs original : List AllocByte}
    (h : Ready ⟨.mutator, page, bs, original⟩ s) (live : Live s x 3)
    (val : Trusted.MirSemantics.getElem? locals 1 = some (slot (.ptr builder)))
    (tv : Trusted.MirSemantics.getElem? ts 1 = some (tag 3)) :
    WriterSteps.Reads x s.mem {} 40 body_4.locals locals ts (.ref .shared ty_10)
      (.ref .shared ⟨1, [.deref]⟩) (.ptr builder) (tag x.next)
      (fun y => (y.path 2).reader x.next) := by
  intro st mem
  have found : Found s.mem 2 16 := h.recordAlloc
  let ⟨y, step, ok, more, fresh⟩ :=
    WriterHeap.borrow (s := st) (ptr := builder) (len := 16) rules
      (mem.symm ▸ live.valid) (mem.symm ▸ found) live.builder rfl (by decide)
  refine ⟨y, ?_, mem ▸ ok, more, fresh⟩
  have valid : refValidInMemTb s.mem .shared ty_10 (.ptr builder) {} none =
      .ok () :=
    (RawTypes.receiverRef (m := s.mem) .shared h.stored h.found).1
  have retag : tbReborrowVal (x.apply st) none .default_ false
      (.ref .shared ty_10) (.ptr builder) (tag 3) {} none [] =
      .ok (y.apply st, tag x.next) := step
  have ty : Trusted.MirSemantics.getElem? body_4.locals 1 =
      some (.ref .mut ty_10) := rfl
  change evalRefRvalueTb {} 40 body_4.locals locals ts (x.apply st)
    (.ref .shared ty_10) .shared ⟨1, [.deref]⟩ [] = _
  dsimp only [evalRefRvalueTb, lookupLocalFacts, lookupPointeeSize]
  rw [ty, val, tv]
  dsimp only [readSlotValTb, slot, Option.getD]
  rw [show (x.apply st).mem = s.mem from mem, valid, retag]
  rfl

-- Locals 34 through 48 hold the checked pointer arithmetic. The first
-- page reference in local 64 survives both calls.
private abbrev middle (a : Args) (d : Data) (locals : Slots) :=
  front .replaceSum a (field ++ (locals ++ (field ++ [pointer d, blank])))

private abbrev counted (a : Args) (d : Data) :=
  middle a d ([blank, blank, blank, wordAt 16, blank, wordAt a.n, .dead,
    blank, blank, blank] ++ (dead 3 ++ [blank, blank]))

private abbrev measured (a : Args) (d : Data) :=
  middle a d ([blank, wordAt (BranchBuild.checksumAt (a.n + 1))] ++
    (dead 5 ++ [blank, blank, blank, blank, wordAt 8, .dead, blank, blank]))

private theorem readCount (a : Args) (h : Running d none page s x ls)
    (tip : (x.path 1).tip = 2) (kind : d.kind = .mutator)
    (field : Fields.WordAt page 2 2 a.n)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run .replaceSum post s y 16 1 (counted a d) (tags .replaceSum (tag 2))) :
    after .replaceSum a d post s x := by
  -- The checksum copy leaves the receiver's slice length unchanged.
  -- Reuse its descriptor with the current contents of the page.
  have backing : Backing ⟨.mutator, page, d.bs, d.original⟩ s := by
    rw [← kind]
    exact ⟨⟨RawRecord.sameLength h.stored h.length, h.receiver, h.ready.tagged⟩,
      h.backing⟩
  have live := h.live tip

  -- Measure a checksum and bring locals 38 through 40 into scope.
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (reborrow backing.toReady live rfl rfl) rfl rfl rfl ?_
  intro y vy xy fresh
  refine RawCall.invoke (RawCall.accessible backing) (live.extend vy xy)
    (.inr fresh) (RawCount.run backing rfl field)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl ?_
  intro z vz yz
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next z vz (xy.trans yz)

private theorem addressWidth (a : Args) (d : Data) (valid : Valid s.mem x)
    (narrow : a.n < 65536) (start : 8 + 16 * (a.n + 1) < 2 ^ 64)
    (next : ∀ y, Valid s.mem y → Preserves x y →
      run .replaceSum post s y 20 0 (measured a d) (tags .replaceSum (tag 2))) :
    run .replaceSum post s x 16 1 (counted a d) (tags .replaceSum (tag 2)) := by
  have count : a.n < 2 ^ 64 := Nat.lt_trans narrow (by decide)
  have children : a.n + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt narrow (by decide)
  have sums := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) start
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add count (by decide) children)) (pair_ok children)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok children) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) children sums)) (pair_ok sums)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok sums) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) sums start)) (pair_ok start)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok start) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  -- PageNumber::serialized_size supplies the width of each address.
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  exact RawPure.size (s := s) (x := x) (c := {id := 1})
    (fn := 4) (pc := 19) (stmt := 4) valid
    rfl rfl rfl rfl rfl rfl rfl next

private theorem pointerOffset (a : Args) (d : Data) (fit : a.i < 2 ^ 64)
    (pos : 8 + 16 * (a.n + 1) + 8 * a.i < 2 ^ 64)
    (next : before .replacePage a d post s x) :
    run .replaceSum post s x 20 0 (measured a d)
      (tags .replaceSum (tag 2)) := by
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) pos
  have skip := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) pos
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fit) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) fit skip)) (pair_ok skip)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok skip) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_

  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start skip pos)) (pair_ok pos)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact TbTrace.discard rfl rfl rfl rfl rfl rfl rfl next

/-- Read the key count from the page after the checksum copy, then
skip all checksums and the preceding child addresses. -/
theorem between (a : Args) (h : Running d none page s x ls)
    (tip : (x.path 1).tip = 2) (kind : d.kind = .mutator)
    (idx : a.i ≤ a.n) (narrow : a.n < 65536)
    (field : Fields.WordAt page 2 2 a.n)
    (next : ∀ y, Running d none page s y ls → (y.path 1).tip = 2 →
      before .replacePage a d post s y) :
    after .replaceSum a d post s x := by
  have pos : 8 + 16 * (a.n + 1) + 8 * a.i < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 16 narrow) 8)
      (Nat.mul_le_mul_left 8 (Nat.le_trans idx (Nat.le_of_lt narrow))))
      (by decide)
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) pos
  have fit : a.i < 2 ^ 64 :=
    Nat.lt_of_le_of_lt idx (Nat.lt_trans narrow (by decide))
  refine readCount a h tip kind field ?_
  intro y vy xy
  refine addressWidth a d vy narrow start ?_
  intro z vz yz
  -- Restore the page writer as the tip after the shared num_keys read.
  let ⟨hz, root⟩ := (h.extend vz (xy.trans yz)).resetPage
  exact pointerOffset (x := z) a d fit pos (next (z.trim 1 2) hz root)

/-- Both copy temporaries have been retired. Return the updated page
with the mutator bytes from the running frame. -/
theorem endStep (a : Args) (h : Running d none page s x)
    (_kind : d.kind = .mutator) (_tip : (x.path 1).tip = 2) :
    after .replacePage a d
      (RawReturn.post (RawInput.caller page d.bs none)) s x := by
  let final := ((done .replacePage a d).set 34 .dead).set 13 .dead
  refine steps 3 (t := atFrame s {id := 1} x 4 27 9 final
    (tags .replacePage (tag 2))) rfl ?_
  exact RawReturn.finish h.toImage h.toSaved h.valid h.stored.length
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl)

end RawReplace

namespace RawProof
open Trusted.MirAst Trusted.MirSemantics Spec RawExec BranchBuild
open RawPlace (Args)

private theorem child {n i : Nat} {page : Bytes}
    (narrow : n < 65536) (small : page.length < 2 ^ 63)
    (room : endAt n 0 ≤ page.length)
    (count : readNat 2 (page.drop 2) = n) (idx : i ≤ n)
    {p : Page} (ok : p.valid) (sum : BitVec 128) : Child page i p sum := by
  let a : Args := ⟨none, n, ⟨0, 0, i⟩, p, sum, [], 0⟩
  have header : 4 ≤ page.length :=
    Nat.le_trans (show 4 ≤ 8 by decide) (Nat.le_trans (Nat.le_add_right _ _) room)
  have bytes := (Fields.WordAt.of_read (size := 2) (pos := 2) header count).bytes
  let ⟨same, result, len, _⟩ := write_child_page room bytes narrow idx p sum
  let ⟨bs, stored⟩ := RawRecord.mutator page small
  let d : RawContext.Data := ⟨.mutator, page, bs, bs⟩
  let ⟨left, right⟩ := bounds idx room
  have fit := Nat.lt_of_le_of_lt idx (Nat.lt_trans narrow (by decide : 65536 < 2 ^ 64))
  unfold Child
  rw [result]
  refine ⟨bs, stored.encoded, (RawRecord.sameLength stored len).encoded, ?_⟩
  refine RawStart.replace stored i fit p ok sum ?_
  intro s x h tip
  refine RawReplace.start (d := d) a rfl h tip idx narrow ?_
  refine RawMaterial.write .replaceSum a h (RawFlow.empty _ _) rfl tip
    (fun eq => nomatch eq) ok left ?_
  intro u y ls hy ky tipY
  have word := Fields.WordAt.of_read (size := 2) (pos := 2)
    (by rw [hy.length]; exact header) same
  refine RawReplace.between a (hy.collect ky.gone) tipY rfl idx narrow word ?_
  intro z hz tipZ
  refine RawMaterial.write .replacePage a hz (RawFlow.empty _ _) rfl tipZ
    (fun eq => nomatch eq) ok ?_ ?_
  · rw [hz.length]
    exact right
  intro v r ls hr kr tipR
  exact RawReplace.endStep a (hr.collect kr.gone) rfl tipR

theorem replace : ReplaceCall := by
  intro c s p ps ks used h page stored small i hi q valid sum
  let ⟨_, count, shape, replaces⟩ := replace_law c s p ps ks used h page stored
  let ⟨_, narrow, _, table, _, capacity, _⟩ := shape
  have data : dataStart c.keyWidth ks.length ≤ page.length :=
    Nat.le_trans (Nat.le_add_right _ ks.flatten.length) capacity
  exact ⟨child narrow small (Nat.le_trans table data) count hi valid sum,
    replaces i hi q sum⟩

end RawProof

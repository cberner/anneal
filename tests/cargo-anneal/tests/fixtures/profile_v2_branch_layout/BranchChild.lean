-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchContext
import BranchCall
import BranchCount
import BranchBorrow
import BranchMemory
import BranchNumber
import BranchPlain
import ReaderBounds
import ReaderSlices

namespace BranchChild
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open BranchContext BranchMir BranchInput SharedHeap SharedFrame
open BranchCall (Call)
open SharedUse (usize)
open SharedReturn (Plain)
open SharedArith

variable {d : Data} {s : StateTb} {x : Loans} {i t root off : Nat}
  {stack : Stack} {post : TerminalOut → Prop} {p : Page}

private noncomputable abbrev api (root : Nat) := entryProgForBody program root
private abbrev empty := LocalSlot.immediate none

-- The overflow flag and result have both been moved out of each pair.
-- Their slots and the unused `!` local stay live throughout the page read.
private abbrev base (i off : Nat) : Slots :=
  [empty, slot (.ptr accessor), slot (word i)] ++ List.replicate 5 .dead ++
    [empty, slot (word off)] ++ List.replicate 5 .dead ++
    [empty, empty, .dead, .dead, .dead, empty, empty]

private abbrev beforePage (i off : Nat) : Slots :=
  base i off ++ List.replicate 8 empty ++ List.replicate 5 .dead ++
    [empty, empty]

private abbrev inputTags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 35 .none

-- Both the bounds check and the checksum array size use `count_children`.
-- The last child has index `keys.length` and still passes the first check.
private theorem position (h : Ready d s) (live : Live s x t)
    (hi : i ≤ d.keys.length)
    (bound : Fields.childPos d.keys.length i + 8 ≤ d.page.length)
    (counts : Call s 2 body_2 none usize (word (d.keys.length + 1)) .none)
    (next : ∀ y, Valid s.mem y → Extends x y →
      Runs (api root) tbProgramMeta post (atFrame s stack y 1 10 11
        (beforePage i (Fields.childPos d.keys.length i)) (inputTags t))) :
    Runs (api root) tbProgramMeta post
      (first s stack x 1 body_1 [.ptr accessor, word i] [tag t, .none]) := by
  have small := h.index hi
  have pos : 8 + 16 * (d.keys.length + 1) + 8 * i < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ 8)
      (Nat.lt_of_le_of_lt bound h.fields.header.length)
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) pos
  have sums := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) start
  have skip := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) pos
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchCount.reborrow h live rfl rfl rfl) rfl rfl rfl ?_
  intro y vy xy fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchCall.invoke h (live.extend vy xy) fresh counts
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z vz yz
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have cmp := ge small h.children
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_of_le hi))] at cmp
  refine TbTrace.assign rfl rfl rfl rfl rfl (binary rfl rfl cmp) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]

  have firstCall := xy.trans yz
  have again := live.extend vz firstCall
  refine SharedSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchCount.reborrow h again rfl rfl rfl) rfl rfl rfl ?_
  intro w vw zw fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchCall.invoke h (again.extend vw zw) fresh counts
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro u vu wu
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) h.children sums)) (pair_ok sums)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok sums) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add (by decide) sums start)) (pair_ok start) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok start) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]

  refine BranchPlain.size vu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl ?_
  intro v vv uv
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mul (by decide) small skip)) (pair_ok skip) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok skip) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start skip pos)) (pair_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact steps 1 rfl (next v vv ((firstCall.trans (zw.trans wu)).trans uv))

-- The slice returned by indexing carries its own loan. Normalize the
-- range length here so the array copy can use the same eight-byte bound.
private theorem index {a dst : Nat} (h : Ready d s) (valid : Valid s.mem x)
    (known : x.known 1 a) (bound : off + 8 ≤ d.page.length) :
    ReaderSlices.Tagged x s.mem dst (.sliceIndexRange .shared SharedGet.byte)
      [(SharedGet.refBytes, PageInput.view d.page),
       (.range usize, .range (UInt64.ofNat off) (UInt64.ofNat (off + 8)))]
      [tag a, .none] SharedGet.refBytes (SharedTry.subslice off 8) tag := by
  intro st e
  rw [← e]
  have take := SharedGet.sliceIndexRange (s := st) SharedRules.shared dst
    (e.symm ▸ valid) (e.symm ▸ h.found) known (e.trans h.mem) h.page rfl
    h.small (Nat.le_add_right off 8) bound
  unfold SharedGet.slice at take
  rw [Nat.add_sub_cancel_left] at take
  exact take

private abbrev sliced (d : Data) (i off : Nat) : Slots :=
  base i off ++ List.replicate 4 empty ++
    [slot (SharedTry.subslice off 8), empty, slot (PageInput.view d.page),
      .dead, empty] ++ List.replicate 4 .dead ++ [empty, slot (.ptr wrapper)]

private abbrev sliceTags (t a b : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 24 .none ++
    [tag a, .none, tag b] ++ List.replicate 7 .none ++ [tag 2]

private theorem borrow (h : Ready d s) (live : Live s x t)
    (bound : off + 8 ≤ d.page.length)
    (next : ∀ y a b, Valid s.mem y → Extends x y → y.known 1 a →
      Runs (api root) tbProgramMeta post
        (atFrame s stack y 1 14 0 (sliced d i off) (sliceTags t a b))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 1 10 11 (beforePage i off) (inputTags t)) := by
  have stop := Nat.lt_of_le_of_lt bound h.fields.header.length
  have pos := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  refine BranchBorrow.copy h live rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl ?_
  intro y ok xy
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchBorrow.wrapRef h.toBacking ok (xy.keep _ _ live.wrapper)
      rfl rfl rfl) rfl rfl rfl ?_
  intro z valid yz fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have xz := xy.trans yz
  refine BranchMemory.invoke h.toBacking valid (xz.keep _ _ live.page) fresh
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro w b vw zw page
  refine ⟨_, _, rfl, ?_⟩

  refine SharedSteps.read (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared vw h.find page h.small
      (Nat.le_of_eq (Nat.zero_add _)) rfl rfl rfl) rfl rfl rfl ?_
  intro u vu wu full
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok pos) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchPlain.size vu rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl ?_
  intro v vv uv
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add pos (by decide) stop)) (pair_ok stop) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok stop) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange pos stop rfl rfl) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]

  refine ReaderSlices.call (x := v) (m := s.mem) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (index h vv (uv.keep _ _ full) bound) rfl ?_
  intro q a ok vq tagged
  refine ⟨_, _, rfl, ?_⟩
  exact next q a b ok (((xz.trans zw).trans wu).trans (uv.trans vq)) tagged

private theorem plain (hp : p.valid) :
    Plain ty_9 (.adtVal 1 (.tuple [pageVal p])) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨(BranchNumber.plain hp).typed, rfl⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩

-- `Some` stores the whole `PageNumber` as its single field. Preserve the
-- inner aggregate tag when wrapping the three scalar fields.
private theorem wrap {tys : List MirTy} {ls ys : Slots}
    {ts us : TbTrace.Tags} {ops : List Operand} (hp : p.valid)
    (read : evalArgOperandsTb tys ls ts s ops =
      .ok ([(ty_7, pageVal p)], [.seq [.none, .none, .none]], ys, us, s)) :
    evalRvalueTb {} (some 0) tys ls ts s ty_9
      (.aggregateAdtEnum ty_9 1 ops) [] =
      .ok (.adtVal 1 (.tuple [pageVal p]),
        .some (.seq [.seq [.none, .none, .none]]), ys, us, s) := by
  have typed : checkValV2List (argValues [(ty_7, pageVal p)]) [ty_7] = true :=
    (plain hp).typed
  simp only [evalRvalueTb,
    show layoutOfTyV2 ty_9 = some ⟨16, 2⟩ from rfl,
    show adtVariantsV2 ty_9 = some [ty_6, ty_8] from rfl,
    show Trusted.MirSemantics.getElem? [ty_6, ty_8] 1 = some ty_8 from rfl,
    read, typed]
  rfl

private theorem finish {a b : Nat} (h : Ready d s) (valid : Valid s.mem x)
    (known : x.known 1 a) (hp : p.valid)
    (field : Fields.WordAt d.page off 8 (BranchNumber.word p))
    (next : Resume (api root) tbProgramMeta post s stack x 1 body_1
      (.adtVal 1 (.tuple [pageVal p]))
      (.some (.seq [.seq [.none, .none, .none]]))) :
    Runs (api root) tbProgramMeta post
      (atFrame s stack x 1 14 0 (sliced d i off) (sliceTags t a b)) := by
  have typed := SharedArray.array_ok 8 (BranchNumber.word p)
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared valid h.find known h.small
      field.bound rfl rfl rfl) rfl rfl rfl ?_
  intro y ok xy fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.copyWord ok h.found fresh h.find h.small field (by decide) _)
    (SharedArray.result_ok 8 (BranchNumber.word p)) rfl ?_
  intro z good yz
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (SharedArray.unwrapWord _ _ 8 (BranchNumber.word p)) rfl typed rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]

  refine BranchPlain.decode (arrayVal p.encode) (pageVal p)
    (.seq [.none, .none, .none]) typed (BranchNumber.plain hp)
    (fun _ v => BranchNumber.run _ v hp) good
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro w vw zw
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (wrap hp rfl)
    (plain hp).typed rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next w vw ((xy.trans yz).trans zw) 18 0 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

/-- Read a child through the shared accessor and its borrowed page.
The returned page number owns no references, and the caller keeps its loans. -/
theorem run {i : Nat} {p : Page} (h : Ready d s) (hi : i ≤ d.keys.length)
    (hp : p.valid) (atPage : Fields.ChildAt d.page d.keys.length i p)
    (counts : Call s 2 body_2 none usize (word (d.keys.length + 1)) .none) :
    Call s 1 body_1 (some i) ty_9 (.adtVal 1 (.tuple [pageVal p]))
      (.some (.seq [.seq [.none, .none, .none]])) := by
  have field : Fields.WordAt d.page (Fields.childPos d.keys.length i) 8
      (BranchNumber.word p) := by
    refine ⟨atPage.bound, BranchNumber.word_lt hp, atPage.bytes, ?_⟩
    rw [← List.take_append_drop 8 (d.page.drop _), atPage.bytes,
      Page.encode, Decode.number (BranchNumber.word_lt hp)]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ReaderBounds.fits (h.index hi), plain hp, ?_⟩
  intro root x t live stack post next
  refine position h live hi atPage.bound counts ?_
  intro y ok xy
  refine borrow h (live.extend ok xy) atPage.bound ?_
  intro z a b valid yz known
  refine finish h valid known hp field ?_
  exact fun w good zw => next w good ((xy.trans yz).trans zw)

end BranchChild

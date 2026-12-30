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
import BranchOffset
import BranchCount
import BranchBorrow
import BranchMemory
import ReaderSlices

namespace BranchKey
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open BranchContext BranchMir BranchInput SharedHeap SharedFrame BranchCall
open SharedUse SharedArith SharedGet SharedRules

variable {d : Data} {s : StateTb} {x : Loans} {i t : Nat} {stack : Stack}
  {post : TerminalOut → Prop}

open BranchOffset (key)

abbrev someKey (d : Data) (i : Nat) :=
  Val.adtVal 1 (.tuple [slice (key d i) (key d (i + 1))])

private theorem bounds (h : Ready d s) (hi : i < d.keys.length) :
    key d i ≤ key d (i + 1) ∧ key d (i + 1) ≤ d.page.length :=
  let field := h.fields.keys.field i hi
  ⟨Nat.le.intro field.size.symm, field.bound⟩

private theorem room (h : Ready d s) (hi : i < d.keys.length) :
    key d i + (key d (i + 1) - key d i) ≤ d.page.length := by
  let ⟨order, bound⟩ := bounds h hi
  rw [Nat.add_sub_of_le order]
  exact bound

theorem resultValid (h : Ready d s) (hi : i < d.keys.length) :
    refsValidInMemTb s.mem ty_15 (someKey d i) {} none [] [] = .ok () := by
  change (match refValidInMem s.mem .shared (.slice byte)
      (SharedTry.subslice (key d i) (key d (i + 1) - key d i)) with
    | .error k => Except.error k
    | .ok () => .ok ()) = _
  rw [(SharedTry.pageSlice h.find h.small (room h hi)).2.2]

theorem resultRefs (h : Ready d s) (hi : i < d.keys.length) :
    entryRefsValidTb {} s.mem 0 [ty_15] [someKey d i] [] = true := by
  simp only [entryRefsValidTb, tbRefsValidList, lookupLocalFacts,
    lookupPointeeSize, resultValid h hi]
  rfl

-- Constructing `Some` and returning it each reborrow the slice. The second
-- reborrow uses the first result tag after the receiver protector ends.
theorem resultBorrow {st : StateTb} (h : Ready d s) (hi : i < d.keys.length)
    (mem : st.mem = s.mem) (valid : Valid s.mem x) (known : x.known 1 t) :
    ∃ y, tbReborrowVal (x.apply st) none .default_ false ty_15 (someKey d i)
        (SharedTry.wrapped t) {} none [] [] =
        .ok (y.apply st, SharedTry.wrapped x.next) ∧
      Valid s.mem y ∧ Extends x y ∧ y.known 1 x.next := by
  let ⟨found, fit, _⟩ := SharedTry.pageSlice h.find h.small (room h hi)
  let ⟨y, step, ok, more, fresh⟩ :=
    SharedUse.borrow (s := st) (p := SharedTry.pagePtr (key d i)) shared
      (mem.symm ▸ valid) (mem.symm ▸ found) known rfl fit
  exact ⟨y, reborrowSome (l := key d i) (r := key d (i + 1)) step,
    mem ▸ ok, more, fresh⟩

private theorem wrap {st out : StateTb} {ls ls' : Slots}
    {ts ts' : TbTrace.Tags} {ops : List Operand} {a : Nat}
    (valid : refsValidInMemTb st.mem ty_15 (someKey d i) {} none [] [] =
      .ok ())
    (borrow : tbReborrowVal st none .default_ false ty_15 (someKey d i)
      (SharedTry.wrapped t) {} none [] [] = .ok (out, SharedTry.wrapped a))
    (read : evalArgOperandsTb body_3.locals ls ts st ops =
      .ok ([(refBytes, slice (key d i) (key d (i + 1)))], [tag t],
        ls', ts', st)) :
    evalRvalueTb {} (some 0) body_3.locals ls ts st ty_15
      (.aggregateAdtEnum ty_15 1 ops) [] =
        .ok (someKey d i, SharedTry.wrapped a, ls', ts', out) := by
  unfold someKey at valid borrow
  unfold SharedTry.wrapped at borrow
  simp only [evalRvalueTb,
    show layoutOfTyV2 ty_15 = some ⟨16, 3⟩ from rfl,
    show adtVariantsV2 ty_15 = some [ty_13, ty_14] from rfl,
    show Trusted.MirSemantics.getElem? [ty_13, ty_14] 1 = some ty_14 from rfl,
    read, argValues, lookupLocalFacts, lookupPointeeSize,
    tbValidateAndRetagAggregate, valid, borrow]
  rfl

private noncomputable abbrev api := entryProgForBody program 3
private abbrev empty := LocalSlot.immediate none

-- Locals 9 and 12 hold both endpoints across the call to `memory`.
-- Local 1 keeps the receiver tag across every call.
private abbrev endpoints (d : Data) (i : Nat) : Slots :=
  [empty, slot (.ptr accessor), slot (word i)] ++ List.replicate 5 .dead ++
    [empty, slot (word (key d i)), .dead, .dead, slot (word (key d (i + 1))),
      .dead, .dead, .dead, .dead, empty, .dead, empty, .dead, .dead]

private abbrev tags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 20 .none

private abbrev sliceSlots (d : Data) (i : Nat) : Slots :=
  let v := slot (slice (key d i) (key d (i + 1)))
  endpoints d i ++ [v, v, v, .dead, slot (PageInput.view d.page),
    .dead, .dead, .dead, .dead, slot (.ptr wrapper)]

private abbrev sliceTags (t u v w p : Nat) : TbTrace.Tags :=
  tags t ++ [tag u, tag v, tag w, .none, tag p,
    .none, .none, .none, .none, tag 2]

private theorem finish {u v w p : Nat} (h : Ready d s) (hi : i < d.keys.length)
    (valid : Valid s.mem x) (known : x.known 1 u)
    (next : ∀ y a, Valid s.mem y → Extends x y → y.known 1 a →
      Resume api tbProgramMeta post s stack y 3 body_3 (someKey d i)
        (SharedTry.wrapped a)) :
    Runs api tbProgramMeta post (atFrame s stack x 3 12 4
      (sliceSlots d i) (sliceTags t u v w p)) := by
  let f := stack.frame 3 12 4 (sliceSlots d i) (sliceTags t u v w p)
  let st := {s with frames := f :: stack.rest}
  change Runs api tbProgramMeta post (x.apply st)
  let ⟨y, step, ok, more, fresh⟩ := resultBorrow (st := st) h hi rfl valid known
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (wrap (resultValid (s := s) h hi) step rfl) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  exact next y x.next ok more fresh y ok (.refl _) 13 0 _ _ _
    rfl rfl rfl rfl rfl rfl (fun _ => rfl)

private abbrev beforePage (d : Data) (i : Nat) : Slots :=
  endpoints d i ++ List.replicate 6 empty ++ [.dead, .dead, .dead, empty]

private theorem readPage (h : Ready d s) (hi : i < d.keys.length)
    (live : Live s x t)
    (next : ∀ y a, Valid s.mem y → Extends x y → y.known 1 a →
      Resume api tbProgramMeta post s stack y 3 body_3 (someKey d i)
        (SharedTry.wrapped a)) :
    Runs api tbProgramMeta post (atFrame s stack x 3 8 11
      (beforePage d i) (tags t ++ List.replicate 10 .none)) := by
  refine BranchBorrow.copy h live rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl ?_
  intro u vu copied
  refine SharedSteps.read (x := u) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchBorrow.wrapRef h.toBacking vu (copied.keep _ _ live.wrapper)
      rfl rfl rfl) rfl rfl rfl ?_
  intro _ wrapperOk wrapRef wrapperTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have refs := copied.trans wrapRef
  refine BranchMemory.invoke h.toBacking wrapperOk (refs.keep _ _ live.page)
    wrapperTag rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro page p valid called known
  refine ⟨_, _, rfl, ?_⟩

  let ⟨order, bound⟩ := bounds h hi
  have stop := Nat.lt_of_le_of_lt bound h.fields.header.length
  have start := Nat.lt_of_le_of_lt order stop
  refine SharedSteps.read (x := page) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref shared valid h.find known h.small
      (Nat.le_of_eq (Nat.zero_add _)) rfl rfl rfl) rfl rfl rfl ?_
  intro y ok more fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok start) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok stop) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange start stop rfl rfl) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]

  have take : ReaderSlices.Tagged y s.mem 24 (.sliceIndexRange .shared byte)
      [(refBytes, PageInput.view d.page), (.range usize,
        .range (UInt64.ofNat (key d i)) (UInt64.ofNat (key d (i + 1))))]
      [tag page.next, .none] refBytes
      (slice (key d i) (key d (i + 1))) tag := by
    intro st e
    rw [← e]
    exact sliceIndexRange shared _ (e.symm ▸ ok) (e.symm ▸ h.found) fresh
      (e.trans h.mem) h.page rfl h.small order bound
  refine ReaderSlices.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl take rfl ?_
  intro z a vz indexed tagged
  refine ⟨_, _, rfl, ?_⟩

  -- Locals 23 and 22 reborrow the slice from 24 in sequence. Each
  -- reference needs the tag from the preceding step.
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref shared vz h.find tagged h.small (room h hi)
      rfl rfl rfl) rfl rfl rfl ?_
  intro w vw firstRef firstTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref shared vw h.find firstTag h.small (room h hi)
      rfl rfl rfl) rfl rfl rfl ?_
  intro q vq secondRef secondTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine finish (s := s) (stack := stack) (x := q)
    (t := t) (v := z.next) (w := a) (p := p) h hi vq secondTag ?_
  intro r b vr wrapped
  have access := (refs.trans called).trans (more.trans indexed)
  exact next r b vr (access.trans ((firstRef.trans secondRef).trans wrapped))

/-- Run `BranchAccessor::key` for an in-bounds separator. The continuation
gets a usable page tag and retains every loan live at entry. -/
theorem run (h : Ready d s) (hi : i < d.keys.length)
    (counts : Call s 5 body_5 none usize (word d.keys.length) .none)
    (offset : Call s 9 body_9 (some i) usize (word (key d i)) .none)
    (endAt : Call s 10 body_10 (some i) opt
      (.optionVal (some (word (key d (i + 1))))) (.some .none))
    (live : Live s x t)
    (next : ∀ y a, Valid s.mem y → Extends x y → y.known 1 a →
      Resume (entryProgForBody program 3) tbProgramMeta post s stack y 3 body_3
        (.adtVal 1 (.tuple [slice (key d i) (key d (i + 1))]))
        (SharedTry.wrapped a)) :
    Runs (entryProgForBody program 3) tbProgramMeta post
      (first s stack x 3 body_3 [.ptr accessor, word i] [tag t, .none]) := by
  have small := h.index (Nat.le_of_lt hi)
  refine steps 3 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchCount.reborrow h live rfl rfl rfl) rfl rfl rfl ?_
  intro y ok more fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchCall.invoke h (live.extend ok more) fresh counts
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z valid counted
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have cmp := ge small h.bound
  rw [decide_eq_false (Nat.not_le_of_gt hi)] at cmp
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl cmp) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_

  have checked := more.trans counted
  have afterCount := live.extend valid checked
  refine SharedSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchCount.reborrow h afterCount rfl rfl rfl) rfl rfl rfl ?_
  intro w vw startRef startTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchCall.invoke h (afterCount.extend vw startRef) startTag offset
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro q vq start
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_

  have started := checked.trans (startRef.trans start)
  have afterStart := live.extend vq started
  refine SharedSteps.read (x := q) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchCount.reborrow h afterStart rfl rfl rfl) rfl rfl rfl ?_
  intro r vr endRef endTag
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok small) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchCall.invoke h (afterStart.extend vr endRef) endTag endAt
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro u vu stop
  refine steps 2 rfl ?_
  have fits := Nat.lt_of_le_of_lt (bounds h hi).2 h.fields.header.length
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    SharedWord.tryBranchOption rfl (SharedWord.branch_ok fits) rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fits) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fits) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_

  have calls := started.trans (endRef.trans stop)
  refine readPage (s := s) (stack := stack) (x := u)
    h hi (live.extend vu calls) ?_
  intro y a ok read
  exact next y a ok (calls.trans read)

end BranchKey

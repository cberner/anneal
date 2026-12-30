-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchCall
import BranchCount
import BranchConstruct
import BranchKey
import BranchContext
import BranchPlain
import BranchWidth
import BranchEnd
import BranchChild
import BranchChecksum
import FieldBounds

namespace BranchCounts
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec BranchMir TbTrace
open BranchInput SharedHeap SharedUse SharedFrame SharedReturn SharedArith

open BranchContext BranchCall

variable {d : Data} {s : StateTb}

theorem keys (h : Ready d s) :
    Call s 5 body_5 none usize (word d.keys.length) .none :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (fun _ e => nomatch e), Plain.word h.bound,
    fun root _ _ live => BranchCount.run h root live⟩

-- The count on the page counts separators. There is one more child,
-- including when every separator has length zero.
theorem children (h : Ready d s) :
    Call s 2 body_2 none usize (word (d.keys.length + 1)) .none := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (fun _ e => nomatch e), Plain.word h.children, ?_⟩
  intro root x t live stack post next
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchCount.reborrow h live rfl rfl rfl) rfl rfl rfl ?_
  intro y ok grows fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchCall.invoke h (live.extend ok grows) fresh (keys h)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z valid more
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add h.bound (by decide) h.children))
    (pair_ok h.children) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok h.children)
    rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  exact next z valid (grows.trans more) 2 2 _ _ _ rfl rfl rfl rfl rfl rfl
    (fun _ => rfl)

open BranchEntry (state)

-- A retained suffix can include the final child. The controller still
-- calls key for it, then observes None before reading any key offsets.
theorem lastKey (h : Ready d (state d (some d.keys.length))) :
    BranchReader.Result 3 "key" (query d.page d.ws d.bs (some d.keys.length))
      (.adtVal 0 (.tuple [])) := by
  refine BranchEntry.run (b := body_3) h (ReaderBounds.fits h.bound)
    rfl rfl BranchTypes.key rfl rfl rfl rfl ?_
  intro x prior active live
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok h.bound) rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := (state d (some d.keys.length)).mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchCount.reborrow h live rfl rfl rfl) rfl rfl rfl ?_
  intro y ok more fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine BranchCall.invoke h (live.extend ok more) fresh (keys h)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro z valid counted
  refine steps 1 rfl ?_
  have cmp := ge h.bound h.bound
  rw [decide_eq_true (Nat.le_refl _)] at cmp
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl cmp) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedFinish.deliver (s := state d (some d.keys.length))
    (fn := 3) (b := body_3) (ty := ty_15) (tv := .some (.seq []))
    prior h.receiver (active.extend (more.trans counted)) rfl rfl rfl rfl
    h.entry.1 rfl rfl rfl rfl rfl rfl ?_
    z valid (.refl _) 13 0 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  exact fun _ _ _ _ _ => ⟨_, _, rfl⟩

end BranchCounts

namespace BranchEntry
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec BranchMir TbTrace
open BranchInput SharedHeap SharedUse SharedFrame SharedReturn SharedArith

open BranchContext BranchCall

variable {d : Data}

theorem constructor (h : Source d) :
    BranchReader.Result 4 "new" (input d.page d.ws d.c.keyWidth)
      (record d.keys.length d.c.keyWidth) := by
  refine create h ?_
  intro x prior ok active page
  refine BranchConstruct.run (s := start d) (x := x) h.backing h.fits
    ok page active.tagged ?_
  intro y a vy xy known
  -- Returning the accessor also loans its wrapper's backing slice.
  let m := (start d).mem
  let ⟨loans, roots⟩ := h.stored.wrapperLoans (m := m) rfl
  have borrowed : tbOwnerBorrowSpans m ty_2 (record d.keys.length d.c.keyWidth) =
      .ok [(false, 1, 0, (UInt64.ofNat d.page.length).toNat)] := by
    change tbOwnerBorrowSpanList m [.ref .shared ty_0, usize, opt]
      [.ptr wrapper, word d.keys.length, PageInput.width d.c.keyWidth] = _
    rw [tbOwnerBorrowSpanList, loans]
    cases d.c.keyWidth <;> rfl
  have owned : ownedRootsWithVTablesV2 [] m ty_2
      (record d.keys.length d.c.keyWidth) =
      some [(false, some 2, []), (false, some 1, [])] := by
    change ownedRootsListV2 m [.ref .shared ty_0, usize, opt]
      [.ptr wrapper, word d.keys.length, PageInput.width d.c.keyWidth] = _
    rw [ownedRootsListV2, roots]
    cases d.c.keyWidth <;> rfl
  have refs : entryRefsValidTb {} (start d).mem 0 [ty_2]
      [record d.keys.length d.c.keyWidth] [] = true := by
    simp only [entryRefsValidTb, tbRefsValidList, lookupLocalFacts,
      lookupPointeeSize, BranchConstruct.recordValid h.backing]
    have wrap := (BranchReceiver.wrapperValid (m := (start d).mem)
      h.stored rfl (PageInput.supply .shared h.small).2.1).2
    have nested : tbEntryNestedRefsValid (start d).mem ty_2
        (record d.keys.length d.c.keyWidth) = .ok () := by
      change tbNestedRefsWalkList (start d).mem false
        (tbNestedRefsValidAt (start d).mem 2)
        [.ref .shared ty_0, usize, opt]
        [.ptr wrapper, word d.keys.length, PageInput.width d.c.keyWidth] = _
      rw [tbNestedRefsWalkList]
      change tbNestedRefsWalk (start d).mem false
        (tbNestedRefsValidAt (start d).mem 2) (.ref .shared ty_0)
        (.ptr wrapper) = .ok () at wrap
      rw [wrap]
      cases d.c.keyWidth <;> rfl
    rw [nested, tbOwnerBorrowSpanList, borrowed, ownedRootsListWithVTablesV2, owned]
    cases d.c.keyWidth <;> rfl
  refine SharedFinish.deliver (s := start d) (ty := ty_2) prior
    h.backing.wrapped (active.extend xy) rfl rfl rfl rfl h.create.1 rfl
    ?_ ?_ refs ?_ ?_ ?_
  · cases d.c.keyWidth <;> rfl
  · cases d.c.keyWidth <;> rfl
  · unfold tbEntryValueSpans
    rw [borrowed]
    cases d.c.keyWidth <;> rfl
  · change ownedTreeOkWithVTablesV2 [] m [ty_2]
      [record d.keys.length d.c.keyWidth] = true
    rw [ownedTreeOkWithVTablesV2, ownedRootsListWithVTablesV2, owned]
    rfl
  intro w vw keep st same
  let ⟨z, step, _⟩ := BranchConstruct.borrowRecord h.backing vw
    (keep _ _ known) st same
  exact ⟨_, _, step⟩

theorem readKey {i : Nat} (h : Ready d (state d (some i)))
    (hi : i < d.keys.length)
    (offset : Call (state d (some i)) 9 body_9 (some i) usize
      (word (BranchOffset.key d i)) .none)
    (endAt : Call (state d (some i)) 10 body_10 (some i) opt
      (.optionVal (some (word (BranchOffset.key d (i + 1))))) (.some .none)) :
    BranchReader.Result 3 "key" (query d.page d.ws d.bs (some i))
      (BranchKey.someKey d i) := by
  refine BranchEntry.run (b := body_3) h offset.small rfl rfl BranchTypes.key
    rfl rfl rfl rfl ?_
  intro x prior active live
  refine BranchKey.run (s := state d (some i)) h hi (BranchCounts.keys h)
    offset endAt live ?_
  intro y a _ xy known
  refine SharedFinish.deliver (s := state d (some i)) (ty := ty_15) prior
    h.receiver (active.extend xy) rfl rfl rfl rfl h.entry.1 rfl rfl rfl
    (BranchKey.resultRefs h hi) rfl rfl ?_
  intro w vw keep st same
  let ⟨z, step, _⟩ := BranchKey.resultBorrow h hi same vw (keep _ _ known)
  exact ⟨_, _, step⟩

end BranchEntry

namespace BranchSection
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open BranchContext BranchMir BranchInput BranchCall SharedHeap SharedFrame
open SharedUse SharedReturn SharedArith

theorem bound (n : Nat) (hn : n < 65536) :
    24 * (n + 1) < 18446744073709551616 ∧
    Fields.branchTable n < 18446744073709551616 ∧
    4 * n < 18446744073709551616 ∧
    Fields.branchTable n + 4 * n < 18446744073709551616 := by
  have total : Fields.branchTable n + 4 * n < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 24 hn) 8)
      (Nat.mul_le_mul_left 4 (Nat.le_of_lt hn))) (by decide)
  have table := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) total
  exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_left _ _) table, table,
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) total, total⟩

private abbrev empty := LocalSlot.immediate none

private abbrev childSlots : Slots :=
  List.replicate 4 .dead ++ [empty, .dead, .dead, empty, empty]

private abbrev checked (missing : Bool) : Slots :=
  [empty, slot (.ptr accessor), slot (.bool missing), empty, .dead] ++
    childSlots ++ List.replicate 4 .dead ++ [empty, empty] ++ childSlots

private abbrev tags (t : Nat) : TbTrace.Tags :=
  [.none, tag t] ++ List.replicate 27 .none

variable {d : Data} {s : StateTb} {root t : Nat} {x : Loans} {stack : Stack}
  {post : TerminalOut → Prop}

private theorem afterWidth (h : Ready d s) (live : Live s x t)
    (counts : Call s 2 body_2 none usize (word (d.keys.length + 1)) .none)
    (keys : Call s 5 body_5 none usize (word d.keys.length) .none)
    (width : Option Nat)
    (next : Resume (entryProgForBody program root) tbProgramMeta post s
      stack x 11 body_11
      (word (Fields.branchTable d.keys.length +
        offsetBytes d.keys.length width.isSome)) .none) :
    Runs (entryProgForBody program root) tbProgramMeta post
      (atFrame s stack x 11 1 0 (checked width.isNone) (tags t)) := by
  let ⟨childBytes, table, offsets, total⟩ := bound _ h.len
  let stepsToSize := if width.isNone then 6 else 5
  cases width <;>
    (refine steps stepsToSize rfl ?_
     refine BranchPlain.size (s := s) (x := x) live.valid
       rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
     intro y ok size
     refine steps 3 rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine steps 3 rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine steps 3 rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
       rfl rfl (BranchCount.reborrow h (live.extend ok size) rfl rfl rfl)
       rfl rfl rfl ?_
     intro z valid grows fresh
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine BranchCall.invoke h (live.extend valid (size.trans grows)) fresh
       counts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
     intro u good more
     refine steps 1 rfl ?_
     refine TbTrace.assign rfl rfl rfl rfl rfl
       (binary rfl rfl (mul (by decide) h.children childBytes))
       (pair_ok childBytes) rfl rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine steps 1 rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
       (word_ok childBytes) rfl rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine steps 2 rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine TbTrace.assign rfl rfl rfl rfl rfl
       (binary rfl rfl (add (by decide) childBytes table))
       (pair_ok table) rfl rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine steps 1 rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
       (word_ok table) rfl rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     have prior := (size.trans grows).trans more)
  · refine steps 6 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine SharedSteps.read (x := u) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (BranchCount.reborrow h (live.extend good prior) rfl rfl rfl)
      rfl rfl rfl ?_
    intro v okV borrow freshV
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine BranchCall.invoke h (live.extend okV (prior.trans borrow)) freshV
      keys rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
    intro w okW call
    refine steps 1 rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (mul (by decide) h.bound offsets))
      (pair_ok offsets) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok offsets) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 2 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add table offsets total))
      (pair_ok total) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
      (word_ok total) rfl rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 3 rfl ?_
    dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
    refine steps 1 rfl ?_
    exact next w okW ((prior.trans borrow).trans call) 20 1 _ _ _
      rfl rfl rfl rfl rfl rfl (fun _ => rfl)
  · refine steps 3 rfl ?_
    exact next u good prior 20 1 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

theorem run (h : Ready d s)
    (counts : Call s 2 body_2 none usize (word (d.keys.length + 1)) .none)
    (keys : Call s 5 body_5 none usize (word d.keys.length) .none) :
    Call s 11 body_11 none usize
      (word (Fields.branchKeyStart d.c d.keys.length)) .none := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    (fun _ e => nomatch e), Plain.word ?_, ?_⟩
  · let ⟨_, table, _, total⟩ := bound _ h.len
    unfold Fields.branchKeyStart
    cases d.c.keyWidth
    · exact total
    · exact table
  intro root x t live stack post next
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (BranchWidth.project h live rfl rfl rfl) rfl rfl rfl ?_
  intro y ok grows fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (BranchWidth.isNone h ok fresh _)
    rfl rfl ?_
  intro z valid more
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  have prior := grows.trans more
  refine afterWidth h (live.extend valid prior) counts keys d.c.keyWidth ?_
  exact fun w good keep => next w good (prior.trans keep)

end BranchSection

namespace BranchReader
open Spec BranchEntry BranchContext

-- Each method starts with the bytes returned by the constructor. All
-- nested calls within that method share the same Tree Borrows state.
private theorem reads {d : Data} (h : Source d) :
    Reads d.c d.page d.used d.children d.keys d.ws d.bs := by
  have root := h.ready none
  refine ⟨h.fields, result root (BranchCounts.keys root) rfl BranchTypes.keys rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.fields.count]
    exact result root (BranchCounts.children root) rfl BranchTypes.children rfl
  · intro i hi
    have ready := h.ready (some i)
    have counts := BranchCounts.children ready
    have start := BranchSection.run ready counts (BranchCounts.keys ready)
    have ends := fun j hj => BranchEnd.run ready (i := j) hj counts start
    exact readKey ready hi (BranchOffset.run ready hi start ends) (ends i hi)
  · have ready := h.ready (some d.keys.length)
    exact BranchCounts.lastKey ready
  · intro i hi
    let ⟨p, get, slot⟩ := h.fields.child i hi
    have valid := h.valid p (List.mem_of_getElem? get)
    have ready := h.ready (some i)
    have call := BranchChild.run ready hi valid slot (BranchCounts.children ready)
    exact ⟨p, get, result ready call rfl BranchTypes.child rfl⟩
  · intro i hi
    have ready := h.ready (some i)
    have call := BranchChecksum.run ready hi (BranchCounts.children ready)
    exact result ready call rfl BranchTypes.checksum rfl

theorem prove : Law := by
  intro c s id ps ks used page layout found valid small fits
  let ⟨actual, atPage, fields⟩ := Fields.branch_fields layout valid
  rw [found] at atPage
  injection atPage with same
  subst actual
  let ⟨ws, bs, ew, create, eb, entry, stored⟩ :=
    BranchReceiver.materialize page c.keyWidth ks.length small fits layout.2.1
  let d : Data := ⟨c, page, used, ps, ks, ws, bs⟩
  have h : Source d := ⟨fields, small, fits, stored, valid, create, entry⟩
  exact ⟨ws, bs, ew, BranchEntry.constructor h, eb, reads h⟩

end BranchReader

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderSlices
import ReaderBounds

namespace EntrySlices
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec ReadMir TbTrace
open ReaderCall ReaderContext SharedHeap SharedUse SharedReturn SharedFrame
open ReadRecord SharedArith ReaderBounds SharedGet

variable {s : StateTb} {d : Data} {x : Loans} {t i p k a w b : Nat}
  {stack : Stack} {post : TerminalOut → Prop}

private noncomputable abbrev api := entryProgForBody program 5
private abbrev empty := LocalSlot.immediate none
private abbrev inputs (i : Nat) : Slots :=
  [empty, slot (.ptr addr), slot (word i)]

-- Both columns use ten locals per endpoint. Only the discriminant and
-- the unused `never` local lack storage annotations in each group.
private abbrev idle : Slots :=
  [.dead, .dead, .dead, .dead, .dead, empty, .dead, empty, .dead, .dead]

private abbrev pending : Slots :=
  [empty, empty, empty, empty, .dead, empty, .dead, empty, .dead, .dead]

private abbrev endpoint (n : Nat) : Slots :=
  [slot (word n), slot (.adtVal 0 (.tuple [word n])), .dead, .dead,
    .dead, empty, .dead, empty, .dead, .dead]

private abbrev beforeValue (d : Data) : Slots :=
  [.dead, .dead, .dead, .dead] ++ idle ++ idle ++
    [.dead, .dead, .dead, slot (PageInput.view d.page), empty]

private abbrev working (d : Data) (left right : Slots) : Slots :=
  [empty, empty, slot (PageInput.view d.page), empty] ++ left ++ right

private abbrev finished (v : Val) : Slots :=
  [slot v, slot v, .dead, .dead] ++ idle ++ idle

private abbrev keySlice (d : Data) (i : Nat) :=
  slice (key d i) (key d (i + 1))

private abbrev valueSlice (d : Data) (i : Nat) :=
  slice (value d i) (value d (i + 1))

private abbrev keySlots (d : Data) (i : Nat) (left right : Slots) : Slots :=
  inputs i ++ working d left right ++ beforeValue d

private abbrev keyTags (t p : Nat) : TbTrace.Tags :=
  [.none, tag t, .none, .none, .none, tag p] ++ List.replicate 48 .none ++
    [tag 2, .none]

private abbrev withKey (d : Data) (i : Nat) : Slots :=
  inputs i ++ finished (keySlice d i)

private abbrev withKeyTags (t k a : Nat) : TbTrace.Tags :=
  [.none, tag t, .none, tag k, tag a] ++ List.replicate 22 .none

private abbrev keyDone (d : Data) (i : Nat) : Slots :=
  withKey d i ++ beforeValue d

private abbrev keyDoneTags (t k a : Nat) : TbTrace.Tags :=
  withKeyTags t k a ++ List.replicate 27 .none ++ [tag 2, .none]

private abbrev pages (d : Data) : Slots :=
  [slot (PageInput.view d.page), slot (PageInput.view d.page)]

private abbrev valueSlots (d : Data) (i : Nat) (left right : Slots) : Slots :=
  withKey d i ++ working d left right ++ [.dead, .dead, .dead] ++ pages d

private abbrev valueTags (t k a p : Nat) : TbTrace.Tags :=
  withKeyTags t k a ++ [.none, .none, tag p] ++ List.replicate 24 .none ++
    [tag 2, tag 2]

private abbrev withSlices (d : Data) (i : Nat) : Slots :=
  withKey d i ++ finished (valueSlice d i)

private abbrev withSliceTags (t k a w b : Nat) : TbTrace.Tags :=
  withKeyTags t k a ++ [tag w, tag b] ++ List.replicate 22 .none

private abbrev valueDone (d : Data) (i : Nat) : Slots :=
  withSlices d i ++ [.dead, .dead, .dead] ++ pages d

private abbrev valueDoneTags (t k a w b : Nat) : TbTrace.Tags :=
  withSliceTags t k a w b ++ [.none, .none, .none, tag 2, tag 2]

-- At the constructor call, _51 is the destination and _52 and _53 are
-- fresh reborrows of _3 and _27. The page copies in _54 and _55 remain.
abbrev slots (d : Data) (i : Nat) : Slots :=
  withSlices d i ++ [empty, slot (keySlice d i), slot (valueSlice d i)] ++
    pages d

-- The key and value locals keep their tags (k, a) and (w, b). The argument
-- operands carry u and v before the constructor retags them at entry.
abbrev tags (t u v k a w b : Nat) : TbTrace.Tags :=
  withSliceTags t k a w b ++ [.none, tag u, tag v, tag 2, tag 2]

-- Each endpoint follows the same receiver reborrow, method call and
-- successful Try branch. Keep the captured locations explicit so that
-- each branch reduces against its own MIR and frame.
private inductive Site where
  | keyStart
  | keyEnd
  | valueStart (k a : Nat)
  | valueEnd (k a : Nat)

private abbrev Site.method : Site → Nat × Body
  | .keyStart => (9, body_9)
  | .keyEnd => (1, body_1)
  | .valueStart _ _ => (8, body_8)
  | .valueEnd _ _ => (2, body_2)

private abbrev Site.before (d : Data) (s : StateTb) (stack : Stack) (x : Loans)
    (i t p : Nat) : Site → StateTb
  | .keyStart => atFrame s stack x 5 0 10
      (keySlots d i pending idle) (keyTags t p)
  | .keyEnd => atFrame s stack x 5 4 8
      (keySlots d i (endpoint (key d i)) pending) (keyTags t p)
  | .valueStart k a => atFrame s stack x 5 12 15
      (valueSlots d i pending idle) (valueTags t k a p)
  | .valueEnd k a => atFrame s stack x 5 15 8
      (valueSlots d i (endpoint (value d i)) pending) (valueTags t k a p)

private abbrev Site.after (d : Data) (s : StateTb) (stack : Stack) (x : Loans)
    (i t p n : Nat) : Site → StateTb
  | .keyStart => atFrame s stack x 5 4 8
      (keySlots d i (endpoint n) pending) (keyTags t p)
  | .keyEnd => atFrame s stack x 5 9 4
      (keySlots d i (endpoint (key d i)) (endpoint n)) (keyTags t p)
  | .valueStart k a => atFrame s stack x 5 15 8
      (valueSlots d i (endpoint n) pending) (valueTags t k a p)
  | .valueEnd k a => atFrame s stack x 5 20 4
      (valueSlots d i (endpoint (value d i)) (endpoint n)) (valueTags t k a p)

private theorem fitsWord (h : Ready d s) {n : Nat}
    (bound : n ≤ d.page.length) : n < 18446744073709551616 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt bound h.small) (by decide)

private theorem room {l r size : Nat} (order : l ≤ r) (bound : r ≤ size) :
    l + (r - l) ≤ size := by
  rw [Nat.add_sub_of_le order]
  exact bound

private theorem endpointCall (site : Site) (h : Ready d s) (live : Live s x t)
    (hi : i < d.rows.length) {n : Nat} (bound : n ≤ d.page.length)
    (cert : Call s site.method.1 site.method.2 (some i) opt
      (.optionVal (some (word n))) (.some .none))
    (next : ∀ y, Valid s.mem y → Extends x y →
      Runs api tbProgramMeta post (site.after d s stack y i t p n)) :
    Runs api tbProgramMeta post (site.before d s stack x i t p) := by
  have small := fitsWord h bound
  cases site <;>
    (refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
       rfl rfl (reborrow h live rfl rfl rfl) rfl rfl rfl ?_
     intro y ok more fresh
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine steps 1 rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
       (word_ok (h.index hi)) rfl rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine invoke h (live.extend ok more) fresh cert
       rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
     intro z valid grows
     refine steps 2 rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
       SharedWord.tryBranchOption rfl (SharedWord.branch_ok small) rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine steps 5 rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
       (word_ok small) rfl rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
       (word_ok small) rfl rfl ?_
     dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
     have done := next z valid (more.trans grows))
  · exact steps 5 rfl done
  · exact steps 1 rfl done
  · exact steps 5 rfl done
  · exact steps 1 rfl done

private theorem startKey (h : Ready d s) (live : Live s x t)
    (next : ∀ y p, Valid s.mem y → Extends x y → y.known 1 p →
      Runs api tbProgramMeta post (Site.keyStart.before d s stack y i t p)) :
    Runs api tbProgramMeta post
      (first s stack x 5 body_5 [.ptr addr, word i] [tag t, .none]) := by
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine ReaderSlices.copy h live rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl ?_
  intro y ok more
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared ok (ReaderSlices.page h)
      (more.keep _ _ live.page) h.small (Nat.le_of_eq (Nat.zero_add _))
      rfl rfl rfl) rfl rfl rfl ?_
  intro z valid grows fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact steps 5 rfl (next z y.next valid (more.trans grows) fresh)

private theorem indexKey (h : Ready d s) (valid : Valid s.mem x)
    (known : x.known 1 p) (order : key d i ≤ key d (i + 1))
    (bound : key d (i + 1) ≤ d.page.length)
    (next : ∀ y k a, Valid s.mem y → Extends x y → y.known 1 k →
      Runs api tbProgramMeta post (atFrame s stack y 5 12 5
        (keyDone d i) (keyDoneTags t k a))) :
    Runs api tbProgramMeta post
      (Site.keyEnd.after d s stack x i t p (key d (i + 1))) := by
  have stop := fitsWord h bound
  have start := Nat.lt_of_le_of_lt order stop
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange start stop rfl rfl) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine ReaderSlices.call (x := x) (m := s.mem) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (ReaderSlices.sliceIndex h valid known order bound) rfl ?_
  intro y a ok more fresh
  refine ⟨_, _, rfl, ?_⟩
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared ok (ReaderSlices.page h)
      fresh h.small (room order bound) rfl rfl rfl) rfl rfl rfl ?_
  intro z good grows tagged
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact steps 2 rfl (next z y.next a good (more.trans grows) tagged)

private theorem startValue (h : Ready d s) (live : Live s x t)
    (next : ∀ y p, Valid s.mem y → Extends x y → y.known 1 p →
      Runs api tbProgramMeta post
        ((Site.valueStart k a).before d s stack y i t p)) :
    Runs api tbProgramMeta post (atFrame s stack x 5 12 5
      (keyDone d i) (keyDoneTags t k a)) := by
  refine steps 3 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine ReaderSlices.copy h live rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl ?_
  intro y ok more
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared ok (ReaderSlices.page h)
      (more.keep _ _ live.page) h.small (Nat.le_of_eq (Nat.zero_add _))
      rfl rfl rfl) rfl rfl rfl ?_
  intro z valid grows fresh
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact steps 5 rfl (next z y.next valid (more.trans grows) fresh)

private theorem indexValue (h : Ready d s) (valid : Valid s.mem x)
    (known : x.known 1 p) (order : value d i ≤ value d (i + 1))
    (bound : value d (i + 1) ≤ d.page.length)
    (next : ∀ y w b, Valid s.mem y → Extends x y → y.known 1 w →
      Runs api tbProgramMeta post (atFrame s stack y 5 23 5
        (valueDone d i) (valueDoneTags t k a w b))) :
    Runs api tbProgramMeta post
      ((Site.valueEnd k a).after d s stack x i t p (value d (i + 1))) := by
  have stop := fitsWord h bound
  have start := Nat.lt_of_le_of_lt order stop
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange start stop rfl rfl) rfl rfl rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine ReaderSlices.call (x := x) (m := s.mem) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (ReaderSlices.sliceIndex h valid known order bound) rfl ?_
  intro y b ok more fresh
  refine ⟨_, _, rfl, ?_⟩
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared ok (ReaderSlices.page h)
      fresh h.small (room order bound) rfl rfl rfl) rfl rfl rfl ?_
  intro z good grows tagged
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact steps 2 rfl (next z y.next b good (more.trans grows) tagged)

private theorem arguments (h : Ready d s) (valid : Valid s.mem x)
    (keyTag : x.known 1 k) (valueTag : x.known 1 w)
    (ko : key d i ≤ key d (i + 1)) (kb : key d (i + 1) ≤ d.page.length)
    (vo : value d i ≤ value d (i + 1)) (vb : value d (i + 1) ≤ d.page.length)
    (next : ∀ y u v, Valid s.mem y → Extends x y → y.known 1 u → y.known 1 v →
      Runs api tbProgramMeta post (atFrame s stack y 5 23 10
        (slots d i) (tags t u v k a w b))) :
    Runs api tbProgramMeta post (atFrame s stack x 5 23 5
      (valueDone d i) (valueDoneTags t k a w b)) := by
  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared valid (ReaderSlices.page h)
      keyTag h.small (room ko kb) rfl rfl rfl) rfl rfl rfl ?_
  intro y ok more u
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  refine SharedSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (SharedTry.refDeref SharedRules.shared ok (ReaderSlices.page h)
      (more.keep _ _ valueTag) h.small (room vo vb) rfl rfl rfl) rfl rfl rfl ?_
  intro z good grows v
  dsimp only [TbTrace.advance, TbTrace.jump, SharedHeap.Loans.apply]
  exact next z x.next y.next good (more.trans grows) (grows.keep _ _ u) v

/-- Run the successful path of `LeafAccessor::entry` up to the call to
`EntryAccessor::new`. The key loan survives the second page read and both
value calls. The continuation receives usable tags for both arguments. -/
theorem run (h : Ready d s) (hi : i < d.rows.length)
    (ks : Call s 9 body_9 (some i) opt
      (.optionVal (some (word (key d i)))) (.some .none))
    (ke : Call s 1 body_1 (some i) opt
      (.optionVal (some (word (key d (i + 1))))) (.some .none))
    (vs : Call s 8 body_8 (some i) opt
      (.optionVal (some (word (value d i)))) (.some .none))
    (ve : Call s 2 body_2 (some i) opt
      (.optionVal (some (word (value d (i + 1))))) (.some .none))
    (ko : key d i ≤ key d (i + 1)) (kb : key d (i + 1) ≤ d.page.length)
    (vo : value d i ≤ value d (i + 1)) (vb : value d (i + 1) ≤ d.page.length)
    (live : Live s x t)
    (next : ∀ y u v k a w b, Valid s.mem y → Extends x y →
      y.known 1 u → y.known 1 v →
      Runs (entryProgForBody program 5) tbProgramMeta post
        (atFrame s stack y 5 23 10 (slots d i) (tags t u v k a w b))) :
    Runs (entryProgForBody program 5) tbProgramMeta post
      (first s stack x 5 body_5 [.ptr addr, word i] [tag t, .none]) := by
  refine startKey h live ?_
  intro _ _ ok copyKey pageTag
  have forKeys := live.extend ok copyKey
  refine endpointCall .keyStart h forKeys hi (Nat.le_trans ko kb) ks ?_
  intro _ ok start
  refine endpointCall .keyEnd h (forKeys.extend ok start) hi kb ke ?_
  intro _ ok stop
  have keyCalls := start.trans stop
  refine indexKey h ok (keyCalls.keep _ _ pageTag) ko kb ?_
  intro _ k a ok indexed keyTag
  have keyReads := (copyKey.trans keyCalls).trans indexed

  have afterKey := live.extend ok keyReads
  refine startValue h afterKey ?_
  intro _ _ ok copyValue pageTag
  have forValues := afterKey.extend ok copyValue
  refine endpointCall (.valueStart k a) h forValues hi
    (Nat.le_trans vo vb) vs ?_
  intro _ ok start
  refine endpointCall (.valueEnd k a) h (forValues.extend ok start) hi
    vb ve ?_
  intro _ ok stop
  have valueCalls := start.trans stop
  refine indexValue h ok (valueCalls.keep _ _ pageTag) vo vb ?_
  intro _ w b ok indexed valueTag
  have valueReads := (copyValue.trans valueCalls).trans indexed

  refine arguments h ok (valueReads.keep _ _ keyTag) valueTag ko kb vo vb ?_
  intro y u v valid grows
  exact next y u v k a w b valid ((keyReads.trans valueReads).trans grows)

end EntrySlices

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafContext
import LeafOffset
import LeafIncrement
import WriterLive

namespace LeafPayload
open Trusted.MirAst Trusted.MirSemantics TbTrace Spec
open LeafInput LeafMir LeafBuild PageInput WriterHeap SharedArith
open LeafContext LeafState LeafPlan LeafLocals
open LeafWidth (Field)
open LeafSlots (blank dead)
open LeafArgument (input)
open WriterSlice (pick)
open LeafOffset (beforeTable pos small)

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap}

private abbrev marked (c : Field) (d : Data) (a : Entry) :=
  pick c (markedKey d a) (markedValue d a)

private abbrev copied (c : Field) (d : Data) (a : Entry) :=
  LeafBuild.write (marked c d a) (pos c d) (input c a)

private theorem bound (c : Field) (p : Attempt d a) :
    pos c d + (input c a).length ≤ (marked c d a).length := by
  cases c with
  | key => exact p.keyEmit.2.bound
  | value => exact p.valueEmit.2.bound

-- Append uses locals 100..111 for the key and 164..175 for the value.
-- The page pointer copied into 178 or 180 outlives the temporary slots.
private abbrev slots (c : Field) (d : Data) (a : Entry) (temps : Slots) :=
  let remaining := pick c
    (assertion .dead ++ trailing [keyPtr d, pointer d, blank, blank])
    ([blank, keyPtr d, pointer d, valPtr d, pointer d] ++ List.replicate 4 blank)
  beforeTable c d a
    (table ++ (pick c [] skip ++ (offset ++ (temps ++ remaining))))

private abbrev tags (c : Field) (d : Data) :=
  pick c (budgetTags d) (finalTags d)

private abbrev wholeTags (c : Field) (d : Data) (t : Nat) :=
  (tags c d).set (pick c 103 167) (tag t)

private abbrev rangeTags (c : Field) (d : Data) (t : Nat) :=
  (tags c d).set (pick c 102 166) (tag t)

private abbrev measured (c : Field) (d : Data) (a : Entry) :=
  let start := slot (word (pos c d))
  slots c d a [slot .unit, blank, blank, pointer d, blank, start, blank,
    start, slot (word (input c a).length), blank, blank, .dead]

private abbrev destination (c : Field) (d : Data) (a : Entry) :=
  slot (part (pos c d) (input c a).length)

private abbrev indexed (c : Field) (d : Data) (a : Entry) :=
  slots c d a ([slot .unit, blank, destination c d a, blank, blank] ++
    (dead 5 ++ [blank, .dead]))

private abbrev borrowed (c : Field) (d : Data) (a : Entry) :=
  slots c d a ([slot .unit, blank, blank, pointer d] ++
    (dead 6 ++ [blank, .dead]))

private theorem page (c : Field)
    (h : Running d (some a) (marked c d a) s x)
    (tip : (x.path 1).tip = 2)
    (next : ∀ y t, Running d (some a) (marked c d a) s y → Owner y t →
      LeafPlan.run d a s y (pick c 41 74) 8 (borrowed c d a)
        (wholeTags c d t)) :
    LeafPlan.run d a s x (pick c 41 74) 2
      (pick c (keyData d a) (valueData d a))
      (pick c (keyTags d) (valueTags d)) := by
  have pageRef := LeafSlice.pageRef h.ready h.backing h.length
  cases c
  all_goals
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine LeafSlice.copy h.ready (h.live tip) pageRef rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro y valid grows
    have hy := h.extend valid grows
    refine hy.reborrow (k := 0) (n := d.page.length) hy.owner
      (Nat.le_of_eq ((Nat.zero_add _).trans h.length.symm))
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (LeafSlice.putLive rfl rfl) ?_
    intro z hz full
    exact next z y.next hz full

private abbrev started (c : Field) (d : Data) (a : Entry) :=
  let start := slot (word (pos c d))
  slots c d a [slot .unit, blank, blank, pointer d, blank, start,
    .dead, .dead, .dead, .dead, blank, .dead]

private theorem startRange (c : Field) {t : Nat}
    (start : pos c d < 2 ^ 64)
    (next : LeafPlan.run d a s x (pick c 41 74) 11 (started c d a)
      (wholeTags c d t)) :
    LeafPlan.run d a s x (pick c 41 74) 8 (borrowed c d a)
      (wholeTags c d t) := by
  cases c
  all_goals
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok start)
      (LeafSlice.putLive rfl rfl) rfl ?_
    exact next

private abbrev prepared (c : Field) (d : Data) (a : Entry) :=
  let start := slot (word (pos c d))
  slots c d a [slot .unit, blank, blank, pointer d, blank, start, blank,
    start, blank, blank, blank, .dead]

private theorem prepare (c : Field) {t : Nat}
    (start : pos c d < 2 ^ 64)
    (next : LeafPlan.run d a s x (pick c 41 74) 16 (prepared c d a)
      (wholeTags c d t)) :
    LeafPlan.run d a s x (pick c 41 74) 8 (borrowed c d a)
      (wholeTags c d t) := by
  refine startRange c start ?_
  cases c
  all_goals
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl rfl (word_ok start)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

private theorem measure (c : Field)
    (h : Running d (some a) (marked c d a) s x)
    (tip : (x.path 1).tip = 2) (p : Attempt d a)
    (next : ∀ y t, Running d (some a) (marked c d a) s y → Owner y t →
      LeafPlan.run d a s y (pick c 42 75) 0 (measured c d a)
        (wholeTags c d t)) :
    LeafPlan.run d a s x (pick c 41 74) 2
      (pick c (keyData d a) (valueData d a))
      (pick c (keyTags d) (valueTags d)) := by
  have stop : pos c d + (input c a).length < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (bound c p) h.small) (by decide)
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have len := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) stop
  have fit := small c p
  refine page c h tip ?_
  intro z t hz full
  refine prepare c start ?_
  let field := c
  cases c
  all_goals
    refine WriterSteps.read (x := z) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafArgument.borrow hz field fit rfl rfl rfl)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro w vw zw fresh
    have hw := hz.extend vw zw
    refine WriterSteps.call (x := w) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl rfl
      (LeafArgument.length hw field fit fresh _) (word_ok len)
      (LeafSlice.putLive rfl rfl) ?_
    intro q vq wq
    exact next q t (hw.extend vq wq) (full.extend (zw.trans wq))

private abbrev summed (c : Field) (d : Data) (a : Entry) :=
  slots c d a [slot .unit, blank, blank, pointer d, blank,
    slot (word (pos c d)), slot (word (LeafOffset.stop c d a)), .dead,
    .dead, .dead, blank, .dead]

-- The overflow assertion consumes only the flag. The sum remains in the
-- first field until the range takes its upper endpoint.
private abbrev pending (c : Field) (d : Data) (a : Entry) :=
  let start := slot (word (pos c d))
  slots c d a [slot .unit, blank, blank, pointer d, blank, start, blank,
    start, slot (word (input c a).length), .dead,
    .partialTuple [some (word (LeafOffset.stop c d a)), none], .dead]

private theorem unpack (c : Field) {t : Nat}
    (stop : pos c d + (input c a).length < 2 ^ 64)
    (next : LeafPlan.run d a s x (pick c 43 76) 3 (summed c d a)
      (wholeTags c d t)) :
    LeafPlan.run d a s x (pick c 43 76) 0 (pending c d a)
      (wholeTags c d t) := by
  cases c
  all_goals
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (LeafIncrement.moveSum rfl rfl rfl) (word_ok stop)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

private theorem addEnd (c : Field) {t : Nat}
    (stop : pos c d + (input c a).length < 2 ^ 64)
    (next : LeafPlan.run d a s x (pick c 43 76) 3 (summed c d a)
      (wholeTags c d t)) :
    LeafPlan.run d a s x (pick c 42 75) 0 (measured c d a)
      (wholeTags c d t) := by
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have len := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) stop
  let field := c
  cases c
  all_goals
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (binary rfl rfl (add start len stop)) (pair_ok stop)
      (LeafSlice.putLive rfl rfl) rfl ?_
    refine LeafIncrement.pass rfl rfl rfl rfl rfl rfl rfl ?_
    exact unpack field stop next

private abbrev ranged (c : Field) (d : Data) (a : Entry) (used : LocalSlot) :=
  let r := slot (.range (UInt64.ofNat (pos c d))
    (UInt64.ofNat (LeafOffset.stop c d a)))
  slots c d a ([slot .unit, blank, blank, pointer d, r] ++
    ([used, used] ++ dead 3 ++ [blank, .dead]))

-- Building the range moves both bounds. The following StorageDead
-- statements end the lifetime of each temporary before indexing.
private theorem dropBounds (c : Field) {t : Nat}
    (next : LeafPlan.run d a s x (pick c 43 76) 6 (ranged c d a .dead)
      (wholeTags c d t)) :
    LeafPlan.run d a s x (pick c 43 76) 4 (ranged c d a blank)
      (wholeTags c d t) := by
  cases c
  all_goals
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

private theorem makeRange (c : Field) {t : Nat}
    (stop : pos c d + (input c a).length < 2 ^ 64)
    (next : LeafPlan.run d a s x (pick c 43 76) 6 (ranged c d a .dead)
      (wholeTags c d t)) :
    LeafPlan.run d a s x (pick c 43 76) 3 (summed c d a)
      (wholeTags c d t) := by
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have after := dropBounds c next
  cases c
  all_goals
    refine TbTrace.assign rfl rfl rfl rfl rfl
      (SharedWord.aggregateRange start stop (TbTrace.moved rfl rfl rfl rfl)
        (TbTrace.moved rfl rfl rfl rfl)) rfl
      (LeafSlice.putLive rfl rfl) rfl ?_
    exact after

private theorem index (c : Field) {t : Nat}
    (h : Running d (some a) (marked c d a) s x)
    (full : Owner x t) (p : Attempt d a)
    (next : ∀ y u, Running d (some a) (marked c d a) s y → Owner y u →
      LeafPlan.run d a s y (pick c 44 77) 0 (indexed c d a)
        (rangeTags c d u)) :
    LeafPlan.run d a s x (pick c 42 75) 0 (measured c d a)
      (wholeTags c d t) := by
  have room := bound c p
  have stop : pos c d + (input c a).length < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt room h.small) (by decide)
  refine addEnd c stop ?_
  refine makeRange c stop ?_
  let us := rangeTags c d
  cases c
  all_goals
    refine h.index (us := us) full room rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (TbTrace.argument rfl rfl rfl rfl
        (TbTrace.argument rfl rfl rfl rfl rfl)) rfl rfl rfl rfl
      (fun _ => LeafSlice.putLive rfl rfl) ?_
    intro y u hy range
    exact next y u hy range

private abbrev atCopy (c : Field) (d : Data) (a : Entry)
    (dst src : LocalSlot) :=
  slots c d a ([slot .unit, dst, destination c d a] ++
    (dead 7 ++ [blank, src]))

-- The copy moves the two call operands. The original indexed slice still
-- carries its tag until StorageDead clears it.
private theorem cleanup (c : Field) (t : Nat)
    (next : LeafPlan.run d a s x (pick c 45 78) 4
      (pick c (budget d a) (LeafLocals.finish d a)) (tags c d)) :
    LeafPlan.run d a s x (pick c 45 78) 0 (atCopy c d a blank blank)
      (rangeTags c d t) := by
  cases c
  all_goals
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    exact next

private abbrev destTags (c : Field) (d : Data) (t u : Nat) :=
  (rangeTags c d t).set (pick c 101 165) (tag u)

-- Both copy operands are moved. Their slots and tags clear together,
-- while the indexed page reference stays live across the call.
private theorem copyArgsAt (c : Field) (d : Data) (a : Entry) (t u q : Nat)
    (st : StateTb) :
    evalArgOperandsTb body_1.locals (atCopy c d a (destination c d a)
      (slot (arg (LeafArgument.id c) (input c a))))
      ((destTags c d t u).set (pick c 111 175) (tag q)) st
      [.move ⟨pick c 101 165, []⟩, .move ⟨pick c 111 175, []⟩] =
      .ok (copyArgs (LeafArgument.id c) (pos c d) (input c a),
        [tag u, tag q], atCopy c d a blank blank, rangeTags c d t, st) := by
  cases c
  all_goals
    exact TbTrace.argument rfl rfl rfl rfl (TbTrace.argument rfl rfl rfl rfl rfl)

private theorem store (c : Field) {t u q : Nat}
    (h : Running d (some a) (marked c d a) s x)
    (dest : Owner x u) (src : (x.path (LeafArgument.id c)).reader q)
    (p : Attempt d a)
    (next : ∀ r y, Running d (some a) (copied c d a) r y →
      (y.path 1).tip = 2 →
      LeafPlan.run d a r y (pick c 45 78) 4
        (pick c (budget d a) (LeafLocals.finish d a)) (tags c d)) :
    LeafPlan.run d a s x (pick c 44 77) 5
      (atCopy c d a (destination c d a)
        (slot (arg (LeafArgument.id c) (input c a))))
      ((destTags c d t u).set (pick c 111 175) (tag q)) := by
  have room := bound c p
  have source := LeafArgument.found h c
  let field := c
  cases c
  all_goals
    refine h.copy dest (.inr src) source (by decide) room
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (copyArgsAt field d a t u q _)
      rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro w page hw _
    let ⟨ok, root⟩ := hw.resetPage
    exact cleanup (s := update s page) (x := w.trim 1 2) field t
      (next _ _ ok root)

private theorem copy (c : Field) {t : Nat}
    (h : Running d (some a) (marked c d a) s x)
    (range : Owner x t) (p : Attempt d a)
    (next : ∀ u y, Running d (some a) (copied c d a) u y →
      (y.path 1).tip = 2 →
      LeafPlan.run d a u y (pick c 45 78) 4
        (pick c (budget d a) (LeafLocals.finish d a)) (tags c d)) :
    LeafPlan.run d a s x (pick c 44 77) 0 (indexed c d a)
      (rangeTags c d t) := by
  have room := bound c p
  have fit := small c p
  let field := c
  cases c
  all_goals
    refine h.reborrow range room rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro y hy dest
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
    refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
      rfl rfl (LeafArgument.borrow hy field fit rfl rfl rfl)
      rfl (LeafSlice.putLive rfl rfl) rfl ?_
    intro z valid grows src
    have hz := hy.extend valid grows
    exact store (s := s) (x := z) (t := t) field hz (dest.extend grows)
      src p next

/-- Copy the key into its reserved range and restore the page writer
before the budget check. -/
theorem key (h : Running d (some a) (markedKey d a) s x)
    (tip : (x.path 1).tip = 2) (p : Attempt d a)
    (next : ∀ u y, Running d (some a) (mid d a) u y →
      (y.path 1).tip = 2 →
      LeafPlan.run d a u y 45 4 (budget d a) (budgetTags d)) :
    LeafPlan.run d a s x 41 2 (keyData d a) (keyTags d) := by
  refine measure .key h tip p ?_
  intro y t hy full
  refine index .key hy full p ?_
  intro z u hz range
  exact copy .key hz range p next

/-- Copy the value into the page containing the key and restore the page
writer before the counter increment. -/
theorem value (h : Running d (some a) (markedValue d a) s x)
    (tip : (x.path 1).tip = 2) (p : Attempt d a)
    (next : ∀ u y, Running d (some a) (after d a).page u y →
      (y.path 1).tip = 2 →
      LeafPlan.run d a u y 78 4 (LeafLocals.finish d a) (finalTags d)) :
    LeafPlan.run d a s x 74 2 (valueData d a) (valueTags d) := by
  refine measure .value h tip p ?_
  intro y t hy full
  refine index .value hy full p ?_
  intro z u hz range
  exact copy .value hz range p next

end LeafPayload

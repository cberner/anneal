-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafArray
import LeafLocals
import LeafIncrement
import LeafCheckWidths
import LeafBudget
import LeafPositions
import LeafMarkSlot
import LeafPayload

namespace LeafMark
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart
open LeafSlots (head checks tags dead blank plain tail)
open LeafWidth (Field)
open LeafPlan
open LeafLocals
open WriterSlice (pick)
open LeafArgument (input)
open LeafOffset
open LeafTable
open LeafEncode
open LeafArray

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap} {t u id root q : Nat}

abbrev copied (c : Field) (d : Data) (a : Entry) (id : Nat) :=
  let tail := dead 6 ++ (blank :: suffix c d (pointer d))
  let src := [blank, .dead, ptr id, LocalSlot.indirect ⟨id, 0⟩] ++ tail
  address c d a ([slot .unit, blank, slot (part (off c d) 4)] ++
    (dead 6 ++ (blank :: src)))

abbrev movedTags (c : Field) (d : Data) (u q : Nat) :=
  ((tagList c d (tag 2)).set (pick c 81 145) (tag u)).set
    (pick c 91 155) (tag q)

theorem copy (c : Field) {v : Nat}
    (h : Running d (some a) (page c d a) s x [temp c d a id])
    (owner : Owner x t) (held : Held x s (temp c d a id) root)
    (reader : (x.path id).reader v)
    (outside : 4 < id) (bound : off c d + 4 ≤ (page c d a).length)
    (next : ∀ y st, Running d (some a) (output c d a) st y [temp c d a id] →
      Held y st (temp c d a id) root →
      LeafPlan.run d a st y (pick c 39 72) 0
        (copied c d a id) (movedTags c d u q)) :
    LeafPlan.run d a s x (pick c 38 71) 5
      (wide c d a id) (sourceTags c d t u q v) := by
  have ne := Nat.ne_of_gt (Nat.lt_trans (show 1 < 4 by decide) outside)
  let st := LeafState.update s (output c d a)
  let data := bytes c d a
  have found : findAllocation id s.mem.allocations =
      some ⟨id, 0, .mut, storage data, true⟩ := held.lookup
  cases c
  all_goals
    refine h.copy owner (.inr reader) found ne bound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (TbTrace.argument rfl rfl rfl rfl (TbTrace.argument rfl rfl rfl rfl rfl))
      rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
    intro y newPage live kept
    exact next y st live (held.update ne kept newPage)

abbrev retiredSlots (c : Field) (d : Data) (a : Entry) (id : Nat) :=
  let tail := dead 7 ++ (blank :: suffix c d (pointer d))
  let src := [.dead, .dead, ptr id] ++ tail
  address c d a ([slot .unit, .dead, slot (part (off c d) 4)] ++
    (dead 6 ++ (blank :: src)))

private theorem clear (c : Field)
    (next : stored c d a s x) :
    LeafPlan.run d a s x (pick c 39 72) 3
      (retiredSlots c d a id) (movedTags c d u q) := by
  cases c
  all_goals
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    exact steps 5 rfl next

theorem retire (c : Field)
    (h : Running d (some a) (output c d a) s x [temp c d a id])
    (held : Held x s (temp c d a id) root) (outside : 4 < id)
    (next : ∀ st y, Running d (some a) (output c d a) st y →
      (y.path 1).tip = 2 → stored c d a st y) :
    LeafPlan.run d a s x (pick c 39 72) 0
      (copied c d a id) (movedTags c d u q) := by
  let st := dispose s (temp c d a id)
  have gone : ∀ b, b ∈ replaceAllocation (retired (temp c d a id))
      [temp c d a id] → b.live = false := by
    intro b hit
    simp only [temp, WriterSpill.allocation, retired, replaceAllocation,
      Nat.beq_refl, ite_true] at hit
    rw [List.mem_singleton.mp hit]
  cases c
  all_goals
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine h.dead held rfl rfl outside rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (LeafSlice.setLive rfl _) (LeafSlice.setLive rfl _) ?_
    intro y live _
    let ⟨ok, tip⟩ := (live.collect gone).resetPage
    exact clear (id := id) (u := u) (q := q) _
      (next st (y.trim 1 2) ok tip)

-- From the table slot selected by the caller, write exactly one
-- little-endian endpoint, release its backing array and restore the
-- page tag for the payload write.
theorem writeEnd (c : Field) (h : Running d (some a) (page c d a) s x)
    (tip : (x.path 1).tip = 2) (p : Attempt d a) (var : c.width d = none)
    (fit : stop c d a < 4294967296)
    (next : ∀ st y, Running d (some a) (output c d a) st y →
      (y.path 1).tip = 2 → stored c d a st y) :
    loaded c d a s x := by
  refine LeafTable.index c h tip p var ?_
  intro y t u hy dest
  refine LeafLength.measure c hy dest p ?_
  intro z hz owned
  refine LeafEncode.run c fit ?_
  refine LeafArray.borrow c hz owned ?_
  intro w st hw held read active
  refine LeafArray.reborrow c hw active held read ?_
  intro b hb owner kept fresh
  refine LeafArray.cast c hb owner kept fresh ?_
  intro f hf own live wide
  refine copy c hf own live wide h.next (tableBound c p var) ?_
  intro r sr hr alive
  exact retire c hr alive h.next next

end LeafMark

namespace LeafPlan
open Trusted.MirSemantics Spec LeafContext

theorem Plan.returned {d : Data} {a : Entry} (p : Plan d a) :
    outcome d a = .returned ⟨.unit, result d a⟩ := by
  unfold outcome
  have key := LeafOffset.narrow .key p
  have value := LeafOffset.narrow .value p
  rw [ite_eq_right (fun h => Nat.not_le_of_gt (key h.1) h.2),
    ite_eq_right (fun h => Nat.not_le_of_gt (value h.1) h.2)]

end LeafPlan

namespace LeafComplete
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart
open LeafSlots (head checks tags dead blank plain tail)
open LeafWidth (Field)
open LeafPlan
open LeafLocals

-- All spilled operands have been retired by the time append returns.
-- Drop the two cursors, the row index and the key usage counter.
abbrev finalSlots (d : Data) (a : Entry) :=
  let pointers := [keyPtr d, pointer d, valPtr d, pointer d]
  let suffix := assertion .dead ++ trailing pointers
  let endKey := table ++ (offset ++ (LeafLocals.payload ++ suffix))
  let empty := dead 7 ++ (blank :: (dead 6 ++
    (blank :: (dead 3 ++ (blank :: .dead :: endKey)))))
  head a ++ (checks ++ (checks ++ empty))

private theorem clean (d : Data) (a : Entry) (z : StateTb) :
    tbRetireSlots z (finalSlots d a) = .ok z := rfl

private theorem last {d : Data} {a : Entry} {s : StateTb} {x : Heap}
    (h : Running d (some a) (after d a).page s x) (p : Plan d a) :
    LeafPlan.run d a s x 79 0
      ((LeafLocals.finish d a).set 176
        (.partialTuple [some (word (d.index + 1)), none])) (finalTags d) := by
  have le : d.index + 1 ≤ d.count := p.safe.1
  unfold LeafPlan.run
  rw [p.returned]
  refine LeafIncrement.store h le rfl rfl rfl rfl ?_
  intro z ok saved image
  refine steps 5 (t := atFrame (LeafIncrement.updated d s) {id := 1} z 1 79 6
    (finalSlots d a) (finalTags d)) rfl ?_
  have len := (h.stored.update (after d a) h.length le).length
  exact LeafReturn.finish image saved ok len rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (clean d a)

theorem run {d : Data} {a : Entry} {s : StateTb} {x : Heap}
    (h : Running d (some a) (after d a).page s x) (tip : (x.path 1).tip = 2)
    (p : Plan d a) :
    LeafPlan.run d a s x 78 4 (LeafLocals.finish d a) (finalTags d) := by
  have le : d.index + 1 ≤ d.count := p.safe.1
  refine LeafIncrement.add h tip le rfl rfl rfl rfl ?_
  intro y hy _
  refine LeafIncrement.pass (n := d.index + 1) rfl rfl rfl rfl rfl rfl rfl ?_
  exact last hy p

end LeafComplete

namespace LeafAppend
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart
open LeafSlots (head checks tags dead blank plain tail)
open LeafWidth (Field)
open LeafPlan
open LeafLocals

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap}

private theorem value (p : Plan d a)
    (h : Running d (some a) (markedValue d a) s x)
    (tip : (x.path 1).tip = 2) :
    LeafPlan.run d a s x 74 2 (valueData d a) (valueTags d) := by
  refine LeafPayload.value h tip p.toAttempt ?_
  intro st y hy root
  exact LeafComplete.run hy root p

private theorem key (p : Attempt d a)
    (h : Running d (some a) (markedKey d a) s x)
    (tip : (x.path 1).tip = 2)
    (next : ∀ u y, Running d (some a) (mid d a) u y → (y.path 1).tip = 2 →
      LeafPlan.run d a u y 50 5 (valueTable d a) (budgetTags d)) :
    LeafPlan.run d a s x 41 2 (keyData d a) (keyTags d) := by
  refine LeafPayload.key h tip p ?_
  intro u y hy root
  exact LeafBudget.check hy root p (next u)

private theorem valueTableRun (p : Plan d a)
    (hz : Running d (some a) (mid d a) s x)
    (tipZ : (x.path 1).tip = 2) :
    LeafPlan.run d a s x 50 5 (valueTable d a) (budgetTags d) := by
  refine LeafMarkSlot.value hz tipZ p.toAttempt ?_ ?_
  · intro w hw tw var
    refine LeafMark.writeEnd .value hw tw p.toAttempt var
      (LeafOffset.narrow .value p var) ?_
    intro st r hr tr
    have page : markedValue d a = LeafOffset.output .value d a := by
      unfold markedValue Column.mark
      rw [show d.layout.values.width = none from var]
      rfl
    rw [← page] at hr
    have go := value p hr tr
    unfold valueData valueTags valPtr valTag at go
    rw [var] at go
    exact go
  · intro w n hw tw fixed
    have page : markedValue d a = mid d a := by
      unfold markedValue Column.mark
      rw [show d.layout.values.width = some n from fixed]
      rfl
    rw [← page] at hw
    exact value p hw tw

theorem positions (p : Attempt d a)
    (h : Running d (some a) d.page s x) (tip : (x.path 1).tip = 2)
    (next : ∀ u y, Running d (some a) d.page u y → (y.path 1).tip = 2 →
      LeafPlan.run d a u y 25 1 (LeafMarkSlot.placed a (k d) (v d))) :
    Runs (api 1) tbProgramMeta (fun o => o = LeafPlan.outcome d a)
      (appendStart s x a) := by
  unfold appendStart LeafContext.first SharedFrame.first
  rw [LeafSlots.init, LeafSlots.initTags]
  refine LeafCheckWidths.run h tip p ?_
  intro u y hy root
  exact LeafPositions.place hy root p (next u)

-- The value conversion can fail after the key has already been written.
theorem throughKey (p : Attempt d a)
    (fit : d.c.keyWidth = none → k d + a.1.length < 4294967296)
    (hz : Running d (some a) d.page s x) (tipZ : (x.path 1).tip = 2)
    (next : ∀ u y, Running d (some a) (mid d a) u y → (y.path 1).tip = 2 →
      LeafPlan.run d a u y 50 5 (valueTable d a) (budgetTags d)) :
    LeafPlan.run d a s x 25 1 (LeafMarkSlot.placed a (k d) (v d)) := by
  refine LeafMarkSlot.key hz tipZ p ?_ ?_
  · intro w hw tw var
    refine LeafMark.writeEnd .key hw tw p var (fit var) ?_
    intro st r hr tr
    have page : markedKey d a = LeafOffset.output .key d a := by
      unfold markedKey Column.mark
      rw [show d.layout.keys.width = none from var]
      rfl
    rw [← page] at hr
    have go := key p hr tr next
    unfold keyData keyTags keyPtr keyTag at go
    rw [var] at go
    exact go
  · intro w n hw tw fixed
    have page : markedKey d a = d.page := by
      unfold markedKey Column.mark
      rw [show d.layout.keys.width = some n from fixed]
      rfl
    rw [← page] at hw
    exact key p hw tw next

-- The calls cover both width choices and the first and subsequent rows.
-- A fixed-width column skips the table write and its temporary loans.
theorem run (p : Plan d a) : LeafExec.Returns 1
    "rust-path-v1::tree_store::btree_base::RawLeafBuilder::<'a>::append"
    (LeafInput.append d.page d.bs a) (result d a) := by
  have attempt := p.toAttempt
  refine LeafStart.append (d := d) p.stored attempt.keySmall attempt.valueSmall ?_
  intro s x h tip
  unfold post
  rw [← p.returned]
  refine positions attempt h tip ?_
  intro u y hy root
  exact throughKey attempt (LeafOffset.narrow .key p) hy root
    (fun _ _ h tip => valueTableRun p h tip)

end LeafAppend

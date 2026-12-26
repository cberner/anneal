-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawReturn
import RawPlace
import RawPayloadKey
import SharedSubslice
import WriterLive

namespace RawExit
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open RawMir RawContext RawState RawFlow RawPlace WriterHeap
open SharedFrame (Stack)

variable {d : Data} {page key : Bytes} {s : StateTb} {x : Heap}
  {ls : List Allocation} {i : Index}

-- Only variable-width keys use the offset table, so only that path
-- initializes the page pointer in local 154.
abbrev offsetPtr (d : Data) (a : Args) :=
  LocalSlot.immediate
    (if a.width.isSome then none else some (PageInput.view d.page))

abbrev finalTags (a : Args) :=
  nthTags ++ [tag 2, tag 2, if a.width.isSome then .none else tag 2,
    tag 2, .none, .none]

-- Block 64 clears the key, child and checksum offsets in locals 84, 53 and 30.
abbrev finalSlots (d : Data) (a : Args) :=
  let tail := nthTail [pointer d, pointer d, offsetPtr d a, pointer d,
    blank, blank]
  let child := .dead :: (nthPtr ++ (field ++ tail))
  nthPrefix a (.dead :: (countSlots ++ (field ++ child)))

-- The return slot and four immediate arguments precede the spilled row.
-- Every remaining slot is dead or immediate.
private theorem retire (d : Data) (a : Args) {z out : StateTb}
    (step : deallocateLocalTb z (.indirect ⟨a.row.id, 0⟩) = .ok out) :
    tbRetireSlots z (finalSlots d a) = .ok out := by
  change tbRetireSlots z (.indirect ⟨a.row.id, 0⟩ ::
    (finalSlots d a).drop 6) = .ok out
  rw [tbRetireSlots, step]
  rfl

-- The row is first among the pending allocations. Retiring it leaves
-- only dead entries after the caller's allocations.
private theorem collected (h : Running d (some key) page s x ls)
    (k : Kept (some i) ls s x) :
    Image d (some key) page d.bs (dispose s i.slot) [] := by
  let ⟨gt, held⟩ := k.active i rfl
  have image := h.toImage.disposeSlot held rfl gt
  let ⟨past, old, allocs⟩ := image.allocs
  let ⟨rest, dead, shape⟩ := k.shape
  have eq : replaceAllocation (retired i.slot) ls = retired i.slot :: rest := by
    rw [shape]
    change replaceAllocation (retired i.slot) (i.slot :: rest) = _
    rw [replaceAllocation, show Nat.beq i.slot.allocId
      (retired i.slot).allocId = true from Nat.beq_refl _]
    rfl
  refine ⟨image.caller, past ++ (retired i.slot :: rest), ?_, ?_⟩
  · intro b mem
    cases List.mem_append.mp mem with
    | inl prior => exact old b prior
    | inr later =>
      cases later with
      | head => rfl
      | tail _ hb => exact dead b hb
  · rw [List.append_nil, ← eq]
    exact allocs

private theorem close (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x) (f : FrameTb) :
    let st := {s with frames := [f]}
    ∃ y : Heap, tbExitFrameAndClean (x.apply st) 1 (finalSlots d a) =
      .ok (y.apply (dispose st a.row.slot)) := by
  let st := {s with frames := [f]}
  let ⟨tree, exit, popped, valid⟩ :=
    release h.toImage h.toSaved h.valid h.stored.length
  let y : Heap := {x.trim 2 (receiverTag (some a.key)) with tree}
  let ⟨gt, held⟩ := k.active a.row rfl
  have writer : (y.path a.row.id).writer a.row.root := by
    unfold y
    rw [trim_away _ (Nat.ne_of_lt (Nat.lt_trans (show 2 < 3 by decide) gt))]
    exact held.writer
  have free : ∀ u, ¬ Protects tree.frames a.row.id u := by
    rw [popped]
    intro u lock
    let ⟨_, mem, _⟩ := lock
    cases mem
  let ⟨z, step, _⟩ := WriterRetire.deallocate (s := st) (x := y)
    valid held.lookup rfl rfl writer free held.root
  refine ⟨z, ?_⟩
  dsimp only [tbExitFrameAndClean, Heap.apply, st]
  rw [exit]
  exact retire d a step

/-- Return from `write_nth_key` after the eight statements in block 64.
The caller receives the updated page and receiver and the unchanged key. -/
theorem finish (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x) :
    Runs (api 2) tbProgramMeta
      (RawReturn.post (RawInput.caller page d.bs (some a.key)))
      (atFrame s {id := 1} x 2 64 8 (finalSlots d a) (finalTags a)) := by
  let f := Stack.frame {id := 1} 2 64 8 (finalSlots d a) (finalTags a)
  let st := {s with frames := [f]}
  let ⟨y, clean⟩ := close a h k f
  let out := y.apply (dispose st a.row.slot)
  have last := SharedFinish.lastStep (p := api 2) (mi := tbProgramMeta)
    (st := x.apply st) (f := f) (b := body_2) (out := out) (tv' := .none)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl clean rfl rfl
    (RawReturn.extract (collected h k) (finalSlots d a)) rfl rfl rfl rfl rfl rfl
  exact .done last rfl

end RawExit

namespace RawPayload
open SharedHeap Trusted.MirAst Trusted.MirSemantics TbTrace
open Spec (Bytes word)
open WriterHeap SharedArith RawContext RawState RawFlow
open RawPlace (Args blank dead endPos fromStart nthTags payload pointer table
  wordAt)
open LeafInput (arg)

variable {d : Data} {s : StateTb} {x : Heap} {ls : List Allocation}
  {page : Bytes} {post : TerminalOut → Prop} {t u : Nat}

-- At the join in block 55, the switch has moved the flag in local 93.
-- Only the variable-width path has initialized the pointer in local 154.
abbrev slots (d : Data) (a : Args) :=
  fromStart a ([slot .unit, blank, .dead, .dead] ++
    (endPos ++ (table ++ (dead 7 ++ (payload ++
      [pointer d, pointer d, RawExit.offsetPtr d a, blank, blank, blank])))))

abbrev tags (a : Args) :=
  nthTags ++ [tag 2, tag 2, if a.width.isSome then .none else tag 2,
    .none, .none, .none]

-- Locals 140 through 151 hold the range, references and copy result.
-- The page pointer in local 155 survives all of those temporaries.
private abbrev frame (d : Data) (a : Args) (temps : Slots) (last : LocalSlot) :=
  fromStart a (dead 4 ++ (endPos ++ (table ++ (dead 7 ++ (temps ++
    [pointer d, pointer d, RawExit.offsetPtr d a, last, blank, blank])))))

private abbrev here (d : Data) (a : Args) (temps : Slots) :=
  frame d a temps (pointer d)

private abbrev wholeTags (a : Args) (t : Nat) :=
  (RawExit.finalTags a).set 143 (tag t)

private abbrev borrowed (d : Data) (a : Args) :=
  here d a ([slot .unit, blank, blank, pointer d] ++
    (dead 6 ++ [blank, .dead]))

private theorem setup (d : Data) (a : Args)
    (next : RawPlace.run .offset post s x 60 2 (frame d a payload blank)
      (tags a)) :
    RawPlace.run .offset post s x 55 0 (slots d a) (tags a) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  -- The captured false flag selects block 59, skipping the debug assertion.
  refine steps 2 rfl ?_
  dsimp only
  refine steps 2 rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

private theorem borrowPage (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (kind : d.kind = .branch a.width a.n (a.i + 1))
    (tip : (x.path 1).tip = 2)
    (next : ∀ y v, Running d (some a.key) page s y ls →
      Kept (some a.row) ls s y → Owner y v →
      RawPlace.run .offset post s y 60 8 (borrowed d a) (wholeTags a v)) :
    RawPlace.run .offset post s x 60 2 (frame d a payload blank) (tags a) := by
  have pageRef := RawSlice.pageRef h.ready h.backing h.length
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine RawSlice.copy (mode := .mut) h.ready (h.live tip) pageRef rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl (by rw [kind]; rfl) rfl rfl
    (LeafSlice.putLive rfl rfl) ?_
  intro y valid grows
  have hy := h.extend valid grows
  refine hy.reborrow (k := 0) (n := d.page.length) hy.owner
    (Nat.le_of_eq ((Nat.zero_add _).trans h.length.symm))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (LeafSlice.putLive rfl rfl) ?_
  intro z hz full clear
  exact next z y.next hz ((k.extend grows).away clear) full

private abbrev started (d : Data) (a : Args) :=
  here d a ([slot .unit, blank, blank, pointer d, blank, wordAt a.start] ++
    (dead 4 ++ [blank, .dead]))

private abbrev lengthAt (d : Data) (a : Args) (len : LocalSlot) :=
  let start := wordAt a.start
  here d a [slot .unit, blank, blank, pointer d, blank, start, blank,
    start, len, blank, blank, .dead]

private theorem startRange (d : Data) (a : Args) (fit : a.start < 2 ^ 64)
    (next : RawPlace.run .offset post s x 60 11 (started d a) (wholeTags a t)) :
    RawPlace.run .offset post s x 60 8 (borrowed d a) (wholeTags a t) := by
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fit)
    (LeafSlice.putLive rfl rfl) rfl ?_
  exact next

private theorem prepare (d : Data) (a : Args) (fit : a.start < 2 ^ 64)
    (next : RawPlace.run .offset post s x 60 16 (lengthAt d a blank)
      (wholeTags a t)) :
    RawPlace.run .offset post s x 60 8 (borrowed d a) (wholeTags a t) := by
  refine startRange d a fit ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok fit)
    (LeafSlice.putLive rfl rfl) rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

private abbrev measured (d : Data) (a : Args) :=
  lengthAt d a (wordAt a.key.length)

private theorem measure (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x) (full : Owner x t)
    (small : a.key.length < 9223372036854775808)
    (next : ∀ y, Running d (some a.key) page s y ls →
      Kept (some a.row) ls s y → Owner y t →
      RawPlace.run .offset post s y 61 0 (measured d a) (wholeTags a t)) :
    RawPlace.run .offset post s x 60 16 (lengthAt d a blank)
      (wholeTags a t) := by
  have fit : a.key.length < 2 ^ 64 := Nat.lt_trans small (by decide)
  refine WriterSteps.read (x := x) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (keyBorrow h small rfl rfl rfl) rfl (LeafSlice.putLive rfl rfl)
    rfl ?_
  intro y vy xy fresh
  have hy := h.extend vy xy
  refine WriterSteps.call (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl rfl
    (keyLen hy small fresh _) (word_ok fit) (LeafSlice.putLive rfl rfl) ?_
  intro z vz yz
  have xz := xy.trans yz
  exact next z (h.extend vz xz) (k.extend xz) (full.extend xz)

-- Moving the overflow flag leaves the upper endpoint in the first field.
private abbrev pending (d : Data) (a : Args) :=
  let start := wordAt a.start
  here d a [slot .unit, blank, blank, pointer d, blank, start, blank,
    start, wordAt a.key.length, .dead, .partialTuple [some (word a.stop), none],
    .dead]

private abbrev summed (d : Data) (a : Args) :=
  here d a [slot .unit, blank, blank, pointer d, blank,
    wordAt a.start, wordAt a.stop, .dead, .dead, .dead, blank, .dead]

private abbrev ranged (d : Data) (a : Args) :=
  let r := slot (.range (UInt64.ofNat a.start) (UInt64.ofNat a.stop))
  here d a ([slot .unit, blank, blank, pointer d, r] ++
    (dead 5 ++ [blank, .dead]))

private theorem addEnd (d : Data) (a : Args) (stop : a.stop < 2 ^ 64)
    (next : RawPlace.run .offset post s x 62 0 (pending d a) (wholeTags a t)) :
    RawPlace.run .offset post s x 61 0 (measured d a) (wholeTags a t) := by
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  have len := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) stop
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (add start len stop)) (pair_ok stop)
    (LeafSlice.putLive rfl rfl) rfl ?_
  exact steps 1 rfl next

private theorem unpack (d : Data) (a : Args) (stop : a.stop < 2 ^ 64)
    (next : RawPlace.run .offset post s x 62 3 (summed d a) (wholeTags a t)) :
    RawPlace.run .offset post s x 62 0 (pending d a) (wholeTags a t) := by
  refine TbTrace.assign rfl rfl rfl rfl rfl (TbTrace.useInt rfl)
    (word_ok stop)
    (LeafSlice.putLive rfl rfl) rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

private theorem makeRange (d : Data) (a : Args) (stop : a.stop < 2 ^ 64)
    (next : RawPlace.run .offset post s x 62 6 (ranged d a) (wholeTags a t)) :
    RawPlace.run .offset post s x 61 0 (measured d a) (wholeTags a t) := by
  have start := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop
  refine addEnd d a stop ?_
  refine unpack d a stop ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (SharedWord.aggregateRange start stop (TbTrace.moved rfl rfl rfl rfl)
      (TbTrace.moved rfl rfl rfl rfl)) rfl
    (LeafSlice.putLive rfl rfl) rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact next

private abbrev destination (a : Args) := slot (part a.start a.key.length)

private abbrev indexed (d : Data) (a : Args) :=
  here d a ([slot .unit, blank, destination a, blank, blank] ++
    (dead 5 ++ [blank, .dead]))

private abbrev rangeTags (a : Args) (t : Nat) :=
  (RawExit.finalTags a).set 142 (tag t)

private theorem index (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x) (full : Owner x t)
    (bound : a.start + a.key.length ≤ page.length)
    (next : ∀ y v, Running d (some a.key) page s y ls →
      Kept (some a.row) ls s y → Owner y v →
      RawPlace.run .offset post s y 63 0 (indexed d a) (rangeTags a v)) :
    RawPlace.run .offset post s x 62 6 (ranged d a) (wholeTags a t) := by
  refine h.index (us := rangeTags a) full bound rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (TbTrace.argument rfl rfl rfl rfl
      (TbTrace.argument rfl rfl rfl rfl rfl)) rfl rfl rfl rfl
    (fun _ => LeafSlice.putLive rfl rfl) ?_
  intro y v hy range grows
  exact next y v hy (k.keep grows) range

private abbrev atCopy (d : Data) (a : Args) (dst src : LocalSlot) :=
  here d a ([slot .unit, dst, destination a] ++ (dead 7 ++ [blank, src]))

-- After the two call operands move, the indexed slice in 142 still has
-- its tag. The spilled row stays live until the frame exits.
private theorem cleanup (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x) (t : Nat) :
    RawPlace.run .offset
      (RawReturn.post (RawInput.caller page d.bs (some a.key)))
      s x 64 0 (atCopy d a blank blank) (rangeTags a t) := by
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl rfl
    (LeafSlice.putLive rfl rfl) rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  exact RawExit.finish (s := s) (x := x) a h k

private abbrev result (d : Data) (a : Args) (page : Bytes) :=
  RawReturn.post (RawInput.caller (BranchBuild.write page a.start a.key)
    d.bs (some a.key))

private abbrev copyTags (a : Args) (t u q : Nat) :=
  ((rangeTags a t).set 141 (tag u)).set 151 (tag q)

private theorem store (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x) (dest : Owner x u)
    {q : Nat} (src : (x.path 3).reader q)
    (bound : a.start + a.key.length ≤ page.length) :
    RawPlace.run .offset (result d a page) s x 63 5
      (atCopy d a (destination a) (slot (arg 3 a.key))) (copyTags a t u q) := by
  refine h.copy dest (.inr src) h.keyAlloc (by decide) bound
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (TbTrace.argument rfl rfl rfl rfl (TbTrace.argument rfl rfl rfl rfl rfl))
    rfl rfl rfl rfl (LeafSlice.putLive rfl rfl) ?_
  intro y written hy grows
  exact cleanup a hy (k.write grows written) t

private theorem copy (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x) (range : Owner x t)
    (bound : a.start + a.key.length ≤ page.length) :
    RawPlace.run .offset (result d a page) s x 63 0 (indexed d a)
      (rangeTags a t) := by
  have small := Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
    (Nat.lt_of_le_of_lt bound h.small)
  refine h.reborrow range bound rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl (LeafSlice.putLive rfl rfl) ?_
  intro y hy dest away
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine TbTrace.allocate rfl rfl rfl rfl rfl rfl rfl ?_
  refine WriterSteps.read (x := y) (m := s.mem) rfl rfl rfl rfl rfl rfl
    rfl rfl (keyBorrow hy small rfl rfl rfl) rfl (LeafSlice.putLive rfl rfl)
    rfl ?_
  intro z valid grows src
  exact store (t := t) a (hy.extend valid grows) ((k.away away).extend grows)
    (dest.extend grows) src bound

/-- Complete the payload write in `write_nth_key` for either key layout.
The caller receives the updated page, the incremented builder and the key. -/
theorem run (a : Args) (h : Running d (some a.key) page s x ls)
    (k : Kept (some a.row) ls s x)
    (kind : d.kind = .branch a.width a.n (a.i + 1))
    (tip : (x.path 1).tip = 2) (bound : a.start + a.key.length ≤ page.length) :
    RawPlace.run .offset
      (RawReturn.post (RawInput.caller (BranchBuild.write page a.start a.key)
        d.bs (some a.key))) s x 55 0 (slots d a) (tags a) := by
  have endBound := Nat.lt_of_le_of_lt bound h.small
  have small := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) endBound
  have stop : a.stop < 2 ^ 64 := Nat.lt_trans endBound (by decide)
  refine setup d a ?_
  refine borrowPage a h k kind tip ?_
  intro y t hy ky whole
  refine prepare d a (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) stop) ?_
  refine measure a hy ky whole small ?_
  intro z hz kz full
  refine makeRange d a stop ?_
  refine index a hz kz full bound ?_
  intro w v hw kw range
  exact copy a hw kw range bound

end RawPayload

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawTemp
import RawExecSpec

namespace RawFlow
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext
open WriterEntry (byte slice)
open SharedEntry (seed)
open RawState

-- Taking the address of the row index for assert_eq! spills argument
-- five. Its slot stays indirect until the frame exits. The checksum,
-- pointer and offset arrays are shorter-lived stack allocations.
structure Index where
  id : Nat
  root : Nat
  row : Nat

noncomputable abbrev Index.slot (i : Index) :=
  WriterSpill.allocation i.id ⟨8, 3⟩ (LeafRecord.wordBytes i.row)

noncomputable def pending : Option Index → List Allocation
  | none => []
  | some i => [i.slot]

structure Kept (k : Option Index) (ls : List Allocation) (s : StateTb)
    (x : Heap) : Prop where
  shape : ∃ dead, (∀ a, a ∈ dead → a.live = false) ∧ ls = pending k ++ dead
  active : ∀ i, k = some i → 3 < i.id ∧ Held x s i.slot i.root
  prior : ∀ a, a ∈ ls → a.allocId < s.mem.nextAllocId
  readable : ∀ i, k = some i → (x.path i.id).active i.root

variable {k : Option Index} {ls : List Allocation} {s : StateTb} {x y : Heap}
  {t : Nat} {a : Allocation} {d : Data} {e : Option Bytes} {page : Bytes}

theorem empty (s : StateTb) (x : Heap) : Kept none [] s x :=
  ⟨⟨[], (fun _ h => nomatch h), rfl⟩, (fun _ h => nomatch h),
    (fun _ h => nomatch h), fun _ h => nomatch h⟩

theorem Kept.gone (h : Kept none ls s x) : ∀ b, b ∈ ls → b.live = false := by
  let ⟨_, dead, eq⟩ := h.shape
  rw [eq]
  exact dead

theorem Kept.extend (h : Kept k ls s x) (g : Preserves x y) :
    Kept k ls s y :=
  { h with active := fun i hi => ⟨(h.active i hi).1, (h.active i hi).2.extend g⟩
           readable := fun i hi => g.keep (h.readable i hi) }

private theorem keptAway (h : Kept k ls s x)
    (g : ∀ j, 1 ≠ j → y.path j = x.path j) (i : Index) (hi : k = some i) :
    (y.path i.id).active i.root := by
  rw [g _ (Nat.ne_of_lt (Nat.lt_trans (by decide) (h.active i hi).1))]
  exact h.readable i hi

theorem Kept.away (h : Kept k ls s x)
    (g : ∀ j, 1 ≠ j → y.path j = x.path j) : Kept k ls s y := by
  refine ⟨h.shape, ?_, h.prior, keptAway h g⟩
  intro i hi
  let ⟨gt, held⟩ := h.active i hi
  refine ⟨gt, held.lookup, held.root, ?_⟩
  change (y.path i.id).writer i.root
  rw [g _ (Nat.ne_of_lt (Nat.lt_trans (by decide) gt))]
  exact held.writer

theorem Kept.reset (h : Kept k ls s x) : Kept k ls s (x.trim 1 2) :=
  h.away (fun _ ne => trim_away x ne 2)

private theorem keptActive (h : Kept k ls s x)
    (g : Preserves (x.trim 1 t) (y.trim 1 t)) (i : Index) (hi : k = some i) :
    (y.path i.id).active i.root := by
  have ne := Nat.ne_of_lt (Nat.lt_trans (show 1 < 3 by decide) (h.active i hi).1)
  have carry := g.keep (id := i.id) (t := i.root)
  rw [trim_away _ ne, trim_away _ ne] at carry
  exact carry (h.readable i hi)

theorem Kept.keep (h : Kept k ls s x)
    (g : Preserves (x.trim 1 t) (y.trim 1 t)) : Kept k ls s y := by
  refine ⟨h.shape, ?_, h.prior, keptActive h g⟩
  intro i hi
  let ⟨gt, held⟩ := h.active i hi
  have ne := Nat.ne_of_lt (Nat.lt_trans (show 1 < 3 by decide) gt)
  have carry := g.writer i.id i.root
  rw [trim_away _ ne, trim_away _ ne] at carry
  exact ⟨gt, held.lookup, held.root, carry held.writer⟩

theorem Kept.write (h : Kept k ls s x)
    (g : Preserves (x.trim 1 t) (y.trim 1 t)) (bs : Bytes) :
    Kept k ls (update s bs) y := by
  refine ⟨h.shape, ?_, h.prior, keptActive h g⟩
  intro i hi
  let ⟨gt, held⟩ := h.active i hi
  exact ⟨gt, held.update (Nat.ne_of_gt (Nat.lt_trans (by decide) gt)) g bs⟩

theorem Kept.before (h : Kept k ls s x) (i : Index) (hi : k = some i) :
    i.id < s.mem.nextAllocId := by
  let ⟨_, _, eq⟩ := h.shape
  exact h.prior i.slot (by rw [eq, hi]; exact .head _)

theorem Kept.hold {lay : LayoutData} {bytes : List AllocByte}
    (h : Kept k ls s x) (p : Promoted d e page s x ls lay bytes y) :
    Kept k ls (WriterSpill.state s x.next lay bytes) y := by
  have read (i : Index) (hi : k = some i) : (y.path i.id).active i.root := by
    rw [WriterSpill.path_away p.forked (Nat.ne_of_gt (h.before i hi))]
    exact h.readable i hi
  refine ⟨h.shape, ?_, (fun a ha => Nat.lt_succ_of_lt (h.prior a ha)), read⟩
  intro i hi
  let ⟨gt, held⟩ := h.active i hi
  exact ⟨gt, p.other held (Nat.ne_of_gt (h.before i hi))⟩

private theorem replaceLast (prior : ∀ b, b ∈ ls → b.allocId < a.allocId) :
    replaceAllocation (retired a) (ls ++ [a]) = ls ++ [retired a] := by
  induction ls with
  | nil =>
    rw [List.nil_append, List.nil_append, replaceAllocation,
      show Nat.beq a.allocId (retired a).allocId = true from Nat.beq_refl _]
    rfl
  | cons b rest ih =>
    have ne := Nat.ne_of_lt (prior b (.head _))
    have no : Nat.beq b.allocId (retired a).allocId = false := by
      cases same : Nat.beq b.allocId (retired a).allocId with
      | true => exact False.elim (ne (Nat.eq_of_beq_eq_true same))
      | false => rfl
    rw [List.cons_append, replaceAllocation, no, List.cons_append]
    exact congrArg (List.cons b) (ih (fun c h => prior c (.tail _ h)))

theorem Kept.recycle (h : Kept k ls s x)
    (newer : ∀ b, b ∈ ls → b.allocId < a.allocId)
    (id : a.allocId < s.mem.nextAllocId) (held : Held x s a t)
    (preserves : Preserves (x.trim a.allocId t) y) :
    Kept k (replaceAllocation (retired a) (ls ++ [a])) (dispose s a) y := by
  rw [replaceLast newer]
  let ⟨dead, gone, eq⟩ := h.shape
  refine ⟨⟨dead ++ [retired a], ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro b hb
    cases List.mem_append.mp hb with
    | inl p => exact gone b p
    | inr p => rw [List.mem_singleton.mp p]; rfl
  · rw [eq, List.append_assoc]
  · intro i hi
    have mem : i.slot ∈ ls := by rw [eq, hi]; exact .head _
    let ⟨gt, kept⟩ := h.active i hi
    exact ⟨gt, kept.keepOther held (Nat.ne_of_gt (newer i.slot mem)) preserves⟩
  · intro b hb
    cases List.mem_append.mp hb with
    | inl p => exact h.prior b p
    | inr p => rw [List.mem_singleton.mp p]; exact id
  · intro i hi
    have mem : i.slot ∈ ls := by rw [eq, hi]; exact .head _
    refine preserves.keep ?_
    rw [trim_away _ (Nat.ne_of_gt (show i.id < a.allocId from newer i.slot mem))]
    exact h.readable i hi

end RawFlow

namespace RawPlace
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open RawContext RawState RawFlow
open WriterEntry (byte slice)
open BranchBuild (checksumAt pointerAt endAt)

-- The three writers use the same checked slice copy for checksums
-- and child addresses. The key-end copy also narrows the offset.
inductive Site where
  | firstSum | firstPage | nthSum | nthPage | replaceSum | replacePage | offset

structure Args where
  width : Option Nat
  n : Nat
  row : Index
  p : Page
  sum : BitVec 128
  key : Bytes
  start : Nat

abbrev Args.i (a : Args) := a.row.row
abbrev Args.stop (a : Args) := a.start + a.key.length

abbrev fn : Site → Nat
  | .firstSum | .firstPage => 1
  | .replaceSum | .replacePage => 4
  | _ => 2

abbrev kind (c : Site) (a : Args) : Kind :=
  match c with
  | .firstSum | .firstPage => .branch a.width a.n 0
  | .replaceSum | .replacePage => .mutator
  | _ => .branch a.width a.n (a.i + 1)

abbrev input (c : Site) (a : Args) : Option Bytes :=
  match c with
  | .nthSum | .nthPage | .offset => some a.key
  | _ => none

abbrev index (c : Site) (a : Args) : Option Index :=
  match c with
  | .nthSum | .nthPage | .offset => some a.row
  | _ => none

abbrev off (c : Site) (a : Args) : Nat :=
  match c with
  | .firstSum => 8
  | .firstPage => checksumAt (a.n + 1)
  | .nthSum => checksumAt (a.i + 1)
  | .nthPage => pointerAt a.n (a.i + 1)
  | .replaceSum => checksumAt a.i
  | .replacePage => pointerAt a.n a.i
  | .offset => endAt a.n a.i

abbrev bytes (c : Site) (a : Args) :=
  match c with
  | .firstSum | .nthSum | .replaceSum => little 16 a.sum.toNat
  | .offset => little 4 a.stop
  | _ => a.p.encode

abbrev len : Site → Nat
  | .firstSum | .nthSum | .replaceSum => 16
  | .offset => 4
  | _ => 8

abbrev copied (c : Site) (a : Args) (page : Bytes) :=
  BranchBuild.write page (off c a) (bytes c a)

abbrev pc : Site → Nat
  | .firstSum => 0
  | .firstPage | .nthSum | .replaceSum => 9
  | .offset => 44
  | _ => 22

abbrev stmt : Site → Nat
  | .nthPage | .replacePage | .offset => 3
  | _ => 2

abbrev tailBlock : Site → Nat
  | .firstSum => 5
  | .firstPage | .nthSum | .replaceSum => 14
  | .offset => 53
  | _ => 27

abbrev dst : Site → Nat
  | .firstSum => 5
  | .firstPage => 28
  | .nthSum => 38
  | .nthPage => 69
  | .replaceSum => 19
  | .replacePage => 49
  | .offset => 112

abbrev dead (n : Nat) := List.replicate n LocalSlot.dead
abbrev blank := LocalSlot.immediate none
abbrev plain (n : Nat) := List.replicate n TbTagVal.none
abbrev pageTag := TbTagVal.seq [.none, .none, .none]
abbrev pointer (d : Data) := slot (view d.page)
abbrev wordAt (n : Nat) := slot (word n)

abbrev field := dead 9 ++ (blank :: dead 5)
abbrev table := dead 9 ++ (blank :: (dead 10 ++ [blank]))
abbrev temp : Site → Slots
  | .offset => table
  | _ => field

abbrev firstHead (a : Args) :=
  [slot .unit, slot (.ptr builder), slot (pageVal a.p), slot (check a.sum)]

abbrev replaceHead (a : Args) :=
  [slot .unit, slot (.ptr builder), wordAt a.i, slot (pageVal a.p),
    slot (check a.sum)]

abbrev nthHead (a : Args) (row : LocalSlot) :=
  [slot .unit, slot (.ptr builder), slot (arg 3 a.key), slot (pageVal a.p),
    slot (check a.sum), row]

abbrev checkSlots :=
  dead 14 ++ ([blank, slot .unit, blank] ++ List.replicate 6 (slot .unit))
abbrev countSlots := dead 4 ++ [blank, blank, blank]
abbrev nthPrefix (a : Args) (ls : Slots) :=
  nthHead a (.indirect ⟨a.row.id, 0⟩) ++ (checkSlots ++ (blank :: ls))
abbrev nthPtr := dead 5 ++ ([blank, blank, blank] ++
  (dead 4 ++ [blank, blank, blank]))
abbrev replacePtr := dead 6 ++ ([blank, blank, blank] ++
  (dead 3 ++ [blank, blank]))
abbrev keyPos := dead 5 ++ [blank, .dead]
abbrev endPos := dead 5 ++ (blank :: (dead 2 ++
  ([blank, blank, blank] ++ (dead 3 ++ [blank, blank]))))
abbrev payload := dead 10 ++ [blank, .dead]
abbrev throughSum (a : Args) (ls : Slots) :=
  nthPrefix a (wordAt (checksumAt (a.i + 1)) :: (countSlots ++ (field ++ ls)))
abbrev throughPage (a : Args) (ls : Slots) :=
  throughSum a (wordAt (pointerAt a.n (a.i + 1)) :: (nthPtr ++ (field ++ ls)))
abbrev fromStart (a : Args) (ls : Slots) :=
  throughPage a (wordAt a.start :: (keyPos ++ ls))

abbrev front (c : Site) (a : Args) (ls : Slots) :=
  match c with
  | .firstSum => firstHead a ++ (wordAt 8 :: ls)
  | .firstPage => firstHead a ++ (wordAt 8 :: (field ++
      (wordAt (off c a) :: (countSlots ++ ls))))
  | .nthSum => nthPrefix a (wordAt (off c a) :: (countSlots ++ ls))
  | .nthPage => throughSum a (wordAt (off c a) :: (nthPtr ++ ls))
  | .replaceSum => replaceHead a ++ (dead 8 ++
      (wordAt (off c a) :: (dead 3 ++ ([blank, blank] ++ ls))))
  | .replacePage => replaceHead a ++ (dead 8 ++
      (wordAt (checksumAt a.i) :: (dead 3 ++ ([blank, blank] ++
      (field ++ (wordAt (off c a) :: (replacePtr ++ ls)))))))
  | .offset => fromStart a ([slot .unit, blank, .dead, wordAt (off c a)] ++
      (endPos ++ ls))

abbrev keysTail (ls : Slots) :=
  dead 3 ++ (dead 1 ++ (endPos ++ (table ++ (dead 7 ++ (payload ++ ls)))))
abbrev nthTail (ls : Slots) := dead 1 ++ (keyPos ++ keysTail ls)

-- The page pointers at the end of the frame survive StorageDead on the
-- short-lived source arrays and their slice reborrows.
abbrev rest (c : Site) (d : Data) (ptr : LocalSlot) :=
  match c with
  | .firstSum => dead 1 ++ (countSlots ++ (field ++ [ptr, blank]))
  | .firstPage | .replacePage => [pointer d, ptr]
  | .nthSum => dead 1 ++ (nthPtr ++
      (field ++ nthTail [ptr, blank, blank, blank, blank, blank]))
  | .nthPage => nthTail [pointer d, ptr, blank, blank, blank, blank]
  | .replaceSum => dead 1 ++ (replacePtr ++ (field ++ [ptr, blank]))
  | .offset => dead 7 ++
      (payload ++ [pointer d, pointer d, ptr, blank, blank, blank])

abbrev slots (c : Site) (a : Args) (d : Data) (ls : Slots) (ptr : LocalSlot) :=
  front c a (ls ++ rest c d ptr)
abbrev init (c : Site) (a : Args) (d : Data) := slots c a d (temp c) blank
abbrev done (c : Site) (a : Args) (d : Data) :=
  slots c a d (temp c) (pointer d)

abbrev firstTags := [.none, tag 3, pageTag, .none] ++ plain 39
abbrev nthTags := [.none, tag 4, tag 5, pageTag, .none, .none] ++ plain 146
abbrev replaceTags := [.none, tag 3, .none, pageTag, .none] ++ plain 59

abbrev tags (c : Site) (tv : TbTagVal) :=
  match c with
  | .firstSum => firstTags ++ [tv, .none]
  | .firstPage => firstTags ++ [tag 2, tv]
  | .nthSum => nthTags ++ [tv, .none, .none, .none, .none, .none]
  | .nthPage => nthTags ++ [tag 2, tv, .none, .none, .none, .none]
  | .replaceSum => replaceTags ++ [tv, .none]
  | .replacePage => replaceTags ++ [tag 2, tv]
  | .offset => nthTags ++ [tag 2, tag 2, tv, .none, .none, .none]

abbrev run (c : Site) (post : TerminalOut → Prop) (s : StateTb) (x : Heap)
    (block step : Nat) (ls : Slots) (ts : TbTrace.Tags) :=
  Runs (api (fn c)) tbProgramMeta post
    (atFrame s {id := 1} x (fn c) block step ls ts)

abbrev before (c : Site) (a : Args) (d : Data) (post : TerminalOut → Prop)
    (s : StateTb) (x : Heap) :=
  run c post s x (pc c) (stmt c) (init c a d) (tags c .none)

abbrev after (c : Site) (a : Args) (d : Data) (post : TerminalOut → Prop)
    (s : StateTb) (x : Heap) :=
  run c post s x (tailBlock c) 6 (done c a d) (tags c (tag 2))

end RawPlace

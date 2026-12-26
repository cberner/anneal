-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditCell

namespace EditFlow
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open EditContext EditState
open WriterEntry (byte slice)

-- An accessor can outlive the byte array used to update a single end.
structure Spill where
  id : Nat
  root : Nat
  bytes : List AllocByte

abbrev Spill.slot (i : Spill) :=
  WriterSpill.allocation i.id ⟨56, 3⟩ i.bytes

noncomputable def pending : Option Spill → List Allocation
  | none => []
  | some i => [i.slot]

structure Kept (k : Option Spill) (ls : List Allocation) (s : StateTb)
    (x : Heap) : Prop where
  shape : ∃ dead, (∀ a, a ∈ dead → a.live = false) ∧ ls = pending k ++ dead
  active : ∀ i, k = some i → 2 < i.id ∧ Held x s i.slot i.root
  prior : ∀ a, a ∈ ls → a.allocId < s.mem.nextAllocId
  readable : ∀ i, k = some i → (x.path i.id).active i.root

variable {k : Option Spill} {ls : List Allocation} {s : StateTb} {x y : Heap}
  {t : Nat} {a : Allocation} {d : Data} {e : Sources} {page : Bytes}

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
    (g : ∀ j, 1 ≠ j → y.path j = x.path j) (i : Spill) (hi : k = some i) :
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
    (g : Preserves (x.trim 1 t) (y.trim 1 t)) (i : Spill) (hi : k = some i) :
    (y.path i.id).active i.root := by
  have ne := Nat.ne_of_lt (Nat.lt_trans (show 1 < 2 by decide) (h.active i hi).1)
  have carry := g.keep (id := i.id) (t := i.root)
  rw [trim_away _ ne, trim_away _ ne] at carry
  exact carry (h.readable i hi)

theorem Kept.keep (h : Kept k ls s x)
    (g : Preserves (x.trim 1 t) (y.trim 1 t)) : Kept k ls s y := by
  refine ⟨h.shape, ?_, h.prior, keptActive h g⟩
  intro i hi
  let ⟨gt, held⟩ := h.active i hi
  have ne := Nat.ne_of_lt (Nat.lt_trans (show 1 < 2 by decide) gt)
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

theorem Kept.before (h : Kept k ls s x) (i : Spill) (hi : k = some i) :
    i.id < s.mem.nextAllocId := by
  let ⟨_, _, eq⟩ := h.shape
  exact h.prior i.slot (by rw [eq, hi]; exact .head _)

theorem Kept.hold {lay : LayoutData} {bytes : List AllocByte}
    (h : Kept k ls s x) (p : Promoted d e page s x ls lay bytes y) :
    Kept k ls (WriterSpill.state s x.next lay bytes) y := by
  have read (i : Spill) (hi : k = some i) : (y.path i.id).active i.root := by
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

end EditFlow

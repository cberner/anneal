-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.InitLemmas
public import Trusted.MirSemantics.State

@[expose] public section

/-!
Root trees for caller allocations under Tree Borrows. The first occurrence
of an allocation determines its root and extent. Registering the remaining
allocations preserves both, including for non-consecutive allocation IDs.
-/

namespace Anneal.MirWp.SharedBorrow

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

def initialTree (aid tag size : Nat) : MiriAllocTree :=
  { allocId := aid, tree := [⟨tag, none, []⟩],
    segments := if Nat.beq size 0 then []
      else [⟨0, size, [⟨tag, miriNewAccessed .unique .none⟩]⟩] }

theorem allocation {aid : AllocId} {a : Allocation} {as : List Allocation}
    (h : findAllocation aid as = some a) :
    miriFindAllocation aid as = some a := by
  induction as with
  | nil => cases h
  | cons hd tl ih =>
    rw [findAllocation] at h
    rw [miriFindAllocation]
    cases eq : Nat.beq hd.allocId aid with
    | true => rw [eq] at h; exact h
    | false => rw [eq] at h; exact ih h

private theorem find_append (aid : AllocId) (t : MiriAllocTree) (trees : List MiriAllocTree) :
    miriFindAllocTree? aid (trees ++ [t]) =
      if Nat.beq t.allocId aid then some t else miriFindAllocTree? aid trees := by
  let f := fun (a : Option MiriAllocTree) (x : MiriAllocTree) =>
    if Nat.beq x.allocId aid then some x else a
  have shift : ∀ xs : List MiriAllocTree, ∀ o,
      (xs ++ [t]).foldl f o = f (xs.foldl f o) t := by
    intro xs
    induction xs with
    | nil => intro o; rfl
    | cons hd tl ih => intro o; exact ih (f o hd)
  exact shift trees none

/-- A replacement of a present allocation tree is visible to the next
access, even though the implementation finds trees with a left fold. -/
theorem find_replace {aid : AllocId} {trees : List MiriAllocTree} {t : MiriAllocTree}
    (h : miriFindAllocTree? aid trees = some t) (t' : MiriAllocTree) (id : t'.allocId = aid) :
    miriFindAllocTree? aid (miriReplaceAllocTree t' trees) = some t' := by
  subst aid
  let f := fun (a : Option MiriAllocTree) (x : MiriAllocTree) =>
    if Nat.beq x.allocId t'.allocId then some x else a
  let stamp := fun o : Option MiriAllocTree => o.map (fun _ => t')
  have eq : ∀ xs : List MiriAllocTree, ∀ o,
      (miriReplaceAllocTree t' xs).foldl f (stamp o) = stamp (xs.foldl f o) := by
    intro xs
    induction xs with
    | nil => intro o; rfl
    | cons hd tl ih =>
      intro o
      change (miriReplaceAllocTree t' tl).foldl f
        (f (stamp o) (if Nat.beq hd.allocId t'.allocId then t' else hd)) =
        stamp (tl.foldl f (f o hd))
      have one : f (stamp o) (if Nat.beq hd.allocId t'.allocId then t' else hd) =
          stamp (f o hd) := by
        cases beq : Nat.beq hd.allocId t'.allocId with
        | true =>
          change (if Nat.beq t'.allocId t'.allocId then some t' else stamp o) =
            stamp (if Nat.beq hd.allocId t'.allocId then some hd else o)
          rw [nat_beq_refl, beq]
          rfl
        | false =>
          change (if Nat.beq hd.allocId t'.allocId then some hd else stamp o) =
            stamp (if Nat.beq hd.allocId t'.allocId then some hd else o)
          rw [beq]
          rfl
      rw [one]
      exact ih _
  exact (eq trees none).trans (congrArg stamp h)

private def fresh (st : StateTb) (a : Allocation) : StateTb :=
  { st with
    nextTag := st.nextTag + 1
    tbState := miriInitAllocTree st.tbState a.allocId st.nextTag a.bytes.length
    allocRootTags := (a.allocId, st.nextTag) :: st.allocRootTags }

private theorem new_trees {st : StateTb} {a : Allocation}
    (h : miriFindAllocTree? a.allocId st.tbState.allocTrees = none) :
    (fresh st a).tbState.allocTrees =
      st.tbState.allocTrees ++ [initialTree a.allocId st.nextTag a.bytes.length] := by
  change miriUpsertAllocTree (initialTree a.allocId st.nextTag a.bytes.length)
    st.tbState.allocTrees = _
  unfold miriUpsertAllocTree
  dsimp only [initialTree]
  rw [h]

structure Registered (st : StateTb) (aid tag size : Nat) : Prop where
  tagFound : tbLookupRootTag aid st.allocRootTags = some tag
  older : tag < st.nextTag
  treeFound : miriFindAllocTree? aid st.tbState.allocTrees = some (initialTree aid tag size)

private theorem keep {st : StateTb} {aid tag size : Nat}
    (h : Registered st aid tag size) (as : List Allocation) :
    Registered (tbRegisterMissingAllocs st as) aid tag size := by
  induction as generalizing st with
  | nil => exact h
  | cons a as ih =>
    rw [tbRegisterMissingAllocs]
    cases present : miriFindAllocTree? a.allocId st.tbState.allocTrees with
    | some _ => exact ih h
    | none =>
      have ne : Nat.beq a.allocId aid = false := by
        cases eq : Nat.beq a.allocId aid with
        | false => rfl
        | true =>
          rw [Nat.eq_of_beq_eq_true eq, h.treeFound] at present
          cases present
      apply ih (st := fresh st a)
      refine ⟨?_, Nat.lt_succ_of_lt h.older, ?_⟩
      · change tbLookupRootTag aid ((a.allocId, st.nextTag) :: st.allocRootTags) = _
        rw [tbLookupRootTag, ne]
        exact h.tagFound
      · rw [new_trees (st := st) (a := a) present, find_append,
          show Nat.beq (initialTree a.allocId st.nextTag a.bytes.length).allocId aid =
            false from ne]
        exact h.treeFound

theorem register {st : StateTb} {aid : AllocId} {a : Allocation} {as : List Allocation}
    (empty : miriFindAllocTree? aid st.tbState.allocTrees = none)
    (h : findAllocation aid as = some a) :
    ∃ tag, Registered (tbRegisterMissingAllocs st as) aid tag a.bytes.length := by
  induction as generalizing st with
  | nil => cases h
  | cons b as ih =>
    rw [findAllocation] at h
    rw [tbRegisterMissingAllocs]
    cases eq : Nat.beq b.allocId aid with
    | true =>
      rw [eq] at h
      change some b = some a at h
      have ba := Option.some.inj h
      subst a
      have id := Nat.eq_of_beq_eq_true eq
      subst aid
      rw [empty]
      refine ⟨st.nextTag, keep (st := fresh st b) ?_ as⟩
      refine ⟨?_, Nat.lt_succ_self _, ?_⟩
      · change tbLookupRootTag b.allocId ((b.allocId, st.nextTag) :: st.allocRootTags) = _
        rw [tbLookupRootTag, nat_beq_refl]
        rfl
      · rw [new_trees (st := st) (a := b) empty, find_append,
          show Nat.beq (initialTree b.allocId st.nextTag b.bytes.length).allocId b.allocId =
            true from nat_beq_refl _]
        rfl
    | false =>
      rw [eq] at h
      cases present : miriFindAllocTree? b.allocId st.tbState.allocTrees with
      | some _ => exact ih empty h
      | none =>
        refine ih (st := fresh st b) ?_ h
        rw [new_trees (st := st) (a := b) present, find_append,
          show Nat.beq (initialTree b.allocId st.nextTag b.bytes.length).allocId aid =
            false from eq]
        exact empty

theorem register_preserves (st : StateTb) (as : List Allocation) :
    let st' := tbRegisterMissingAllocs st as
    st'.mem = st.mem ∧ st'.callerMem = st.callerMem ∧
      st'.tbState.frames = st.tbState.frames := by
  induction as generalizing st with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a as ih =>
    rw [tbRegisterMissingAllocs]
    cases miriFindAllocTree? a.allocId st.tbState.allocTrees with
    | none => exact ih (fresh st a)
    | some _ => exact ih st

end Anneal.MirWp.SharedBorrow

/-!
A singly borrowed frozen region has two nodes, the unique allocation
root and a protected shared child. Reading a byte through either node
before or after retagging has a fixed effect on each visited segment.
-/

namespace Anneal.MirWp.SharedBorrow

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

abbrev rootTopology (r : Nat) : List MiriTopoNode := [⟨r, none, []⟩]
abbrev topology (r c : Nat) : List MiriTopoNode :=
  [⟨r, none, [c]⟩, ⟨c, some r, []⟩]

abbrev unique (r : Nat) : MiriTagEntry := ⟨r, ⟨.unique, true, .none⟩⟩
abbrev frozen (r c : Nat) (seen : Bool) (sifa : MiriSifa) : List MiriTagEntry :=
  [unique r, ⟨c, ⟨.frozen, seen, sifa⟩⟩]

structure Tags (r c : Nat) : Prop where
  rc : Nat.beq r c = false
  cr : Nat.beq c r = false

theorem tags {r c : Nat} (older : r < c) : Tags r c := by
  constructor
  · cases eq : Nat.beq r c with
    | false => rfl
    | true => exact False.elim (Nat.ne_of_lt older (Nat.eq_of_beq_eq_true eq))
  · cases eq : Nat.beq c r with
    | false => rfl
    | true => exact False.elim (Nat.ne_of_lt older (Nat.eq_of_beq_eq_true eq).symm)

theorem root_found (r : Nat) :
    miriFindTopoNode? r (rootTopology r) = some ⟨r, none, []⟩ := by
  dsimp only [miriFindTopoNode?, rootTopology, List.foldl]
  rw [nat_beq_refl]
  rfl

theorem child_found (r c : Nat) :
    miriFindTopoNode? c (topology r c) = some ⟨c, some r, []⟩ := by
  dsimp only [miriFindTopoNode?, topology, List.foldl]
  rw [nat_beq_refl]
  rfl

private theorem parent_found {r c : Nat} (h : Tags r c) :
    miriFindTopoNode? r (topology r c) = some ⟨r, none, [c]⟩ := by
  dsimp only [miriFindTopoNode?, topology, List.foldl]
  rw [nat_beq_refl, h.cr]
  rfl

theorem child_entry (r c : Nat) (seen : Bool) (sifa : MiriSifa) :
    miriFindTagEntry? c (frozen r c seen sifa) = some ⟨c, ⟨.frozen, seen, sifa⟩⟩ := by
  dsimp only [miriFindTagEntry?, frozen, List.foldl]
  rw [nat_beq_refl]
  rfl

private theorem fold_one {α : Type} (a : α) (f : Nat → α → α) :
    natFold a f 1 = f 0 a := rfl

private theorem fold_two {α : Type} (a : α) (f : Nat → α → α) :
    natFold a f 2 = f 1 (f 0 a) := rfl

theorem ifTrue {α : Type} {x : Bool} {a b : α} (h : x = true) :
    (if x then a else b) = a := by rw [h]; rfl

theorem ifFalse {α : Type} {x : Bool} {a b : α} (h : x = false) :
    (if x then a else b) = b := by rw [h]; rfl

theorem root_path (r : Nat) :
    miriAncestorPath (rootTopology r) r = [r] := by
  unfold miriAncestorPath
  rw [show (rootTopology r).length = 1 from rfl]
  rw [fold_one]
  dsimp only
  rw [root_found]
  rfl

private theorem child_path {r c : Nat} (h : Tags r c) :
    miriAncestorPath (topology r c) c = [c, r] := by
  unfold miriAncestorPath
  rw [show (topology r c).length = 2 from rfl]
  rw [fold_two]
  dsimp only
  rw [child_found]
  dsimp only
  rw [parent_found h]
  rfl

private theorem root_events (r : Nat) (seg : MiriSegment) :
    miriTraverseSegmentEvents (rootTopology r) seg r .read .visitChildrenOfAccessed =
      [⟨r, .localAccess⟩] := by
  unfold miriTraverseSegmentEvents
  rw [root_path]
  have h : miriChildrenOfTag r (rootTopology r) = [] := by
    unfold miriChildrenOfTag
    rw [root_found]
  change _ ++ (miriInitialForeignRoots (rootTopology r) [r] .visitChildrenOfAccessed).foldl _ _ = _
  have noForeign : miriInitialForeignRoots (rootTopology r) [r] .visitChildrenOfAccessed = [] := by
    dsimp only [miriInitialForeignRoots, List.foldl]
    rw [h]
    rfl
  rw [noForeign]
  rfl

private theorem child_events {r c : Nat} (h : Tags r c) (seg : MiriSegment) (mode : MiriVisitMode) :
    miriTraverseSegmentEvents (topology r c) seg c .read mode =
      [⟨c, .localAccess⟩, ⟨r, .localAccess⟩] := by
  unfold miriTraverseSegmentEvents
  rw [child_path h]
  have noChild : miriChildrenOfTag c (topology r c) = [] := by
    unfold miriChildrenOfTag
    rw [child_found]
  have onlyChild : miriChildrenOfTag r (topology r c) = [c] := by
    unfold miriChildrenOfTag
    rw [parent_found h]
  have noForeign : miriInitialForeignRoots (topology r c) [c, r] mode = [] := by
    have skip : filterOutOpt (some c) [c] = [] := by
      dsimp only [filterOutOpt, List.foldl]
      rw [nat_beq_refl]
      rfl
    dsimp only [miriInitialForeignRoots, List.foldl]
    rw [noChild, onlyChild, show [c].reverse = [c] from rfl, skip]
    cases mode <;> rfl
  dsimp only
  rw [noForeign]
  rfl

theorem root_read (r c off size : Nat) :
    miriPerformSegmentAccess (rootTopology r) [c] r .read .visitChildrenOfAccessed
      ⟨off, size, [unique r]⟩ = .ok ⟨off, size, [unique r]⟩ := by
  unfold miriPerformSegmentAccess
  rw [root_found]
  have entry : miriFindTagEntry? r [unique r] = some (unique r) := by
    dsimp only [miriFindTagEntry?, unique, List.foldl]
    rw [nat_beq_refl]
    rfl
  have update : miriUpsertTagEntry (unique r) [unique r] = [unique r] := by
    dsimp only [miriUpsertTagEntry, unique, List.foldl]
    simp only [nat_beq_refl]
    rfl
  dsimp only
  rw [entry]
  dsimp only
  rw [root_events]
  have self : miriPerformLocAccess r (unique r).loc .read .localAccess
      (miriNatListMem r [c]) = .ok (unique r).loc := by
    cases miriNatListMem r [c] <;> rfl
  rw [self]
  change MiriTbResult.ok (MiriSegment.mk off size
    (miriUpsertTagEntry (unique r) [unique r])) = _
  rw [update]

theorem child_read {r c : Nat} (h : Tags r c) (off size : Nat)
    (sifa : MiriSifa) (mode : MiriVisitMode) :
    miriPerformSegmentAccess (topology r c) [c] c .read mode
      ⟨off, size, frozen r c true sifa⟩ = .ok ⟨off, size, frozen r c true .none⟩ := by
  have update : miriUpsertTagEntry ⟨c, ⟨.frozen, true, .none⟩⟩ (frozen r c true sifa) =
      frozen r c true .none := by
    dsimp only [miriUpsertTagEntry, frozen, unique, List.foldl]
    simp only [h.rc, nat_beq_refl]
    rfl
  have parent : miriFindTagEntry? r (frozen r c true .none) = some (unique r) := by
    dsimp only [miriFindTagEntry?, frozen, unique, List.foldl]
    rw [nat_beq_refl, h.cr]
    rfl
  have stable : miriUpsertTagEntry (unique r) (frozen r c true .none) =
      frozen r c true .none := by
    dsimp only [miriUpsertTagEntry, frozen, unique, List.foldl]
    simp only [h.cr, nat_beq_refl]
    rfl
  unfold miriPerformSegmentAccess
  rw [child_found]
  dsimp only
  rw [child_entry]
  dsimp only
  rw [child_events h]
  have self : miriPerformLocAccess c ⟨.frozen, true, sifa⟩ .read .localAccess
      (miriNatListMem c [c]) = .ok ⟨.frozen, true, .none⟩ := by
    cases miriNatListMem c [c] <;> rfl
  rw [self]
  dsimp only [List.drop]
  rw [update]
  have tail : miriProcessSegmentEvents [c] .read
      ⟨off, size, frozen r c true .none⟩ [⟨r, .localAccess⟩] =
      .ok ⟨off, size, frozen r c true .none⟩ := by
    dsimp only [miriProcessSegmentEvents, List.foldl]
    rw [parent]
    have loc : miriPerformLocAccess r (unique r).loc .read .localAccess
        (miriNatListMem r [c]) = .ok (unique r).loc := by
      cases miriNatListMem r [c] <;> rfl
    dsimp only
    rw [loc]
    change MiriTbResult.ok (MiriSegment.mk off size
      (miriUpsertTagEntry (unique r) (frozen r c true .none))) = _
    rw [stable]
  rw [tail]
  rfl

end Anneal.MirWp.SharedBorrow

/-!
Split a known segment at any nonempty subrange. Surrounding segments
remain unchanged, including the degenerate cases at either boundary.
-/

namespace Anneal.MirWp.SharedBorrow

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

theorem fold_append {α β : Type} (f : β → α → β) (x : β) (ys zs : List α) :
    (ys ++ zs).foldl f x = zs.foldl f (ys.foldl f x) := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih (f x y)

theorem map_append {α β : Type} (f : α → β) (ys zs : List α) :
    (ys ++ zs).map f = ys.map f ++ zs.map f := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact congrArg (List.cons (f y)) ih

inductive Each (p : MiriSegment → Prop) : List MiriSegment → Prop where
  | nil : Each p []
  | cons {x : MiriSegment} {xs : List MiriSegment} : p x → Each p xs → Each p (x :: xs)

theorem Each.append {p : MiriSegment → Prop} {xs ys : List MiriSegment}
    (h : Each p xs) (g : Each p ys) : Each p (xs ++ ys) := by
  induction h with
  | nil => exact g
  | cons hx _ ih => exact .cons hx ih

theorem Each.imp {p q : MiriSegment → Prop} {xs : List MiriSegment}
    (h : Each p xs) (f : ∀ x, p x → q x) : Each q xs := by
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (f _ hx) ih

abbrev part (lo hi : Nat) (es : List MiriTagEntry) : List MiriSegment :=
  if Nat.blt lo hi then [⟨lo, hi - lo, es⟩] else []

theorem each_part {p : MiriSegment → Prop} {lo hi : Nat} {es : List MiriTagEntry}
    (h : lo < hi → p ⟨lo, hi - lo, es⟩) : Each p (part lo hi es) := by
  unfold part
  cases e : Nat.blt lo hi with
  | false => exact .nil
  | true => exact .cons (h ((nat_blt_iff _ _).mp e)) .nil

abbrev misses (off size : Nat) (s : MiriSegment) : Prop :=
  s.offset + s.size ≤ off ∨ off + size ≤ s.offset

theorem left_part (start off size : Nat) (es : List MiriTagEntry) :
    Each (misses off size) (part start off es) := by
  apply each_part
  intro h
  apply Or.inl
  exact Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt h))

theorem right_part (finish off size : Nat) (es : List MiriTagEntry) :
    Each (misses off size) (part (off + size) finish es) :=
  each_part (fun _ => .inr (Nat.le_refl _))

theorem disjoint {off size : Nat} {s : MiriSegment} (h : misses off size s) :
    miriSegmentOverlaps off size s = false := by
  unfold miriSegmentOverlaps
  cases h with
  | inl le => rw [nat_blt_false le]; cases Nat.blt 0 size <;> cases Nat.blt 0 s.size <;>
      cases Nat.blt s.offset (off + size) <;> rfl
  | inr le => rw [nat_blt_false le]; cases Nat.blt 0 size <;> cases Nat.blt 0 s.size <;> rfl

theorem overlaps {size : Nat} (pos : 0 < size) (off : Nat) (es : List MiriTagEntry) :
    miriSegmentOverlaps off size ⟨off, size, es⟩ = true := by
  dsimp only [miriSegmentOverlaps]
  rw [nat_blt_true pos, nat_blt_true (Nat.lt_add_of_pos_right pos)]
  rfl

private theorem split_disjoint {off size : Nat} {s : MiriSegment}
    (h : misses off size s) : miriSplitOneSegment off (off + size) s = [s] := by
  unfold miriSplitOneSegment
  have skip : (Nat.ble (off + size) off || Nat.ble (s.offset + s.size) off ||
      Nat.ble (off + size) s.offset) = true := by
    cases h with
    | inl le => rw [nat_ble_true le]; cases Nat.ble (off + size) off <;> rfl
    | inr le =>
      rw [nat_ble_true le]
      cases Nat.ble (off + size) off <;> cases Nat.ble (s.offset + s.size) off <;> rfl
  exact ifTrue skip

private theorem split_inside {lo extent off size : Nat} (left : lo ≤ off)
    (pos : 0 < size) (right : off + size ≤ lo + extent) (es : List MiriTagEntry) :
    miriSplitOneSegment off (off + size) ⟨lo, extent, es⟩ =
      part lo off es ++ [⟨off, size, es⟩] ++ part (off + size) (lo + extent) es := by
  have lt : off < off + size := Nat.lt_add_of_pos_right pos
  have noSkip : (Nat.ble (off + size) off || Nat.ble (lo + extent) off ||
      Nat.ble (off + size) lo) = false := by
    rw [nat_ble_false lt, nat_ble_false (Nat.lt_of_lt_of_le lt right),
      nat_ble_false (Nat.lt_of_le_of_lt left lt)]
    rfl
  unfold miriSplitOneSegment
  dsimp only
  rw [ifFalse noSkip, ifTrue (nat_ble_true left), ifTrue (nat_ble_true right),
    ifTrue (nat_blt_true lt), Nat.add_sub_cancel_left]

private abbrev splitStep (off size : Nat) (acc : List MiriSegment) (s : MiriSegment) :=
  acc ++ miriSplitOneSegment off (off + size) s

private theorem split_skip {off size : Nat} {xs : List MiriSegment}
    (h : Each (misses off size) xs) (acc : List MiriSegment) :
    xs.foldl (splitStep off size) acc = acc ++ xs := by
  induction h generalizing acc with
  | nil => exact (List.append_nil _).symm
  | cons hx _ ih =>
    rw [List.foldl, ih]
    unfold splitStep
    rw [split_disjoint hx, List.append_assoc]
    rfl

theorem split_window {off size lo extent : Nat} {xs ys : List MiriSegment}
    (pre : Each (misses off size) xs) (post : Each (misses off size) ys)
    (left : lo ≤ off) (pos : 0 < size) (right : off + size ≤ lo + extent)
    (es : List MiriTagEntry) :
    miriSplitSegmentsAt off size (xs ++ ⟨lo, extent, es⟩ :: ys) =
      (xs ++ part lo off es) ++ ⟨off, size, es⟩ :: (part (off + size) (lo + extent) es ++ ys) := by
  change List.foldl (splitStep off size) [] (xs ++ ⟨lo, extent, es⟩ :: ys) = _
  rw [fold_append, split_skip pre, List.foldl, split_skip post]
  unfold splitStep
  rw [split_inside left pos right]
  rw [List.nil_append, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
  rfl

theorem split_same {off size : Nat} {xs ys : List MiriSegment}
    (pre : Each (misses off size) xs) (post : Each (misses off size) ys)
    (pos : 0 < size) (es : List MiriTagEntry) :
    miriSplitSegmentsAt off size (xs ++ ⟨off, size, es⟩ :: ys) =
      xs ++ ⟨off, size, es⟩ :: ys := by
  have none (x : Nat) : part x x es = [] := by
    unfold part
    exact ifFalse (nat_blt_false (Nat.le_refl _))
  rw [split_window pre post (Nat.le_refl _) pos (Nat.le_refl _) es, none, none,
    List.append_nil]
  rfl

end Anneal.MirWp.SharedBorrow

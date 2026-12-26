-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedTree
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas
import Anneal.InitLemmas
import Anneal.MirWp.TbFraming

namespace SharedRange
open SharedTree Trusted.MirSemantics
open Anneal.InitLemmas

-- Carry the invariant on each segment along with the tiling of [a, b).
private def Tiling (P : MiriSegment → Prop) (a b : Nat)
    (segs : List MiriSegment) : Prop :=
  Tiled b a segs ∧ ∀ s, s ∈ segs → P s

private theorem Tiling.single {P : MiriSegment → Prop} (s : MiriSegment)
    (pos : 0 < s.size) (h : P s) :
    Tiling P s.offset (s.offset + s.size) [s] := by
  refine ⟨⟨rfl, pos, rfl⟩, ?_⟩
  intro t ht
  rw [List.mem_singleton.mp ht]
  exact h

private theorem Tiling.append {P : MiriSegment → Prop} {a b c : Nat}
    {xs ys : List MiriSegment} (l : Tiling P a b xs) (r : Tiling P b c ys) :
    Tiling P a c (xs ++ ys) := by
  induction xs generalizing a with
  | nil =>
    have eq : a = b := l.1
    rw [eq]
    exact r
  | cons s xs ih =>
    have h := l.1
    rw [Tiled] at h
    let ⟨start, width, rest⟩ := h
    have tail := ih (a := a + s.size) ⟨rest, fun t ht => l.2 t (.tail s ht)⟩
    refine ⟨⟨start, width, tail.1⟩, ?_⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (l.2 t) (r.2 t)

-- A nonempty piece either misses the read or lies wholly inside it.
private def Aligned (lo hi a b : Nat) : Prop :=
  ((hi ≤ lo ∨ b ≤ lo) ∨ hi ≤ a) ∨ (lo ≤ a ∧ b ≤ hi)

private def Piece (P : List MiriTagEntry → Prop) (lo hi : Nat)
    (s : MiriSegment) : Prop :=
  P s.entries ∧ Aligned lo hi s.offset (s.offset + s.size)

private theorem makePiece {P : List MiriTagEntry → Prop}
    {xs : List MiriTagEntry} {lo hi a b : Nat} (h : P xs) (ab : a ≤ b)
    (aligned : a < b → Aligned lo hi a b) :
    Tiling (Piece P lo hi) a b (if a < b then [⟨a, b - a, xs⟩] else []) := by
  cases Nat.lt_or_ge a b with
  | inl lt =>
    rw [ite_eq_left lt]
    have endEq := Nat.add_sub_of_le ab
    refine ⟨⟨rfl, Nat.sub_pos_of_lt lt, endEq⟩, ?_⟩
    intro s hs
    rw [List.mem_singleton.mp hs]
    exact ⟨h, endEq.symm ▸ aligned lt⟩
  | inr ge =>
    rw [ite_eq_right (Nat.not_lt_of_ge ge)]
    exact ⟨Nat.le_antisymm ab ge, fun _ hmem => nomatch hmem⟩

private theorem splitOne {P : List MiriTagEntry → Prop} (lo hi : Nat)
    (s : MiriSegment) (pos : 0 < s.size) (h : P s.entries) :
    Tiling (Piece P lo hi) s.offset (s.offset + s.size)
      (miriSplitOneSegment lo hi s) := by
  let a := s.offset
  let b := s.offset + s.size
  simp only [miriSplitOneSegment, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
    ← Nat.max_def, ← Nat.min_def]
  cases Decidable.em ((hi ≤ lo ∨ b ≤ lo) ∨ hi ≤ a) with
  | inl miss =>
    rw [ite_eq_left miss]
    exact Tiling.single s pos ⟨h, .inl miss⟩
  | inr hit =>
    rw [ite_eq_right hit]
    simp only [not_or, Nat.not_le] at hit
    let ⟨⟨rangePos, pastStart⟩, beforeEnd⟩ := hit
    have mid : max a lo ≤ min hi b := Nat.le_of_lt (Nat.max_lt.mpr
      ⟨Nat.lt_min.mpr ⟨beforeEnd, Nat.lt_add_of_pos_right pos⟩,
       Nat.lt_min.mpr ⟨rangePos, pastStart⟩⟩)
    have inside := makePiece (P := P) (lo := lo) (hi := hi) h mid
      (fun _ => .inr ⟨Nat.le_max_right .., Nat.min_le_left ..⟩)
    refine ((makePiece h (Nat.le_max_left a lo) ?_).append inside).append
      (makePiece h (Nat.min_le_right hi b) ?_)
    · intro lt
      cases Nat.le_total a lo with
      | inl le => exact .inl (.inl (.inr (Nat.le_of_eq (Nat.max_eq_right le))))
      | inr le =>
        rw [Nat.max_eq_left le] at lt
        exact False.elim (Nat.lt_irrefl _ lt)
    · intro lt
      cases Nat.le_total hi b with
      | inl le => exact .inl (.inr (Nat.le_of_eq (Nat.min_eq_left le).symm))
      | inr le =>
        rw [Nat.min_eq_right le] at lt
        exact False.elim (Nat.lt_irrefl _ lt)

private theorem splitTiling (P : List MiriTagEntry → Prop) (off len : Nat)
    {stop pos : Nat} {segs : List MiriSegment} (ht : Tiled stop pos segs)
    (hp : ∀ s, s ∈ segs → P s.entries) :
    Tiling (Piece P off (off + len)) pos stop
      (miriSplitSegmentsAt off len segs) := by
  rw [miriSplitSegmentsAt, List.foldl_append_eq_append, List.nil_append]
  induction segs generalizing pos with
  | nil => exact ⟨ht, fun _ h => nomatch h⟩
  | cons s rest ih =>
    rw [Tiled] at ht
    let ⟨start, width, tail⟩ := ht
    have head := splitOne (P := P) off (off + len) s width (hp s (.head _))
    rw [start] at head
    exact head.append (ih tail (fun t h => hp t (.tail s h)))

theorem split : SplitLaw := by
  intro P stop pos segs ht hp off len
  have h := splitTiling P off len ht hp
  exact ⟨h.1, fun s hs => (h.2 s hs).1⟩

-- At each boundary the fold has read exactly the bytes below that boundary
-- in the requested range. Saturation also covers empty reads.
private def covered (off len pos : Nat) := min (pos - off) len

private theorem advance {off len : Nat} {s : MiriSegment} (pos : 0 < s.size)
    (h : Aligned off (off + len) s.offset (s.offset + s.size)) :
    let before := covered off len s.offset
    let after := covered off len (s.offset + s.size)
    (miriSegmentOverlaps off len s = false ∧ after = before) ∨
    (miriSegmentOverlaps off len s = true ∧ s.offset = off + before ∧
      after = before + s.size) := by
  have grows : s.offset < s.offset + s.size := Nat.lt_add_of_pos_right pos
  cases h with
  | inl miss =>
    left
    cases miss with
    | inl leftOf =>
      cases leftOf with
      | inl empty =>
        have zero : len = 0 := Nat.eq_zero_of_le_zero
          (Nat.le_of_add_le_add_left empty)
        rw [zero]
        exact ⟨rfl, by simp only [covered, Nat.min_zero]⟩
      | inr earlier =>
        have start := Nat.le_trans (Nat.le_of_lt grows) earlier
        unfold miriSegmentOverlaps covered
        rw [nat_blt_false earlier, Bool.and_false,
          Nat.sub_eq_zero_of_le earlier, Nat.sub_eq_zero_of_le start]
        exact ⟨rfl, rfl⟩
    | inr later =>
      have finish := Nat.le_trans later (Nat.le_of_lt grows)
      unfold miriSegmentOverlaps covered
      rw [nat_blt_false later, Bool.and_false, Bool.false_and,
        Nat.min_eq_right (Nat.le_sub_of_add_le' finish),
        Nat.min_eq_right (Nat.le_sub_of_add_le' later)]
      exact ⟨rfl, rfl⟩
  | inr inside =>
    right
    have lo := Nat.lt_of_le_of_lt inside.1 grows
    have hi := Nat.lt_of_lt_of_le grows inside.2
    have nonempty : 0 < len :=
      Nat.lt_of_add_lt_add_left (Nat.lt_of_le_of_lt inside.1 hi)
    refine ⟨?_, ?_⟩
    · unfold miriSegmentOverlaps
      rw [nat_blt_true nonempty, nat_blt_true pos, nat_blt_true hi,
        nat_blt_true lo]
      rfl
    · unfold covered
      rw [Nat.min_eq_left (Nat.sub_le_iff_le_add'.mpr (Nat.le_of_lt hi)),
        Nat.min_eq_left (Nat.sub_le_iff_le_add'.mpr inside.2),
        Nat.sub_add_comm inside.1, Nat.add_sub_of_le inside.1]
      exact ⟨rfl, rfl⟩

private abbrev Acc := List MiriSegment × Nat × Option MiriTbError

-- The output prefix and the unprocessed suffix meet at the same position.
-- The fold's count follows that position even for pieces outside the read.
private theorem readFold {P : List MiriTagEntry → Prop} {off len size : Nat}
    {segs : List MiriSegment}
    (tiles : Tiling (Piece P off (off + len)) 0 size segs)
    (bound : off + len ≤ size) {op : Acc → MiriSegment → Acc}
    (one : ∀ done s, 0 < s.size → Piece P off (off + len) s →
      ∃ next, op (done, covered off len s.offset, none) s =
          (done ++ [next], covered off len (s.offset + s.size), none) ∧
        Tiling (fun x => P x.entries) s.offset (s.offset + s.size) [next]) :
    ∃ out, segs.foldl op ([], 0, none) = (out, len, none) ∧
      Tiling (fun x => P x.entries) 0 size out := by
  have go (xs : List MiriSegment) (pos : Nat) (done : List MiriSegment)
      (rest : Tiling (Piece P off (off + len)) pos size xs)
      (acc : Tiling (fun x => P x.entries) 0 pos done) :
      ∃ out, xs.foldl op (done, covered off len pos, none) = (out, len, none) ∧
        Tiling (fun x => P x.entries) 0 size out := by
    induction xs generalizing pos done with
    | nil =>
      have eq : pos = size := rest.1
      subst pos
      exact ⟨done, by rw [List.foldl_nil, covered,
        Nat.min_eq_right (Nat.le_sub_of_add_le' bound)], acc⟩
    | cons s xs ih =>
      have t := rest.1
      rw [Tiled] at t
      let ⟨atPos, width, tail⟩ := t
      let ⟨next, run, tile⟩ := one done s width (rest.2 s (.head _))
      rw [atPos] at run tile
      rw [List.foldl_cons, run]
      exact ih (pos + s.size) (done ++ [next])
        ⟨tail, fun x hx => rest.2 x (.tail s hx)⟩ (acc.append tile)
  have h := go segs 0 [] tiles ⟨rfl, fun _ hs => nomatch hs⟩
  rw [covered, Nat.zero_sub, Nat.zero_min] at h
  exact h

private theorem findReplace (a : MiriAllocTree) (trees : List MiriAllocTree) :
    miriFindAllocTree? a.allocId (miriReplaceAllocTree a trees) =
      (miriFindAllocTree? a.allocId trees).map (fun _ => a) := by
  unfold miriFindAllocTree? miriReplaceAllocTree
  rw [List.foldl_map]
  refine List.foldl_hom (Option.map (fun _ : MiriAllocTree => a))
    (init := none) ?_
  intro acc t
  cases h : Nat.beq t.allocId a.allocId <;>
    simp only [h, Bool.false_eq_true, ite_false, ite_true, Nat.beq_refl] <;> rfl

-- Isolate the final error and length checks so the induction can use the
-- actual fold operation from miriPerformRangedAccess.
private theorem finish {id size st a}
    {P : List MiriTagEntry → Prop}
    (found : miriFindAllocTree? id st.allocTrees = some a)
    (len : Nat) {res : Acc}
    (h : ∃ out, res = (out, len, none) ∧
      Tiling (fun s => P s.entries) 0 size out) :
    let a' : MiriAllocTree := ⟨id, a.tree, res.1⟩
    let st' : MiriTbState := ⟨st.frames, miriReplaceAllocTree a' st.allocTrees⟩
    ∃ next, (match res.2.2 with
      | some err => MiriTbResult.err st' err
      | none => if Nat.beq res.2.1 len then .ok st'
        else .err st' (.uncoveredRange id)) = .ok next ∧
      (∃ out, miriFindAllocTree? id next.allocTrees = some ⟨id, a.tree, out⟩ ∧
        Tiling (fun s => P s.entries) 0 size out) ∧ next.frames = st.frames ∧
      Same id st next := by
  let ⟨out, run, tiles, entries⟩ := h
  rw [run]
  dsimp only
  rw [Nat.beq_refl]
  let updated : MiriAllocTree := ⟨id, a.tree, out⟩
  refine ⟨⟨st.frames, miriReplaceAllocTree updated st.allocTrees⟩, rfl,
    ⟨out, ?_, tiles, entries⟩, rfl, ?_⟩
  · have lookup := findReplace updated st.allocTrees
    dsimp only [updated] at lookup
    rw [found] at lookup
    exact lookup
  · intro j ne
    exact Anneal.MirWp.miriFindAllocTree?_miriReplaceAllocTree_ne j updated
      st.allocTrees (Bool.eq_false_iff.mpr
        (fun eq => ne (Nat.eq_of_beq_eq_true eq).symm))

-- Reading and writing differ in the permission change on each
-- segment. The coverage and allocation lookup checks are identical.
theorem access {id size t off len : Nat} {st : MiriTbState} {a : MiriAllocTree}
    {P : List MiriTagEntry → Prop} {k : MiriAccessKind} {mode : MiriVisitMode}
    (found : miriFindAllocTree? id st.allocTrees = some a)
    (node : ∃ n, miriFindTopoNode? t a.tree = some n)
    (tiles : Tiled size 0 a.segments)
    (entries : ∀ s, s ∈ a.segments → P s.entries)
    (bound : off + len ≤ size)
    (step : ∀ seg, P seg.entries → ∃ next,
      miriPerformSegmentAccess a.tree (miriProtectedTagsOnAlloc id st.frames)
        t k mode seg = .ok next ∧ next.offset = seg.offset ∧
        next.size = seg.size ∧ P next.entries) :
    ∃ next, miriPerformRangedAccess st id t off len k mode = .ok next ∧
      (∃ out, miriFindAllocTree? id next.allocTrees = some ⟨id, a.tree, out⟩ ∧
        Tiled size 0 out ∧ ∀ s, s ∈ out → P s.entries) ∧
      next.frames = st.frames ∧ Same id st next := by
  let ⟨_, tag⟩ := node
  -- Rewriting the two lookups directly avoids function extensionality
  -- under the existential for the next state.
  rw [miriPerformRangedAccess, found]
  dsimp only
  rw [tag]
  dsimp only
  apply finish found len
  have tiles := splitTiling P off len tiles entries
  apply readFold tiles bound
  intro done s pos piece
  cases advance pos piece.2 with
  | inl miss =>
    refine ⟨s, ?_, Tiling.single s pos piece.1⟩
    dsimp only
    rw [miss.1, miss.2]
    rfl
  | inr hit =>
    let ⟨overlap, start, count⟩ := hit
    let ⟨next, read, offset, width, entries⟩ :=
      step s piece.1
    refine ⟨next, ?_, ?_⟩
    · dsimp only
      rw [overlap, (nat_beq_iff _ _).mpr start, read, count]
      rfl
    · rw [← offset, ← width]
      exact Tiling.single next (width.symm ▸ pos) entries

theorem ranged (step : SegmentLaw) : RangeLaw := by
  intro id root size known st tracked free t off len mode ht bound
  let ⟨a, found, _, good⟩ := tracked
  let ⟨next, read, ⟨out, same, tiles, entries⟩, frames, rest⟩ :=
    access (P := Entries root known) found (good.nodes.complete t ht)
      good.tiles good.entries bound (step root known _ good.nodes t ht _ free mode)
  exact ⟨next, read, ⟨_, same, rfl, good.origin, good.nodes, tiles, entries⟩,
    frames, rest⟩

end SharedRange

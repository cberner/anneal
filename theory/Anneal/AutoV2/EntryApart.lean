-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Apart
public import Anneal.AutoV2.Cell
public import Anneal.AutoV2.CoreVec
public import Anneal.AutoV2.Entry
public import Anneal.AutoV2.EntryArgs
public import Anneal.AutoV2.MutSpans
public import Anneal.AutoV2.NoRef
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Spans

public section

/-!
# Slices among the arguments of an entry point (`Anneal.AutoV2.EntryApart`)

A body that zips two slices may write exactly the positions that its `&mut`
slices cover. The spans of valid arguments are pairwise disjoint, so it may
write none of its shared slices.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A parameter type that a body with a zip may have. -/
@[expose] noncomputable def sliceParam (ty : MirTy) : Bool :=
  (asSliceRef ty).isSome || isNoRefTy ty

/-- The positions of `B` that the mutable spans in `L` cover. -/
@[expose] def spanWrites (B : MemoryState) (L : List Span) : WriteSet :=
  fun aid i => (∃ a, look B aid = some a) ∧
    ∃ o n, (true, aid, o, n) ∈ L ∧ o ≤ i ∧ i < o + n

theorem disjointWith_mem {a : Span} : ∀ {xs : List Span},
    spanDisjointWith a xs = true → ∀ b, b ∈ xs → spanDisjoint a b = true
  | [], _, _, h => by cases h
  | x :: xs, hd, b, h => by
    have hd' : (spanDisjoint a x && spanDisjointWith a xs) = true := hd
    cases h with
    | head => exact bool_and_left hd'
    | tail _ h => exact disjointWith_mem (bool_and_right hd') b h

/-- Two different entries of a list of disjoint spans are disjoint. -/
theorem mem_disjoint {a b : Span} (hne : a.1 ≠ b.1) : ∀ {xs : List Span},
    spansPairwiseDisjoint xs = true → a ∈ xs → b ∈ xs →
      spanDisjoint a b = true ∨ spanDisjoint b a = true
  | [], _, h, _ => by cases h
  | x :: xs, hd, ha, hb => by
    have hd' : (spanDisjointWith x xs && spansPairwiseDisjoint xs) = true := hd
    cases ha with
    | head =>
      cases hb with
      | head => exact absurd rfl hne
      | tail _ hb => exact .inl (disjointWith_mem (bool_and_left hd') b hb)
    | tail _ ha =>
      cases hb with
      | head => exact .inr (disjointWith_mem (bool_and_left hd') a ha)
      | tail _ hb => exact mem_disjoint hne (bool_and_right hd') ha hb

/-- No position of a shared span may be written. -/
theorem spanWrites_apart {B : MemoryState} {L : List Span}
    (hL : spansPairwiseDisjoint L = true) {aid : AllocId} {o n : Nat}
    (hm : (false, aid, o, n) ∈ L) {i : Nat} (hi : i < n) :
    ¬ spanWrites B L aid (o + i) := by
  intro hW
  exact match hW with
  | ⟨_, o', n', hm', h1, h2⟩ => by
    have hx : o + i < o + n := Nat.add_lt_add_left hi o
    induction mem_disjoint (fun hc => by injection hc) hL hm' hm with
    | inl hd => exact disjoint_elim rfl hd h1 h2 (Nat.le_add_right o i) hx
    | inr hd => exact disjoint_elim rfl hd (Nat.le_add_right o i) hx h1 h2

/-- The spans of a slice of integers. -/
theorem slice_spans (mu : Mutability) (w : IntWidth) (s : Bool) (aid : AllocId)
    (o : UInt64) (len : UInt64) :
    refAccessSpans (.ref mu (.slice (.int w s)))
        (.slicePtr ⟨some aid, o, .isize⟩ len) =
      [(Mutability.beq mu .mut, aid, o.toNat,
        len.toNat * (intLayout w).size)] := by
  change (match layoutOfTyV2 (.int w s), some aid with
    | some lay, some aid => [(Mutability.beq mu .mut, aid, o.toNat,
        len.toNat * lay.size)]
    | _, _ => []) = _
  rw [layout_int]

/-- Valid arguments of supported types, given that `L` holds their spans. -/
theorem sliceParams_ok {B : MemoryState} {L : List Span}
    (hL : spansPairwiseDisjoint L = true) : ∀ {tys : List MirTy}
      {vs : List Val}, tys.all sliceParam = true →
      checkArgsMatchV2 vs tys = true → refsValidInMemList B tys vs = true →
      (∀ sp, sp ∈ refAccessSpansList tys vs → sp ∈ L) →
      ValsOk B (spanWrites B L) tys vs ∧ ApartArgs (spanWrites B L) tys vs
  | [], [], _, _, _, _ => ⟨True.intro, True.intro⟩
  | [], _ :: _, _, h, _, _ => by injection h
  | _ :: _, [], _, h, _, _ => by injection h
  | ty :: tys, v :: vs, hp, hc, hr, hIn => by
    have hIn1 : ∀ sp, sp ∈ refAccessSpans ty v → sp ∈ L := fun sp h =>
      hIn sp (mem_append_left (refAccessSpansList tys vs) h)
    have ih := sliceParams_ok (B := B) hL (tys := tys) (vs := vs)
      (bool_and_right hp) (bool_and_right hc) (bool_and_right hr)
      (fun sp h => hIn sp (mem_append_right (refAccessSpans ty v) h))
    have hc1 : checkValV2 v ty = true := bool_and_left hc
    have hOne : ValOk B (spanWrites B L) ty v ∧
        ∀ w s, asSliceRef ty = some (.shared, w, s) →
          Apart (spanWrites B L) ty v := by
      cases hs : asSliceRef ty with
      | none =>
        have hN : ((asSliceRef ty).isSome || isNoRefTy ty) = true :=
          bool_and_left hp
        rw [hs] at hN
        exact ⟨valOk_of_noRef B _ hN hc1, fun _ _ h => by injection h⟩
      | some q =>
        exact match q, hs with
        | (mu, w, s), hs => by
          have hT := asSliceRef_eq hs
          subst hT
          have hV := refValid_of_refsValid (bool_and_left hr)
          exact match slice_val_inv hc1 with
          | ⟨o, a, len, hv⟩ => by
            subst hv
            have h1 : SliceTo B (fun _ _ => True) (Mutability.beq mu .mut) w
                ⟨a, o, .isize⟩ len :=
              sliceTo_of_refValid rfl hV (fun _ _ _ _ _ => True.intro)
            refine ⟨.slice ?_, fun w' s' h => ?_⟩
            · exact match h1 with
              | ⟨g1, g2, hor⟩ => by
                refine ⟨g1, g2, ?_⟩
                induction hor with
                | inl hz => exact .inl hz
                | inr hn =>
                  exact match hn with
                  | ⟨aid, al, ha, hl, h3, h4, h5, h6, h7, _⟩ => by
                    refine .inr ⟨aid, al, ha, hl, h3, h4, h5, h6, h7,
                      fun hmu i hi => ⟨⟨al, hl⟩, o.toNat, _, ?_,
                        Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩⟩
                    dsimp only at ha
                    subst ha
                    refine hIn1 _ ?_
                    rw [slice_spans, hmu]
                    exact .head _
            · injection h with h
              injection h with e1 _
              subst e1
              refine .slice (fun aid i hq hi => ?_)
              dsimp only at hq
              subst hq
              refine spanWrites_apart hL (hIn1 _ ?_) hi
              rw [slice_spans]
              exact .head _
    exact ⟨⟨hOne.1, ih.1⟩, hOne.2, ih.2⟩

theorem sliceParam_nested {ty : MirTy} (h : sliceParam ty = true) :
    tyHasNestedHeapHandleV2 ty = false := by
  induction (bool_or_eq_true_iff _ _).mp h with
  | inl h =>
    cases hs : asSliceRef ty with
    | none => rw [hs] at h; injection h
    | some q =>
      exact match q, hs with
      | (mu, w, s), hs => by rw [asSliceRef_eq hs]; rfl
  | inr h => exact (noRef_dyn h).2

theorem sliceParam_plain {ty : MirTy} (h : sliceParam ty = true) :
    isByteViewRefV2 ty = false := by
  induction (bool_or_eq_true_iff _ _).mp h with
  | inl h =>
    cases hs : asSliceRef ty with
    | none => rw [hs] at h; injection h
    | some q =>
      exact match q, hs with
      | (mu, w, s), hs => by rw [asSliceRef_eq hs]; cases mu <;> rfl
  | inr h => cases ty <;> first | rfl | injection h

/-- Arguments of supported types own no memory. -/
theorem sliceParams_spans (m : MemoryState) {tys : List MirTy}
    (vs : List Val) (h : tys.all sliceParam = true) :
    valueAccessSpansList m tys vs = refAccessSpansList tys vs := by
  have hN : ∀ {tys : List MirTy}, tys.all sliceParam = true →
      tyListHasNestedHeapHandleV2 tys = false := by
    intro tys
    induction tys with
    | nil => intro _; rfl
    | cons ty tys ih =>
      intro h
      change (tyHasNestedHeapHandleV2 ty || tyListHasNestedHeapHandleV2 tys) =
        false
      rw [sliceParam_nested (bool_and_left h), ih (bool_and_right h)]
      rfl
  have hV : ∀ {tys : List MirTy}, tys.all sliceParam = true →
      tys.any isByteViewRefV2 = false := by
    intro tys
    induction tys with
    | nil => intro _; rfl
    | cons ty tys ih =>
      intro h
      change (isByteViewRefV2 ty || tys.any isByteViewRefV2) = false
      rw [sliceParam_plain (bool_and_left h), ih (bool_and_right h)]
      rfl
  rw [valueSpans_plain (hV h)]
  unfold plainSpansList
  rw [hN h]
  rfl

end Anneal.AutoV2

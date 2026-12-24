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
public import Anneal.MirWp.TbReadSegments
public import Anneal.MiriTreeBorrows.Prune

@[expose] public section

namespace Anneal.MiriTreeBorrows

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp Anneal.MirWp.ReadTree Prune Rename

/-!
# A Leaf That Changes Nothing

At the start of a watched run, the machine gives some pointers a tag of their
own (`tbTrackTag`). It is a new leaf of the borrow tree and has the permission
`Cell` for every byte. A leaf that no frame protects changes nothing for the
other tags, whatever its permission is: an access through one of them does the
same to all of them with or without the leaf, and it fails with the leaf exactly
if it fails without it. So does the release of a protector.

The theorems are about one access to a segment, or one release of a protector,
through another tag in a tree that just got the leaf. The rest is an argument:
accesses to ranges, reborrows, steps, and whole runs consist of such accesses,
and an access through the leaf itself is foreign to the same other tags as one
through its parent. After a step the tree is another one, for which these
theorems say nothing.
-/

/-- What accesses through other tags leave of the state `loc` of the leaf. -/
private def Stays (loc loc' : MiriLocState) : Prop :=
  loc'.accessed = loc.accessed ∧ (loc.perm = .cell → loc'.perm = .cell)

/-- What an operation gives without the leaf `new` and with it. The leaf had the
state `loc` before. -/
private inductive Same (new : Nat) (loc : MiriLocState) :
    MiriTbResult MiriSegment → MiriTbResult MiriSegment → Prop where
  | ok {o n : Nat} {E : List MiriTagEntry} {loc' : MiriLocState}
      (stays : Stays loc loc') (old : ∀ e, e ∈ E → e.tag ≠ new) :
      Same new loc (.ok ⟨o, n, E⟩) (.ok ⟨o, n, E ++ [⟨new, loc'⟩]⟩)
  | err {seg seg' : MiriSegment} {err err' : MiriTbError} :
      Same new loc (.err seg err) (.err seg' err')

variable {new x : Nat} {loc loc' : MiriLocState} {P : List Nat}

/-! ## Entries -/

private theorem no_beq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  bool_eq_false_of_ne_true fun hb => h (nat_eq_of_beq hb)

private theorem ite_no {α : Type} {b : Bool} {u v : α} (h : b = false) :
    (if b then u else v) = v := by
  rw [h]
  rfl

private theorem map_same {α : Type} {f : α → α} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.map_cons, h x (.head _), map_same fun y hy => h y (.tail _ hy)]

private theorem find_leaf (E : List MiriTagEntry) :
    miriFindTagEntry? new (E ++ [⟨new, loc⟩]) = some ⟨new, loc⟩ :=
  (findEntry_snoc _ _ _).trans (ite_true_of (nat_beq_refl new))

private theorem find_other (h : x ≠ new) (E : List MiriTagEntry) :
    miriFindTagEntry? x (E ++ [⟨new, loc⟩]) = miriFindTagEntry? x E :=
  (findEntry_snoc _ _ _).trans (ite_no (no_beq h.symm))

private theorem upsert_map {e : MiriTagEntry} (loc : MiriLocState)
    {E : List MiriTagEntry} (h : miriFindTagEntry? x E = some e) :
    miriUpsertTagEntry ⟨x, loc⟩ E = E.map (ReadTree.update ⟨x, loc⟩) := by
  have hs := find_sound (key := MiriTagEntry.tag) h
  refine ReadTree.upsert ⟨x, loc⟩ ?_
  dsimp only
  rw [← hs.2]
  exact tag_member hs.1

private theorem upsert_leaf {E : List MiriTagEntry}
    (h : ∀ e, e ∈ E → e.tag ≠ new) :
    miriUpsertTagEntry ⟨new, loc⟩ (E ++ [⟨new, loc'⟩]) =
      E ++ [⟨new, loc⟩] := by
  have hE : E.map (ReadTree.update ⟨new, loc⟩) = E :=
    map_same fun e he => ite_no (no_beq (h e he))
  rw [upsert_map loc (find_leaf E), Rename.map_append, hE]
  exact congrArg (E ++ [·]) (ite_true_of (nat_beq_refl new))

/-! ## Events -/

/-- One of the other tags gets a new state. -/
private theorem Same.update (h : x ≠ new) {o n : Nat} {E : List MiriTagEntry}
    (hE : ∀ e, e ∈ E → e.tag ≠ new) {e : MiriTagEntry}
    (he : miriFindTagEntry? x E = some e) (st : MiriLocState)
    (stays : Stays loc loc') :
    Same new loc (.ok ⟨o, n, miriUpsertTagEntry ⟨x, st⟩ E⟩)
      (.ok ⟨o, n, miriUpsertTagEntry ⟨x, st⟩ (E ++ [⟨new, loc'⟩])⟩) := by
  have hl : List.map (ReadTree.update ⟨x, st⟩) (E ++ [⟨new, loc'⟩]) =
      E.map (ReadTree.update ⟨x, st⟩) ++ [⟨new, loc'⟩] :=
    (Rename.map_append _ _ _).trans
      (congrArg (E.map _ ++ [·]) (ite_no (no_beq h.symm)))
  rw [upsert_map st he, upsert_map st ((find_other h E).trans he), hl]
  refine .ok stays (Every.map (P := fun e : MiriTagEntry => e.tag ≠ new) hE
    fun y hy => ?_)
  unfold ReadTree.update
  cases Nat.beq y.tag x with
  | true => exact h
  | false => exact hy

/-- An access of another tag. -/
private theorem Same.step (P : List Nat) (kind : MiriAccessKind)
    {r r' : MiriTbResult MiriSegment} (h : Same new loc r r')
    {ev : MiriTraversalEvent} (hev : ev.tag ≠ new) :
    Same new loc (process P kind r ev) (process P kind r' ev) := by
  cases h with
  | err => exact .err
  | @ok o n E loc' stays hE =>
    unfold process
    dsimp only
    rw [find_other hev]
    cases he : miriFindTagEntry? ev.tag E with
    | none => exact .err
    | some e =>
      dsimp only
      cases miriPerformLocAccess ev.tag e.loc kind ev.rel
          (miriNatListMem ev.tag P) with
      | err _ _ => exact .err
      | ok st => exact .update hev hE he st stays

/-- A foreign access of a tag that no frame protects succeeds. -/
private theorem foreign_stays (tag : Nat) (loc : MiriLocState)
    (kind : MiriAccessKind) :
    ∃ loc', miriPerformLocAccess tag loc kind .foreignAccess false = .ok loc' ∧
      Stays loc loc' := by
  let ⟨perm, used, _⟩ := loc
  cases kind <;> cases perm <;> cases used <;>
    first
    | exact ⟨_, rfl, rfl, fun _ => rfl⟩
    | exact ⟨_, rfl, rfl, fun h => nomatch h⟩

/-- A foreign access of the leaf. -/
private theorem Same.skip (free : miriNatListMem new P = false)
    (kind : MiriAccessKind) {r r' : MiriTbResult MiriSegment}
    (h : Same new loc r r') {ev : MiriTraversalEvent} (tag : ev.tag = new)
    (rel : ev.rel = .foreignAccess) :
    Same new loc r (process P kind r' ev) := by
  cases h with
  | err => exact .err
  | @ok o n E loc' stays hE =>
    let ⟨_, hl, next⟩ := foreign_stays new loc' kind
    unfold process
    dsimp only
    rw [tag, rel, free, find_leaf]
    dsimp only
    rw [hl]
    dsimp only
    rw [upsert_leaf hE]
    exact .ok ⟨next.1.trans stays.1, fun h => next.2 (stays.2 h)⟩ hE

/-- The events with the leaf do the same as those without it. -/
private theorem Same.events (free : miriNatListMem new P = false)
    (kind : MiriAccessKind) :
    ∀ (evs : List MiriTraversalEvent) {r r' : MiriTbResult MiriSegment},
      (∀ ev, ev ∈ evs → without [new] ev.tag = false →
        ev.rel = .foreignAccess) → Same new loc r r' →
      Same new loc
        ((evs.filter (keepEvent (without [new]))).foldl (process P kind) r)
        (evs.foldl (process P kind) r')
  | [], _, _, _, h => h
  | ev :: evs, _, _, hev, h => by
    have rest := fun ev h => hev ev (.tail _ h)
    cases hk : without [new] ev.tag with
    | false =>
      rw [filter_false (p := keepEvent (without [new])) hk]
      exact Same.events free kind evs rest (h.skip free kind
        (nat_eq_of_beq (bool_not_false_eq_true hk)) (hev ev (.head _) hk))
    | true =>
      rw [filter_true (p := keepEvent (without [new])) hk]
      refine Same.events free kind evs rest (h.step P kind fun he => ?_)
      rw [he] at hk
      cases (congrArg Bool.not (nat_beq_refl new)).symm.trans hk

/-- What an access does after its events. -/
private def finish (roots : Bool) (x : Nat) :
    MiriTbResult MiriSegment → MiriTbResult MiriSegment
  | .err seg err => .err seg err
  | .ok seg => if roots then .err seg (.multipleRoots x) else .ok seg

private theorem Same.finish {r r' : MiriTbResult MiriSegment}
    (h : Same new loc r r') (roots : Bool) :
    Same new loc (finish roots x r) (finish roots x r') := by
  cases h with
  | err => exact .err
  | ok stays hE =>
    cases roots with
    | true => exact .err
    | false => exact .ok stays hE

private theorem Same.result : ∀ {r r' : MiriTbResult MiriSegment},
    Same new loc r r' →
      match r with
      | .ok seg => ∃ loc',
        r' = .ok ⟨seg.offset, seg.size, seg.entries ++ [⟨new, loc'⟩]⟩ ∧
          Stays loc loc'
      | .err _ _ => ∃ seg err, r' = .err seg err
  | _, _, .ok stays _ => ⟨_, rfl, stays⟩
  | _, _, .err => ⟨_, _, rfl⟩

/-! ## Trees -/

private theorem other_in (h : x ≠ new) : without [new] x = true :=
  congrArg Bool.not (no_beq h)

private theorem leaf_out (new : Nat) : without [new] new = false :=
  congrArg Bool.not (nat_beq_refl new)

private theorem filter_same {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, (∀ x, x ∈ xs → p x = true) → xs.filter p = xs
  | [], _ => rfl
  | x :: _, h => (filter_true (h x (.head _))).trans
    (congrArg (x :: ·) (filter_same fun y hy => h y (.tail _ hy)))

/-- Leaving out the leaf gives the tree as it was before. -/
private theorem nodes_leaf (parent : Nat) :
    ∀ {T : List MiriTopoNode}, (∀ m, m ∈ T → m.tag ≠ new ∧
        ∀ c, c ∈ m.children → c ≠ new) →
      nodes (without [new]) (miriInsertChildTopo T parent new) = T
  | [], _ => ite_no (leaf_out new)
  | m :: T, h => by
    let ⟨hm, hc⟩ := h m (.head _)
    have hc : m.children.filter (without [new]) = m.children :=
      filter_same fun c h => other_in (hc c h)
    have hd : miriInsertChildTopo (m :: T) parent new =
      (if Nat.beq m.tag parent then
        ⟨m.tag, m.parent, m.children ++ [new]⟩ else m) ::
          miriInsertChildTopo T parent new := rfl
    rw [hd]
    unfold nodes
    rw [nodes_leaf parent fun m hm => h m (.tail _ hm)]
    cases Nat.beq m.tag parent with
    | false =>
      exact (ite_true_of (other_in hm)).trans
        (congrArg (MiriTopoNode.mk m.tag m.parent · :: T) hc)
    | true =>
      refine (ite_true_of (other_in hm)).trans
        (congrArg (MiriTopoNode.mk m.tag m.parent · :: T) ?_)
      change (m.children ++ [new]).filter (without [new]) = m.children
      rw [Prune.filter_append, hc, filter_false (leaf_out new)]
      exact List.append_nil _

private theorem leaf_node {T : List MiriTopoNode} {parent : Nat}
    (h : ∀ m, m ∈ T → m.tag ≠ new ∧ m.parent ≠ some new) :
    ∀ m, m ∈ miriInsertChildTopo T parent new →
      m = ⟨new, some parent, []⟩ ∨ m.tag ≠ new ∧ m.parent ≠ some new :=
  Every.append (Every.map (P := fun m : MiriTopoNode =>
      m.tag ≠ new ∧ m.parent ≠ some new) h fun m hm => by
    cases Nat.beq m.tag parent <;> exact .inr hm) (.cons (.inl rfl) .nil)

private theorem leaf_junk {T : List MiriTopoNode} {parent : Nat}
    (h : ∀ m, m ∈ T → m.tag ≠ new ∧ m.parent ≠ some new) :
    Junk (without [new]) (miriInsertChildTopo T parent new) where
  parent m hm hk p hp := by
    cases leaf_node h m hm with
    | inl hm => rw [hm, leaf_out] at hk; cases hk
    | inr hm => exact other_in fun he => hm.2 (by rw [hp, he])
  children m hm hk c hc := by
    cases leaf_node h m hm with
    | inl hm => rw [hm] at hc; cases hc
    | inr hm => rw [other_in hm.1] at hk; cases hk
  root m hm hk := by
    cases leaf_node h m hm with
    | inl hm => rw [hm]; exact fun h => nomatch h
    | inr hm => rw [other_in hm.1] at hk; cases hk

/-- An access through another tag than the leaf `new`, which no frame protects,
gives every other tag the same state with or without the leaf, or fails in both
cases. For the leaf it does not count as an access, and the permission `Cell`
stays.

Each tree that the machine builds is like `T`. It adds a tag only below one that
is in the tree, so no node has the parent `new` before that tag is there. With
such a node, an access could fail without the leaf but succeed with it. -/
theorem leaf_access {T : List MiriTopoNode} {P : List Nat} {parent new x : Nat}
    {G : List MiriTagEntry} {loc : MiriLocState} {kind : MiriAccessKind}
    {mode : MiriVisitMode} {o n : Nat}
    (shape : shaped T = true) (root : rooted T x = true)
    (up : ∀ m, m ∈ T → m.parent ≠ some new)
    (fresh : miriFindTopoNode? new T = none)
    (stateless : miriFindTagEntry? new G = none)
    (free : miriNatListMem new P = false) (other : x ≠ new) :
    match miriPerformSegmentAccess T P x kind mode ⟨o, n, G⟩ with
    | .ok seg => ∃ loc', miriPerformSegmentAccess
        (miriInsertChildTopo T parent new) P x kind mode
        ⟨o, n, G ++ [⟨new, loc⟩]⟩ =
          .ok ⟨seg.offset, seg.size, seg.entries ++ [⟨new, loc'⟩]⟩ ∧
        loc'.accessed = loc.accessed ∧ (loc.perm = .cell → loc'.perm = .cell)
    | .err _ _ => ∃ seg err, miriPerformSegmentAccess
        (miriInsertChildTopo T parent new) P x kind mode
        ⟨o, n, G ++ [⟨new, loc⟩]⟩ = .err seg err := by
  have old : ∀ {y}, has y T = true → y ≠ new := fun h he => by
    unfold has at h
    rw [he, fresh] at h
    cases h
  have hG : ∀ e, e ∈ G → e.tag ≠ new := fun e he ht => by
    let ⟨_, h⟩ := find_present (key := MiriTagEntry.tag) (tag_member he)
    rw [ht] at h
    cases h.symm.trans stateless
  have junk := leaf_junk (parent := parent) fun m hm =>
    ⟨old (has_of_mem hm), up m hm⟩
  have hT := nodes_leaf parent fun m hm =>
    ⟨old (has_of_mem hm), fun _ hc => old (shaped_child shape hm hc)⟩
  have hE : entries (without [new]) (G ++ [⟨new, loc⟩]) = G :=
    (entries_snoc_false (e := ⟨new, loc⟩) (leaf_out new) G).trans
      (filter_same fun e he => other_in (hG e he))
  have stated : Stated (without [new]) (miriInsertChildTopo T parent new)
      (G ++ [⟨new, loc⟩]) := fun _ _ c _ hc => by
    rw [nat_eq_of_beq (bool_not_false_eq_true hc), find_leaf]
    rfl
  let ⟨events, foreign⟩ := Prune.traverse junk (other_in other)
    (by rw [hT]; exact root) (by rw [hT]; exact shape) stated kind mode o n o n
  have found := Prune.find (other_in other) (miriInsertChildTopo T parent new)
  have roots := Prune.multipleRoots junk
  rw [hT, hE] at events
  rw [hT] at found roots
  have h : Same new loc (miriPerformSegmentAccess T P x kind mode ⟨o, n, G⟩)
      (miriPerformSegmentAccess (miriInsertChildTopo T parent new) P x kind
        mode ⟨o, n, G ++ [⟨new, loc⟩]⟩) := by
    rw [segment_eq, segment_eq, found, roots, events, find_other other]
    cases miriFindTopoNode? x (miriInsertChildTopo T parent new) with
    | none => exact .err
    | some _ =>
      cases he : miriFindTagEntry? x G with
      | none => exact .err
      | some e =>
        dsimp only [Option.map]
        cases miriPerformLocAccess x e.loc kind .localAccess
            (miriNatListMem x P) with
        | err _ _ => exact .err
        | ok st =>
          exact (Same.events free kind _ (fun ev h hk => (foreign ev h hk).1)
            (.update other hG he st ⟨rfl, id⟩)).finish _
  exact h.result

/-- `leaf_access` for the release of the protector of another tag. -/
theorem leaf_release {T : List MiriTopoNode} {P : List Nat} {parent new x : Nat}
    {G : List MiriTagEntry} {loc : MiriLocState} {o n : Nat}
    (shape : shaped T = true) (root : rooted T x = true)
    (up : ∀ m, m ∈ T → m.parent ≠ some new)
    (fresh : miriFindTopoNode? new T = none)
    (stateless : miriFindTagEntry? new G = none)
    (free : miriNatListMem new P = false) (other : x ≠ new) :
    match Segments.releaseSegment T P x ⟨o, n, G⟩ with
    | .ok seg => ∃ loc', Segments.releaseSegment
        (miriInsertChildTopo T parent new) P x ⟨o, n, G ++ [⟨new, loc⟩]⟩ =
          .ok ⟨seg.offset, seg.size, seg.entries ++ [⟨new, loc'⟩]⟩ ∧
        loc'.accessed = loc.accessed ∧ (loc.perm = .cell → loc'.perm = .cell)
    | .err _ _ => ∃ seg err, Segments.releaseSegment
        (miriInsertChildTopo T parent new) P x ⟨o, n, G ++ [⟨new, loc⟩]⟩ =
          .err seg err := by
  unfold Segments.releaseSegment
  rw [find_other other]
  cases miriFindTagEntry? x G with
  | none => exact ⟨_, _, rfl⟩
  | some e =>
    dsimp only
    cases miriAssociatedAccess e.loc.perm with
    | none => exact ⟨loc, rfl, rfl, id⟩
    | some kind =>
      cases e.loc.accessed with
      | false => exact ⟨loc, rfl, rfl, id⟩
      | true => exact leaf_access shape root up fresh stateless free other

end Anneal.MiriTreeBorrows

end

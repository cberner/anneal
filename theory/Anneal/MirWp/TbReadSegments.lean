-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadNodes

@[expose] public section

namespace Anneal.MirWp.ReadTree

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.SharedBorrow

/-!
A segment contains a permission for each node of the topology.
Process one or more read events, preserving every permission and tag
as the accessed flags and skip caches evolve.
-/

variable {r t c : Nat} {tree : Tree} {es : List MiriTagEntry}

/-- Shared descendants may include non-frozen interior-mutable spans. -/
def Safe (r : Nat) (e : MiriTagEntry) : Prop :=
  ((e.loc.perm = .frozen ∨ e.loc.perm = .cell) ∧ e.tag ≠ r) ∨ (e.tag = r ∧ e.loc.perm = .unique)

structure Entries (r : Nat) (tree : Tree) (es : List MiriTagEntry) : Prop where
  tags : es.map MiriTagEntry.tag = tree.map MiriTopoNode.tag
  safe : Every (Safe r) es

theorem Entries.present (h : Entries r tree es) (known : Known tree t) :
    ∃ loc, miriFindTagEntry? t es = some ⟨t, loc⟩ ∧ Safe r ⟨t, loc⟩ := by
  have member : t ∈ es.map MiriTagEntry.tag := by rw [h.tags]; exact known
  let ⟨entry, eq⟩ := find_present member
  let ⟨mem, same⟩ := find_sound eq
  cases entry with
  | mk k loc =>
    change k = t at same
    subst k
    exact ⟨loc, eq, h.safe _ mem⟩

private theorem here_or_later {a b : Nat} {xs : List Nat} (h : a ∈ b :: xs) :
    a = b ∨ a ∈ xs := by
  cases h with
  | head => exact .inl rfl
  | tail _ mem => exact .inr mem

def update (e x : MiriTagEntry) : MiriTagEntry :=
  if Nat.beq x.tag e.tag then e else x

-- The fold appends a tag only when it was absent. Here the target
-- was already registered and the result is the pointwise update.
theorem upsert (e : MiriTagEntry) (known : e.tag ∈ es.map MiriTagEntry.tag) :
    miriUpsertTagEntry e es = es.map (update e) := by
  let step := fun (acc : Bool × List MiriTagEntry) (x : MiriTagEntry) =>
    if Nat.beq x.tag e.tag then (true, acc.2 ++ [e]) else (acc.1, acc.2 ++ [x])
  have go : ∀ xs : List MiriTagEntry, ∀ acc : Bool × List MiriTagEntry, acc.1 = true ∨ e.tag ∈ xs.map MiriTagEntry.tag →
      xs.foldl step acc = (true, acc.2 ++ xs.map (update e)) := by
    intro xs
    induction xs with
    | nil =>
      intro acc ok
      cases ok with
      | inl used =>
        cases acc with
        | mk flag ys =>
          cases flag with
          | true => rw [List.map_nil, List.append_nil]; rfl
          | false => cases used
      | inr absent => cases absent
    | cons x xs ih =>
      intro acc ok
      have rest : (step acc x).1 = true ∨ e.tag ∈ xs.map MiriTagEntry.tag := by
        unfold step
        cases eq : Nat.beq x.tag e.tag with
        | true => exact .inl rfl
        | false =>
          cases ok with
          | inl used => exact .inl used
          | inr mem =>
            cases here_or_later mem with
            | inl same => rw [same, nat_beq_refl] at eq; cases eq
            | inr tail => exact .inr tail
      rw [List.foldl, ih _ rest, List.map_cons, List.append_cons]
      unfold step update
      cases Nat.beq x.tag e.tag <;> rfl
  change (if (es.foldl step (false, [])).1 then (es.foldl step (false, [])).2
    else (es.foldl step (false, [])).2 ++ [e]) = _
  rw [go _ _ (.inr known)]
  rfl

private theorem mapped_tags (f : MiriTagEntry → MiriTagEntry)
    (ok : ∀ x, (f x).tag = x.tag) (xs : List MiriTagEntry) :
    (xs.map f).map MiriTagEntry.tag = xs.map MiriTagEntry.tag := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.map_cons, List.map_cons, ok, ih]

theorem upsertTags (e : MiriTagEntry) (known : e.tag ∈ es.map MiriTagEntry.tag) :
    (miriUpsertTagEntry e es).map MiriTagEntry.tag = es.map MiriTagEntry.tag := by
  rw [upsert e known]
  refine mapped_tags _ ?_ es
  intro x
  unfold update
  cases ht : Nat.beq x.tag e.tag with
  | false => rfl
  | true => exact (Nat.eq_of_beq_eq_true ht).symm

theorem Entries.change (h : Entries r tree es) (e : MiriTagEntry)
    (known : Known tree e.tag) (valid : Safe r e) :
    Entries r tree (miriUpsertTagEntry e es) := by
  have item : e.tag ∈ es.map MiriTagEntry.tag := by rw [h.tags]; exact known
  refine ⟨(upsertTags e item).trans h.tags,?_⟩
  · rw [upsert e item]
    refine h.safe.map ?_
    intro x ok
    unfold update
    cases Nat.beq x.tag e.tag with
    | false => exact ok
    | true => exact valid

private theorem locRead {ev : MiriTraversalEvent} {loc : MiriLocState}
    (ok : Safe r ⟨ev.tag, loc⟩) (child : ev.rel = .foreignAccess → ev.tag ≠ r)
    (prot : Bool) :
    ∃ result, miriPerformLocAccess ev.tag loc .read ev.rel prot = .ok result ∧
      Safe r ⟨ev.tag, result⟩ := by
  cases loc with
  | mk perm seen cache =>
    cases ok with
    | inl branch =>
      let ⟨shared,childTag⟩ := branch
      change perm = .frozen ∨ perm = .cell at shared
      cases ev with
      | mk tag rel =>
        cases shared with
        | inl frozen =>
          subst perm
          cases rel <;> cases prot <;> cases seen <;> exact ⟨_,rfl,.inl ⟨.inl rfl,childTag⟩⟩
        | inr cell =>
          subst perm
          cases rel <;> cases prot <;> cases seen <;> exact ⟨_,rfl,.inl ⟨.inr rfl,childTag⟩⟩
    | inr root =>
      let ⟨eq, unique⟩ := root
      change perm = .unique at unique
      subst perm
      cases ev with
      | mk tag rel =>
        cases rel with
        | foreignAccess => exact False.elim (child rfl eq)
        | localAccess =>
          cases prot <;> cases seen <;> exact ⟨_, rfl, .inr ⟨eq, rfl⟩⟩

/-- Positive-length segments in order, without overlaps or gaps. -/
inductive Cover (r : Nat) (tree : Tree) : Nat → Nat → List MiriSegment → Prop where
  | nil (i) : Cover r tree i i []
  | cons {off size es hi xs} (pos : 0 < size) (valid : Entries r tree es)
      (rest : Cover r tree (off + size) hi xs) :
      Cover r tree off hi (⟨off,size,es⟩ :: xs)

/-- The allocation's tree is built by shared reborrows from its unique root.
Each segment of the allocation carries permissions for the entire tree. -/
def Live (st : MiriTbState) (aid r total : Nat) (tree : Tree) : Prop :=
  Topology r tree ∧ ∃ segs,
    miriFindAllocTree? aid st.allocTrees = some ⟨aid, tree, segs⟩ ∧ Cover r tree 0 total segs



private theorem drop_first {α : Type} {xs : List α} {P : α → Prop}
    (h : Every P xs) : Every P (xs.drop 1) := by
  cases xs with
  | nil => exact .nil
  | cons x xs => exact fun y mem => h _ (.tail x mem)

private theorem process {events : List MiriTraversalEvent}
    (items : Every (Allowed r tree) events) (entries : Entries r tree es)
    (prot : List Nat) (off size : Nat) :
    ∃ es', miriProcessSegmentEvents prot .read ⟨off, size, es⟩ events =
      .ok ⟨off, size, es'⟩ ∧ Entries r tree es' := by
  let inv := fun res : MiriTbResult MiriSegment =>
    ∃ es', res = .ok ⟨off, size, es'⟩ ∧ Entries r tree es'
  unfold miriProcessSegmentEvents
  refine items.fold (inv := inv) ⟨_, rfl, entries⟩ ?_
  intro s ev hs allowed
  let ⟨ys, ok, valid⟩ := hs
  subst s
  let ⟨loc, find, safe⟩ := valid.present allowed.1
  let ⟨res, next, good⟩ := locRead (ev := ev) safe allowed.2 (miriNatListMem ev.tag prot)
  dsimp only
  rw [find]
  dsimp only
  rw [next]
  exact ⟨_, rfl, valid.change _ allowed.1 good⟩

theorem segment_read (top : Topology r tree) (entries : Entries r tree es)
    (tag : Known tree t) (prot : List Nat) (mode : MiriVisitMode) (off size : Nat) :
    ∃ es', miriPerformSegmentAccess tree prot t .read mode ⟨off, size, es⟩ =
      .ok ⟨off, size, es'⟩ ∧ Entries r tree es' := by
  let ⟨node, found⟩ := tag.found
  let ⟨loc, find, safe⟩ := entries.present tag
  let ⟨res, next, good⟩ := locRead (ev := ⟨t, .localAccess⟩) safe
    (by intro eq; cases eq) (miriNatListMem t prot)
  let evs := traversal top tag ⟨off, size, es⟩ .read mode
  let ⟨es', done, valid⟩ := process (drop_first evs)
    (entries.change _ tag good) prot off size
  refine ⟨es', ?_, valid⟩
  unfold miriPerformSegmentAccess
  dsimp only
  rw [found, find]
  dsimp only at next
  dsimp only
  rw [next]
  dsimp only
  rw [done, top.single]
  rfl

end Anneal.MirWp.ReadTree

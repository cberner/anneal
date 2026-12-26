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
import Init.Data.List.Sublist

namespace SharedSegment
open SharedTree Trusted.MirSemantics

-- Direct induction on the two folds keeps quotient soundness out of the
-- dependencies of the segment proof.
private theorem find_append (t : Nat) (xs : List MiriTagEntry)
    (e : MiriTagEntry) :
    miriFindTagEntry? t (xs ++ [e]) =
      if Nat.beq e.tag t then some e else miriFindTagEntry? t xs := by
  let step := fun (old : Option MiriTagEntry) (x : MiriTagEntry) =>
    if Nat.beq x.tag t then some x else old
  have append (acc : Option MiriTagEntry) :
      (xs ++ [e]).foldl step acc = step (xs.foldl step acc) e := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x _ ih => exact ih (step acc x)
  exact append none

private theorem compare_folds {A B C : Type} {xs : List A}
    {f : B → A → B} {g : C → A → C} {b : B} {c : C}
    (rel : B → C → Prop) (init : rel b c)
    (step : ∀ x y z, rel y z → rel (f y x) (g z x)) :
    rel (xs.foldl f b) (xs.foldl g c) := by
  induction xs generalizing b c with
  | nil => exact init
  | cons x _ ih => exact ih (step x b c init)

-- Compare the lookup with the updated prefix at each step. When the
-- flag is false, finishing that prefix appends the new entry. When it
-- is true, every matching entry has been replaced, including the last
-- one that lookup returns.
private theorem find_upsert (t : Nat) (xs : List MiriTagEntry)
    (e : MiriTagEntry) :
    miriFindTagEntry? t (miriUpsertTagEntry e xs) =
      if Nat.beq e.tag t then some e else miriFindTagEntry? t xs := by
  unfold miriUpsertTagEntry miriFindTagEntry?
  apply compare_folds (fun (out : Bool × List MiriTagEntry) old =>
    miriFindTagEntry? t (if out.1 then out.2 else out.2 ++ [e]) =
      if Nat.beq e.tag t then some e else old)
  · exact find_append t [] e
  intro x out old prev
  cases hit : Nat.beq x.tag e.tag with
  | true =>
    have same := Nat.eq_of_beq_eq_true hit
    cases flag : out.1 <;> cases query : Nat.beq e.tag t <;>
      simp only [flag, same, find_append, query, Bool.false_eq_true,
        ite_false, ite_true] at prev ⊢ <;> exact prev
  | false =>
    cases query : Nat.beq e.tag t with
    | true =>
      have same := Nat.eq_of_beq_eq_true query
      subst t
      cases flag : out.1 <;>
        simp only [flag, find_append, hit, Nat.beq_refl, Bool.false_eq_true,
          ite_false, ite_true] at prev ⊢ <;> exact prev
    | false =>
      cases flag : out.1 <;>
        simp only [flag, find_append, query, Bool.false_eq_true, ite_false,
          ite_true] at prev ⊢ <;> rw [prev]

-- A foreign read can freeze a unique root. Since the root is unprotected,
-- that transition cannot disable it. Frozen entries allow either read.
private theorem read_location {root t : Nat} {prot : List Nat}
    (free : miriNatListMem root prot = false) (rel : MiriRelatedness)
    (loc : MiriLocState)
    (perm : loc.perm = .frozen ∨ t = root ∧ loc.perm = .unique) :
    ∃ next, miriPerformLocAccess t loc .read rel (miriNatListMem t prot) =
        .ok next ∧
      (next.perm = .frozen ∨ t = root ∧ next.perm = .unique) := by
  unfold miriPerformLocAccess
  dsimp only
  cases perm with
  | inl frozen =>
    rw [frozen]
    cases rel <;> cases miriNatListMem t prot <;> cases loc.accessed <;>
      exact ⟨_, rfl, .inl rfl⟩
  | inr unique =>
    let ⟨atRoot, h⟩ := unique
    rw [atRoot, h, free]
    cases rel with
    | localAccess => exact ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩
    | foreignAccess => exact ⟨_, rfl, .inl rfl⟩

private theorem read_entry {root t : Nat} {known : Tags} {prot : List Nat}
    {xs : List MiriTagEntry} (free : miriNatListMem root prot = false)
    (entries : Entries root known xs) (ht : known t) (rel : MiriRelatedness) :
    ∃ e next, miriFindTagEntry? t xs = some e ∧
      miriPerformLocAccess t e.loc .read rel (miriNatListMem t prot) =
        .ok next ∧
      Entries root known (miriUpsertTagEntry ⟨t, next⟩ xs) := by
  let ⟨e, found, perm⟩ := entries t ht
  let ⟨next, read, allowed⟩ := read_location free rel e.loc perm
  refine ⟨e, next, found, read, ?_⟩
  intro u hu
  rw [find_upsert]
  dsimp only
  cases hit : Nat.beq t u with
  | false => exact entries u hu
  | true =>
    have same := Nat.eq_of_beq_eq_true hit
    subst u
    exact ⟨_, rfl, allowed⟩

private theorem read_events {root : Nat} {known : Tags} {prot : List Nat}
    {seg : MiriSegment} (free : miriNatListMem root prot = false)
    (entries : Entries root known seg.entries) (es : List MiriTraversalEvent)
    (tags : ∀ ev, ev ∈ es → known ev.tag) :
    ∃ next, miriProcessSegmentEvents prot .read seg es = .ok next ∧
      next.offset = seg.offset ∧ next.size = seg.size ∧
      Entries root known next.entries := by
  induction es generalizing seg with
  | nil => exact ⟨seg, rfl, rfl, rfl, entries⟩
  | cons ev es ih =>
    let ⟨e, loc, found, read, updated⟩ :=
      read_entry free entries (tags ev (.head _)) ev.rel
    let after := { seg with
      entries := miriUpsertTagEntry ⟨ev.tag, loc⟩ seg.entries }
    let ⟨next, done, offset, size, ok⟩ :=
      ih (seg := after) updated (fun x mem => tags x (.tail _ mem))
    refine ⟨next, ?_, offset, size, ok⟩
    unfold miriProcessSegmentEvents
    simp only [List.foldl_cons, found, read]
    exact done

theorem segment (events : EventLaw) : SegmentLaw := by
  intro root known tree nodes t ht prot free mode seg entries
  let ⟨node, present⟩ := nodes.complete t ht
  let ⟨e, loc, found, read, updated⟩ :=
    read_entry free entries ht .localAccess
  let after := { seg with entries := miriUpsertTagEntry ⟨t, loc⟩ seg.entries }

  -- The traversal uses the original segment to decide which tags to skip.
  -- Its remaining events run on the entries updated by the initial local read.
  let tail := (miriTraverseSegmentEvents tree seg t .read mode).drop 1
  let ⟨next, done, offset, size, ok⟩ :=
    read_events (seg := after) free updated tail (fun ev mem =>
      events known tree nodes t ht seg mode ev (List.mem_of_mem_drop mem))
  refine ⟨next, ?_, offset, size, ok⟩
  dsimp only [after, tail] at done
  simp only [miriPerformSegmentAccess, present, found, read, done,
    nodes.roots, Bool.false_eq_true, ite_false]

end SharedSegment

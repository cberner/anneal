-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Contents
public import Anneal.Redb.Mutation
public import Anneal.Redb.Rebuild

@[expose] public section

namespace Anneal.Redb

/-- A successful search identifies a prefix and suffix, with the old
binding, if present, in between. This works for prefix separators and
for comparison-equivalent keys with distinct byte representations. -/
structure Gap (ord : KeyOrder) (key : Bytes) (left right : List Entry) : Prop where
  first : Ascending ord left
  last : Ascending ord right
  lower : ∀ x, x ∈ left → ord.lt x.1 key = true
  upper : ∀ y, y ∈ right → ord.lt key y.1 = true

theorem Gap.sorted {ord key left right} (gap : Gap ord key left right) (v : Option Bytes) :
    Ascending ord (left ++ (slot key v ++ right)) := by
  cases gap with
  | mk first last lower upper =>
    induction first with
    | nil =>
      cases v with
      | none => exact last
      | some value => exact .cons upper last
    | @cons x xs before _ ih =>
      apply Ascending.cons
      · intro y mem
        have lt := lower x (.head _)
        cases append_cases mem with
        | inl m => exact before y m
        | inr m =>
          cases append_cases m with
          | inl atKey =>
            cases v with
            | none => cases atKey
            | some value =>
              change y ∈ [(key, value)] at atKey
              cases atKey with
              | head => exact lt
              | tail _ impossible => cases impossible
          | inr r => exact ord.lt_le x.1 key y.1 lt (ord.asymm _ _ (upper y r))
      · exact ih (fun y h => lower y (.tail x h))

theorem Gap.absent {ord key left right} (gap : Gap ord key left right)
    (q : Bytes) (eq : equivalent ord q key = true) :
    lookup ord q left = none ∧ lookup ord q right = none := by
  unfold equivalent at eq
  cases a : ord.lt q key <;> cases b : ord.lt key q <;> rw [a, b] at eq <;> cases eq
  constructor
  · apply lookup_miss
    intro x mem
    unfold equivalent
    rw [ord.lt_le x.1 key q (gap.lower x mem) a]
    cases ord.lt q x.1 <;> rfl
  · apply lookup_miss
    intro y mem
    unfold equivalent
    rw [ord.le_lt q key y.1 b (gap.upper y mem)]
    rfl

/-- Equivalent keys can have distinct encodings. Replacing a value in
place keeps the bytes of the resident key. -/
theorem compare_equivalent {ord q k} (eq : equivalent ord q k = true) (x : Bytes) :
    ord.lt x q = ord.lt x k ∧ ord.lt q x = ord.lt k x := by
  unfold equivalent at eq
  cases a : ord.lt q k <;> cases b : ord.lt k q <;> rw [a, b] at eq <;> cases eq
  constructor
  · cases c : ord.lt x q with
    | true => exact (ord.lt_le x q k c b).symm
    | false =>
      cases d : ord.lt x k with
      | false => rfl
      | true => exact Eq.trans c.symm (ord.lt_le x k q d a)
  · cases c : ord.lt q x with
    | true => exact (ord.le_lt k q x a c).symm
    | false =>
      cases d : ord.lt k x with
      | false => rfl
      | true => exact Eq.trans c.symm (ord.le_lt q k x b d)

private theorem lookup_equivalent {ord q k} (eq : equivalent ord q k = true)
    (xs : List Entry) : lookup ord q xs = lookup ord k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if equivalent ord q x.1 then some x.2 else lookup ord q xs) =
      (if equivalent ord k x.1 then some x.2 else lookup ord k xs)
    unfold equivalent
    rw [(compare_equivalent eq x.1).1, (compare_equivalent eq x.1).2, ih]

/-- Every query has a place in the ordered contents. Return the resident
encoding for a hit and the requested encoding for a miss. -/
theorem Ascending.locate {ord xs} (sorted : Ascending ord xs) (q : Bytes) :
    ∃ key left right old, equivalent ord q key = true ∧ Gap ord key left right ∧
      xs = left ++ (slot key old ++ right) := by
  have self : equivalent ord q q = true := by
    unfold equivalent
    rw [ord.irrefl]
    rfl
  induction sorted with
  | nil =>
    exact ⟨q, [], [], none, self, ⟨.nil, .nil, (fun _ h => by cases h),
      (fun _ h => by cases h)⟩, rfl⟩
  | @cons x xs before tail ih =>
    cases a : ord.lt x.1 q with
    | false =>
      cases b : ord.lt q x.1 with
      | false =>
        have eq : equivalent ord q x.1 = true := by
          unfold equivalent
          rw [a, b]
          rfl
        exact ⟨x.1, [], xs, some x.2, eq,
          ⟨.nil, tail, (fun _ h => by cases h), before⟩, rfl⟩
      | true =>
        refine ⟨q, [], x :: xs, none, self, ⟨.nil, .cons before tail,
          (fun _ h => by cases h), ?_⟩, rfl⟩
        intro y h
        cases h with
        | head => exact b
        | tail _ m => exact ord.le_lt _ _ _ a (before y m)
    | true =>
      cases ih with
      | intro k h =>
        cases h with
        | intro left h =>
          cases h with
          | intro right h =>
            cases h with
            | intro old result =>
              have eq := result.1
              have gap := result.2.1
              have split := result.2.2
              refine ⟨k, x :: left, right, old, eq, ⟨.cons ?_ gap.first,
                gap.last, ?_, gap.upper⟩, congrArg (List.cons x) split⟩
              · intro y m
                apply before
                rw [split]
                exact List.mem_append_left _ m
              · intro y m
                cases m with
                | head => exact Eq.trans (compare_equivalent eq x.1).1.symm a
                | tail _ h => exact gap.lower y h

/-- All heights, including publication of a split root or collapse to
one surviving child. The store transition witnesses which pages were
reused, written, or released. The search decomposition ties the output
entries to the input, independently of the chosen page boundaries.
An in-place replacement can retain the resident key. A rebuilt leaf
can instead store the caller's comparison-equivalent encoding. -/
theorem publish_update {fmt ord s t u root h p pages q key stored left right old new}
    (before : ValidTree fmt ord s root (left ++ (slot key old ++ right)))
    (eq : equivalent ord q key = true) (gap : Gap ord key left right)
    (encoding : equivalent ord key stored = true)
    (build : Rebuild fmt ord s t h [p] [] pages (left ++ (slot stored new ++ right)))
    (free : Retire pages t u) :
    ∃ after : ValidTree fmt ord u (some p) (left ++ (slot stored new ++ right)),
      Update (contents before) (contents after) q new old := by
  have after := publish build free
  have changeAtKey := update_at_gap key left right old new gap.absent before.sorted (gap.sorted new)
  refine ⟨after, Eq.trans changeAtKey.1 (lookup_equivalent eq _).symm, ?_⟩
  intro x
  have same : equivalent ord x q = equivalent ord x key := by
    unfold equivalent
    rw [(compare_equivalent eq x).1, (compare_equivalent eq x).2]
  have sameSlot : lookup ord x (left ++ (slot stored new ++ right)) =
      lookup ord x (left ++ (slot key new ++ right)) := by
    rw [lookup_append, lookup_append ord x left (slot key new ++ right)]
    cases new with
    | none => rfl
    | some value =>
      have keys : equivalent ord x key = equivalent ord x stored := by
        unfold equivalent
        rw [(compare_equivalent encoding x).1, (compare_equivalent encoding x).2]
      cases lookup ord x left with
      | some _ => rfl
      | none =>
        change (if equivalent ord x stored then some value else lookup ord x right) =
          (if equivalent ord x key then some value else lookup ord x right)
        rw [keys]
  change lookup ord x (left ++ (slot stored new ++ right)) =
    if equivalent ord x q then new else lookup ord x (left ++ (slot key old ++ right))
  rw [same, sameSlot]
  exact changeAtKey.2 x

/-- Check the actual output bytes of a nonempty root leaf. The store
contract supplies liveness, the search inequalities supply strict order.
The old tree may have occupied more pages, e.g. before a root collapse. -/
theorem written_leaf_update {fmt ord s t root key left right old new p raw}
    (before : ValidTree fmt ord s root (left ++ (slot key old ++ right)))
    (gap : Gap ord key left right)
    (write : Written s t p raw)
    (read : decodePage fmt raw = some (.leaf (left ++ (slot key new ++ right))))
    (fits : LeafFits fmt raw (left ++ (slot key new ++ right))) :
    ∃ after : ValidTree fmt ord t (some p) (left ++ (slot key new ++ right)),
      Update (contents before) (contents after) key new old := by
  have unique : UniquePages [p] := .cons (by intro h; cases h) .nil
  have after : ValidTree fmt ord t (some p) (left ++ (slot key new ++ right)) :=
    ⟨0, [p], unique, .leaf write.2.2 read fits (gap.sorted new)⟩
  exact ⟨after, update_at_gap key left right old new gap.absent before.sorted after.sorted⟩

/-- Removing the last entry releases the root and returns the previous
value. A root pointing at a zero-length leaf would violate LeafFits. -/
theorem remove_last {fmt ord s t p key value}
    (before : ValidTree fmt ord s (some p) [(key, value)]) (free : Freed s t p) :
    t p = none ∧ ∃ after : ValidTree fmt ord t none [],
      Update (contents before) (contents after) key none (some value) := by
  have after : ValidTree fmt ord t none [] := rfl
  exact ⟨free.2.2, after, update_at_gap key [] [] (some value) none
    (fun _ _ => ⟨rfl, rfl⟩) before.sorted after.sorted⟩


/-- Removing a single binding from an ordered list exposes its search
gap. Neither side contains another representative of the same key. -/
private theorem removed_gap {ord e xs ys} (removed : Mutation.Removed e xs ys)
    (sorted : Ascending ord xs) :
    ∃ left right, xs = left ++ (e :: right) ∧ ys = left ++ right ∧ Gap ord e.1 left right := by
  induction removed with
  | head xs =>
    cases sorted with
    | cons lt rest =>
      exact ⟨[], xs, rfl, rfl, .nil, rest, (fun _ h => by cases h), lt⟩
  | @tail a xs ys _ ih =>
    cases sorted with
    | cons before rest =>
      cases ih rest with
      | intro left more =>
        cases more with
        | intro right parts =>
          have gap := parts.2.2
          refine ⟨a :: left, right, congrArg (List.cons a) parts.1,
            congrArg (List.cons a) parts.2.1, .cons ?_ gap.first, gap.last, ?_, gap.upper⟩
          · intro y mem
            apply before
            rw [parts.1]
            exact List.mem_append_left _ mem
          · intro x hit
            cases hit with
            | head =>
              apply before
              rw [parts.1]
              exact List.mem_append_right _ (.head _)
            | tail _ mem => exact gap.lower x mem

/-- The map law for one erased binding includes the value returned to
the caller. It holds also for a query whose encoding is different but
equivalent under the key order. -/
theorem Mutation.Removed.update {ord e xs ys q} (removed : Mutation.Removed e xs ys)
    (before : Ascending ord xs) (after : Ascending ord ys)
    (eq : equivalent ord q e.1 = true) :
    Update (ord := ord) ⟨xs, before⟩ ⟨ys, after⟩ q none (some e.2) := by
  cases removed_gap removed before with
  | intro left more =>
    cases more with
    | intro right parts =>
      have gap := parts.2.2
      cases parts.1
      cases parts.2.1
      have change := update_at_gap e.1 left right (some e.2) none gap.absent before after
      refine ⟨Eq.trans change.1 (lookup_equivalent eq _).symm, ?_⟩
      intro x
      have same : equivalent ord x q = equivalent ord x e.1 := by
        unfold equivalent
        rw [(compare_equivalent eq x).1, (compare_equivalent eq x).2]
      rw [same]
      exact change.2 x

/-- A deferred deletion becomes a map update after one local write.
The old tree is still readable while the guard holds the page. Its
logical count can differ from the decremented header until release. -/
theorem Mutation.PendingRemoval.map_on_drop {fmt ord s root n xs p e left right q t dst}
    (pending : Mutation.PendingRemoval fmt ord s root n xs p e left right)
    (eq : equivalent ord q e.1 = true) (write : Written s t p dst)
    (read : decodePage fmt dst = some (.leaf (left ++ right))) :
    ∃ before : ValidTree fmt ord s (some root) xs,
      ∃ ys, ∃ after : Mutation.Counted fmt ord t (some root) n ys,
        Update (contents before) (contents after.tree) q none (some e.2) := by
  have before : ValidTree fmt ord s (some root) xs := by
    cases pending with
    | held row unique _ _ _ _ _ _ => exact ⟨_, _, unique, row⟩
  cases pending.complete write read with
  | intro ys done =>
    exact ⟨before, ys, done.2, done.1.update before.sorted done.2.tree.sorted eq⟩

end Anneal.Redb

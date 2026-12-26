-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Tree

@[expose] public section

namespace Anneal.Redb

/-- A finite map with exactly one binding per comparison-equivalence class.
Its canonical enumeration is the in-order concatenation of the leaves. -/
structure Contents (ord : KeyOrder) where
  entries : List Entry
  sorted : Ascending ord entries

def contents {fmt decode ord s root xs} (t : WellFormedTree fmt decode ord s root xs) :
    Contents ord :=
  ⟨xs, t.sorted⟩

def equivalent (ord : KeyOrder) (x y : Bytes) : Bool :=
  !(ord.lt x y || ord.lt y x)

def lookup (ord : KeyOrder) (key : Bytes) (xs : List Entry) : Option Bytes :=
  xs.foldr (fun e found => if equivalent ord key e.1 then some e.2 else found) none

/-- Extensional specification for insertion, replacement and deletion.
The caller also gets the old binding. `none` as the new value deletes. -/
def Update {ord : KeyOrder} (before after : Contents ord) (key : Bytes)
    (value previous : Option Bytes) : Prop :=
  previous = lookup ord key before.entries ∧
  ∀ q, lookup ord q after.entries =
    if equivalent ord q key then value else lookup ord q before.entries

inductive Bound where
  | unbounded
  | included (key : Bytes)
  | excluded (key : Bytes)

def inRange (ord : KeyOrder) (lo hi : Bound) (key : Bytes) : Bool :=
  let lower := match lo with
    | .unbounded => true
    | .included k => !ord.lt key k
    | .excluded k => ord.lt k key
  let upper := match hi with
    | .unbounded => true
    | .included k => !ord.lt k key
    | .excluded k => ord.lt key k
  lower && upper

def scan (ord : KeyOrder) (lo hi : Bound) (xs : List Entry) : List Entry :=
  xs.foldr (fun e rest => if inRange ord lo hi e.1 then e :: rest else rest) []

def range {ord : KeyOrder} (m : Contents ord) (lo hi : Bound) (backward : Bool) :
    List Entry :=
  let xs := scan ord lo hi m.entries
  if backward then xs.reverse else xs

theorem lookup_append (ord : KeyOrder) (q : Bytes) (xs ys : List Entry) :
    lookup ord q (xs ++ ys) =
      match lookup ord q xs with
      | none => lookup ord q ys
      | some v => some v := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if equivalent ord q x.1 then some x.2 else lookup ord q (xs ++ ys)) =
      match (if equivalent ord q x.1 then some x.2 else lookup ord q xs) with
      | none => lookup ord q ys
      | some v => some v
    cases h : equivalent ord q x.1 with
    | false => exact ih
    | true => rfl

theorem lookup_miss {ord : KeyOrder} {q : Bytes} {xs : List Entry}
    (absent : ∀ x, x ∈ xs → equivalent ord q x.1 = false) :
    lookup ord q xs = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if equivalent ord q x.1 then some x.2 else lookup ord q xs) = none
    rw [absent x (.head _)]
    exact ih (fun y h => absent y (.tail x h))

/-- Equality with the separator routes left. The separator need not be
an actual binding. This is the search law needed at every branch. -/
theorem lookup_partition {ord : KeyOrder} {xs ys : List Entry} {sep : Bytes}
    (partition : Separates ord xs sep ys) (q : Bytes) :
    lookup ord q (xs ++ ys) =
      if ord.lt sep q then lookup ord q ys else lookup ord q xs := by
  rw [lookup_append]
  cases h : ord.lt sep q with
  | true =>
    have miss : lookup ord q xs = none := by
      apply lookup_miss
      intro x mem
      unfold equivalent
      rw [ord.le_lt x.1 sep q (partition.1 x mem) h]
      cases ord.lt q x.1 <;> rfl
    rw [miss]
    rfl
  | false =>
    have miss : lookup ord q ys = none := by
      apply lookup_miss
      intro y mem
      unfold equivalent
      rw [ord.le_lt q sep y.1 h (partition.2 y mem)]
      rfl
    rw [miss]
    cases lookup ord q xs <;> rfl

theorem scan_append (ord : KeyOrder) (lo hi : Bound) (xs ys : List Entry) :
    scan ord lo hi (xs ++ ys) = scan ord lo hi xs ++ scan ord lo hi ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (if inRange ord lo hi x.1 then x :: scan ord lo hi (xs ++ ys)
            else scan ord lo hi (xs ++ ys)) =
      (if inRange ord lo hi x.1 then x :: scan ord lo hi xs
       else scan ord lo hi xs) ++ scan ord lo hi ys
    rw [ih]
    cases inRange ord lo hi x.1 <;> rfl

/-- A changed store, root, height or page assignment is unobservable to
a client if the new representation has the same in-order bindings. -/
theorem same_contents {fmt decode ord s t p q xs}
    (old : WellFormedTree fmt decode ord s p xs)
    (new : WellFormedTree fmt decode ord t q xs) : contents old = contents new :=
  rfl

def slot (key : Bytes) (v : Option Bytes) : List Entry :=
  match v with
  | none => []
  | some bytes => [(key, bytes)]

private theorem lookup_splice (ord : KeyOrder) (q key : Bytes)
    (left right : List Entry) (v : Option Bytes)
    (gap : equivalent ord q key = true →
      lookup ord q left = none ∧ lookup ord q right = none) :
    lookup ord q (left ++ (slot key v ++ right)) =
      if equivalent ord q key then v else lookup ord q (left ++ right) := by
  rw [lookup_append, lookup_append ord q left right]
  cases eq : equivalent ord q key with
  | true =>
    rw [(gap eq).1]
    cases v with
    | none => exact (gap eq).2
    | some b =>
      change (if equivalent ord q key then some b else lookup ord q right) = some b
      rw [eq]
      rfl
  | false =>
    cases v with
    | none => rfl
    | some b =>
      cases lookup ord q left with
      | some _ => rfl
      | none =>
        change (if equivalent ord q key then some b else lookup ord q right) =
          lookup ord q right
        rw [eq]
        rfl

/-- Inserting a previously absent binding, replacing the binding at the
search position or deleting it implements a finite-map update. There is
no assumption on how either list was split into pages. -/
theorem update_at_gap {ord : KeyOrder} (key : Bytes) (left right : List Entry)
    (old new : Option Bytes)
    (gap : ∀ q, equivalent ord q key = true →
      lookup ord q left = none ∧ lookup ord q right = none)
    (before : Ascending ord (left ++ (slot key old ++ right)))
    (after : Ascending ord (left ++ (slot key new ++ right))) :
    Update (ord := ord) ⟨_, before⟩ ⟨_, after⟩ key new old := by
  constructor
  · change old = lookup ord key (left ++ (slot key old ++ right))
    rw [lookup_splice ord key key left right old (gap key)]
    unfold equivalent
    rw [ord.irrefl]
    rfl
  · intro q
    change lookup ord q (left ++ (slot key new ++ right)) =
      if equivalent ord q key then new else lookup ord q (left ++ (slot key old ++ right))
    rw [lookup_splice ord q key left right new (gap q),
        lookup_splice ord q key left right old (gap q)]
    cases equivalent ord q key <;> rfl

/-- Reversing a range changes only the direction of comparison. -/
def KeyOrder.reverse (ord : KeyOrder) : KeyOrder where
  lt x y := ord.lt y x
  irrefl := ord.irrefl
  asymm x y := ord.asymm y x
  le_lt x y z h k := ord.lt_le z y x k h
  lt_le x y z h k := ord.le_lt z y x k h

private theorem reverse_mem {x : Entry} {xs : List Entry} :
    x ∈ xs.reverse ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons y ys ih =>
    rw [List.reverse_cons]
    constructor
    · intro mem
      cases append_cases mem with
      | inl h => exact .tail y (ih.mp h)
      | inr h =>
        cases h with
        | head => exact .head _
        | tail _ impossible => cases impossible
    · intro mem
      cases mem with
      | head => exact List.mem_append_right _ (.head _)
      | tail _ h => exact List.mem_append_left _ (ih.mpr h)

private theorem Ascending.snoc {ord : KeyOrder} {x : Entry} {xs : List Entry}
    (sorted : Ascending ord xs) (last : ∀ y, y ∈ xs → ord.lt y.1 x.1 = true) :
    Ascending ord (xs ++ [x]) := by
  induction sorted with
  | nil =>
    apply Ascending.cons
    · intro y mem
      cases mem
    · exact .nil
  | @cons y ys before _ ih =>
    apply Ascending.cons
    · intro z mem
      cases append_cases mem with
      | inl h => exact before z h
      | inr h =>
        cases h with
        | head => exact last y (.head _)
        | tail _ impossible => cases impossible
    · exact ih (fun z h => last z (.tail y h))

theorem Ascending.reverse {ord : KeyOrder} {xs : List Entry}
    (sorted : Ascending ord xs) : Ascending ord.reverse xs.reverse := by
  induction sorted with
  | nil => exact .nil
  | cons before _ ih =>
    rw [List.reverse_cons]
    exact ih.snoc (fun y h => before y (reverse_mem.mp h))

theorem scan_mem (ord : KeyOrder) (lo hi : Bound) (xs : List Entry) (x : Entry) :
    x ∈ scan ord lo hi xs ↔ x ∈ xs ∧ inRange ord lo hi x.1 = true := by
  induction xs with
  | nil =>
    constructor
    · intro h
      cases h
    · intro h
      cases h.1
  | cons y ys ih =>
    change x ∈ (if inRange ord lo hi y.1 then y :: scan ord lo hi ys
                else scan ord lo hi ys) ↔ _
    cases keep : inRange ord lo hi y.1 with
    | false =>
      constructor
      · intro h
        exact ⟨.tail y (ih.mp h).1, (ih.mp h).2⟩
      · intro h
        cases h with
        | intro mem accepted =>
          cases mem with
          | head => rw [keep] at accepted; cases accepted
          | tail _ m => exact ih.mpr ⟨m, accepted⟩
    | true =>
      constructor
      · intro h
        change x ∈ y :: scan ord lo hi ys at h
        cases h with
        | head => exact ⟨.head _, keep⟩
        | tail _ m => exact ⟨.tail y (ih.mp m).1, (ih.mp m).2⟩
      · intro h
        cases h with
        | intro mem accepted =>
          cases mem with
          | head => exact .head _
          | tail _ m => exact .tail y (ih.mpr ⟨m, accepted⟩)

theorem Ascending.scan_sorted {ord : KeyOrder} {xs : List Entry}
    (sorted : Ascending ord xs) (lo hi : Bound) :
    Ascending ord (scan ord lo hi xs) := by
  induction sorted with
  | nil => exact .nil
  | @cons x xs before _ ih =>
    change Ascending ord (if inRange ord lo hi x.1 then x :: scan ord lo hi xs
                           else scan ord lo hi xs)
    cases inRange ord lo hi x.1 with
    | false => exact ih
    | true => exact .cons (fun y h => before y ((scan_mem ord lo hi xs y).mp h).1) ih

/-- Both directions return exactly the bounded bindings in strict key
order, ruling out duplicates even for distinct byte encodings of a key. -/
theorem range_correct {ord : KeyOrder} (m : Contents ord) (lo hi : Bound)
    (backward : Bool) :
    (∀ x, x ∈ range m lo hi backward ↔
        x ∈ m.entries ∧ inRange ord lo hi x.1 = true) ∧
      Ascending (if backward then ord.reverse else ord) (range m lo hi backward) := by
  cases backward with
  | false => exact ⟨scan_mem ord lo hi m.entries, m.sorted.scan_sorted lo hi⟩
  | true =>
    exact ⟨fun x => reverse_mem.trans (scan_mem ord lo hi m.entries x),
      (m.sorted.scan_sorted lo hi).reverse⟩

end Anneal.Redb

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Search
public import Anneal.InitLemmas
public import Anneal.MirWp.Scalars
public import Trusted.MirSemantics

@[expose] public section

namespace Anneal.Redb.BinarySearch

/-!
Both loops in redb c64caaa41b960e0daa5bb3e06e91f88387c39dda,
src/tree_store/btree_base.rs:565-592 and 1931-1951, compare the query
to the key at the midpoint. An equal separator routes to the child on
its left. Equality here means equivalence under the key order, including
when the two encodings differ.

The model starts from decoded pages and a lawful comparison. Establishing
these premises for a captured accessor and key implementation is a separate
obligation. Exhausted fuel and out-of-bounds reads return none.
-/

def readAt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => readAt xs i

private theorem read_mem {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : readAt xs i = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons y ys ih =>
    cases i with
    | zero =>
      have eq : y = x := Option.some.inj h
      subst x
      exact .head _
    | succ i => exact .tail _ (ih h)

private theorem read_exists {α : Type} {xs : List α} {i : Nat}
    (h : i < xs.length) : ∃ x, readAt xs i = some x := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero i h)
  | cons y ys ih =>
    cases i with
    | zero => exact ⟨y, rfl⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

inductive Sorted (ord : KeyOrder) : List Bytes → Prop where
  | nil : Sorted ord []
  | cons {k keys} (before : ∀ y, y ∈ keys → ord.lt k y = true)
      (tail : Sorted ord keys) : Sorted ord (k :: keys)

/-- Specification by a linear scan. The first key not less than the
query gives the insertion index, which can equal the page count. -/
def rank (ord : KeyOrder) (q : Bytes) : List Bytes → Nat × Bool
  | [] => (0, false)
  | k :: ks =>
    if ord.lt k q then
      let r := rank ord q ks
      (r.1 + 1, r.2)
    else (0, equivalent ord q k)

-- Reduce fully applied calls by reflexivity. Rewriting with the recursive
-- definitions directly generates function equalities requiring funext.
private theorem rank_cons (ord : KeyOrder) (q k : Bytes) (ks : List Bytes) :
    rank ord q (k :: ks) =
      (if ord.lt k q then
        let r := rank ord q ks
        (r.1 + 1, r.2)
      else (0, equivalent ord q k)) := rfl

private theorem rank_bounds (ord : KeyOrder) (q : Bytes) (ks : List Bytes) :
    (rank ord q ks).1 ≤ ks.length ∧
    ((rank ord q ks).2 = true → (rank ord q ks).1 < ks.length) := by
  induction ks with
  | nil => exact ⟨Nat.le_refl _, fun h => by cases h⟩
  | cons k ks ih =>
    rw [rank_cons]
    cases cmp : ord.lt k q with
    | false => exact ⟨Nat.zero_le _, fun _ => Nat.succ_pos _⟩
    | true => exact ⟨Nat.succ_le_succ ih.1, fun h => Nat.succ_lt_succ (ih.2 h)⟩

/-- A probe above the query can become the insertion index on a miss.
For a hit, setting the upper bound to that probe must exclude it. -/
private theorem probe {ord : KeyOrder} {ks : List Bytes} {i : Nat} {k : Bytes}
    (sorted : Sorted ord ks) (read : readAt ks i = some k) (q : Bytes) :
    let r := rank ord q ks
    (ord.lt q k = true → r.1 ≤ i ∧ (r.2 = true → r.1 < i)) ∧
    (equivalent ord q k = true → r = (i, true)) ∧
    (ord.lt k q = true → i < r.1) := by
  induction sorted generalizing i with
  | nil => cases read
  | @cons x xs before sorted ih =>
    dsimp only
    rw [rank_cons]
    cases i with
    | zero =>
      have eq : x = k := Option.some.inj read
      subst x
      unfold equivalent
      cases a : ord.lt k q with
      | true =>
        rw [ord.asymm k q a]
        exact ⟨(fun h => by cases h), (fun h => by cases h), fun _ => Nat.succ_pos _⟩
      | false =>
        cases ord.lt q k with
        | true =>
          exact ⟨fun _ => ⟨Nat.zero_le _, fun h => by cases h⟩,
            (fun h => by cases h), fun h => by cases h⟩
        | false => exact ⟨(fun h => by cases h), fun _ => rfl, fun h => by cases h⟩
    | succ i =>
      cases a : ord.lt x q with
      | false =>
        have less := ord.le_lt q x k a (before k (read_mem (i := i) read))
        unfold equivalent
        rw [less, ord.asymm q k less]
        exact ⟨fun _ => ⟨Nat.zero_le _, fun _ => Nat.succ_pos _⟩,
          (fun h => by cases h), fun h => by cases h⟩
      | true =>
        have tail := ih (i := i) read
        refine ⟨fun h => ⟨Nat.succ_le_succ (tail.1 h).1,
          fun hit => Nat.succ_lt_succ ((tail.1 h).2 hit)⟩, ?_,
          fun h => Nat.succ_lt_succ (tail.2.2 h)⟩
        intro h
        rw [tail.2.1 h]
        rfl

theorem midpoint_bounds {lo hi : Nat} (h : lo < hi) :
    lo ≤ Nat.div (lo + hi) 2 ∧ Nat.div (lo + hi) 2 < hi := by
  refine ⟨(Nat.le_div_iff_mul_le (by decide)).mpr ?_,
    (Nat.div_lt_iff_lt_mul (by decide)).mpr ?_⟩
  · rw [Nat.mul_two]
    exact Nat.add_le_add_left (Nat.le_of_lt h) _
  · rw [Nat.mul_two]
    exact Nat.add_lt_add_right h _

theorem half_bounds {lo hi n : Nat} (width : hi < lo + n * 2) :
    Nat.div (lo + hi) 2 < lo + n ∧ hi < Nat.div (lo + hi) 2 + 1 + n := by
  have left : Nat.div (lo + hi) 2 < lo + n := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    rw [Nat.mul_two, Nat.add_assoc, Nat.add_left_comm n lo n, ← Nat.mul_two]
    exact Nat.add_lt_add_left width _
  refine ⟨left, ?_⟩
  cases Nat.lt_or_ge hi (Nat.div (lo + hi) 2 + 1 + n) with
  | inl h => exact h
  | inr h =>
    have impossible : Nat.div (lo + hi) 2 + 1 ≤ Nat.div (lo + hi) 2 := by
      apply (Nat.le_div_iff_mul_le (by decide)).mpr
      rw [Nat.mul_two]
      apply Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_of_lt left) _)
      rw [Nat.add_left_comm]
      exact Nat.add_le_add_left h _
    exact False.elim (Nat.lt_irrefl _ impossible)

/-- Exact decision order of the two loops. A failed read or too little
fuel makes the computation partial, distinct from a successful miss. -/
def loop (ord : KeyOrder) (q : Bytes) (ks : List Bytes) :
    Nat → Nat → Nat → Option (Nat × Bool)
  | 0, lo, hi => if lo < hi then none else some (lo, false)
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := Nat.div (lo + hi) 2
      match readAt ks mid with
      | none => none
      | some k =>
        if ord.lt q k then loop ord q ks fuel lo mid
        else if ord.lt k q then loop ord q ks fuel (mid + 1) hi
        else some (mid, true)
    else some (lo, false)

private theorem loop_zero (ord : KeyOrder) (q : Bytes) (ks : List Bytes) (lo hi : Nat) :
    loop ord q ks 0 lo hi = (if lo < hi then none else some (lo, false)) := rfl

private theorem loop_succ (ord : KeyOrder) (q : Bytes) (ks : List Bytes)
    (fuel lo hi : Nat) :
    loop ord q ks (fuel + 1) lo hi =
      (if lo < hi then
        let mid := Nat.div (lo + hi) 2
        match readAt ks mid with
        | none => none
        | some k =>
          if ord.lt q k then loop ord q ks fuel lo mid
          else if ord.lt k q then loop ord q ks fuel (mid + 1) hi
          else some (mid, true)
      else some (lo, false)) := rfl

/-- The insertion point stays in the closed interval. On a hit the
upper bound is strict. Only the half-open interval can be probed. -/
structure Invariant (ks : List Bytes) (r : Nat × Bool) (lo hi : Nat) : Prop where
  lower : lo ≤ r.1
  upper : r.1 ≤ hi
  hit : r.2 = true → r.1 < hi
  valid : hi ≤ ks.length

private theorem finished {ks : List Bytes} {r : Nat × Bool} {lo hi : Nat}
    (inv : Invariant ks r lo hi) (done : hi ≤ lo) : (lo, false) = r := by
  have eq := Nat.le_antisymm inv.lower (Nat.le_trans inv.upper done)
  have miss : r.2 = false := by
    cases h : r.2 with
    | false => rfl
    | true => exact False.elim ((Nat.not_lt_of_le (Nat.le_trans done inv.lower)) (inv.hit h))
  rw [eq, ← miss]

theorem loop_correct {ord : KeyOrder} {ks : List Bytes} (sorted : Sorted ord ks)
    (q : Bytes) (fuel lo hi : Nat) (inv : Invariant ks (rank ord q ks) lo hi)
    (width : hi < lo + Nat.pow 2 fuel) :
    loop ord q ks fuel lo hi = some (rank ord q ks) := by
  induction fuel generalizing lo hi with
  | zero =>
    have done : hi ≤ lo := Nat.le_of_lt_succ width
    rw [loop_zero, ite_eq_right (Nat.not_lt_of_le done), finished inv done]
  | succ fuel ih =>
    rw [loop_succ]
    cases Nat.lt_or_ge lo hi with
    | inr done => rw [ite_eq_right (Nat.not_lt_of_le done), finished inv done]
    | inl running =>
      rw [ite_eq_left running]
      have bounds := midpoint_bounds running
      have power : Nat.pow 2 (fuel + 1) = Nat.pow 2 fuel * 2 := Nat.pow_succ 2 fuel
      rw [power] at width
      have halves := half_bounds width
      cases read_exists (Nat.lt_of_lt_of_le bounds.2 inv.valid) with
      | intro k read =>
        have step := probe sorted read q
        dsimp only
        rw [read]
        dsimp only
        cases a : ord.lt q k with
        | true =>
          exact ih _ _ ⟨inv.lower, (step.1 a).1, (step.1 a).2,
            Nat.le_trans (Nat.le_of_lt bounds.2) inv.valid⟩ halves.1
        | false =>
          cases b : ord.lt k q with
          | true =>
            exact ih _ _ ⟨step.2.2 b, inv.upper, inv.hit, inv.valid⟩ halves.2
          | false =>
            have equal : equivalent ord q k = true := by
              unfold equivalent
              rw [a, b]
              rfl
            rw [step.2.1 equal]
            rfl

/-- A page stores its count in a u16. Sixteen probes suffice even
for the maximum count, including a miss after its last key. -/
def position (ord : KeyOrder) (q : Bytes) (ks : List Bytes) :=
  loop ord q ks 16 0 ks.length

theorem position_correct {ord : KeyOrder} {ks : List Bytes}
    (sorted : Sorted ord ks) (count : ks.length ≤ 65535) (q : Bytes) :
    position ord q ks = some (rank ord q ks) := by
  have bounds := rank_bounds ord q ks
  exact loop_correct sorted q 16 0 ks.length
    ⟨Nat.zero_le _, bounds.1, bounds.2, Nat.le_refl _⟩ (Nat.lt_succ_of_le count)

def keys (xs : List Entry) := xs.map Prod.fst

private theorem keys_length (xs : List Entry) : (keys xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem keys_mem {ord : KeyOrder} {x : Entry} {xs : List Entry}
    (before : ∀ y, y ∈ xs → ord.lt x.1 y.1 = true) :
    ∀ y, y ∈ keys xs → ord.lt x.1 y = true := by
  induction xs with
  | nil =>
    intro y mem
    cases mem
  | cons e es ih =>
    intro y mem
    cases mem with
    | head => exact before e (.head _)
    | tail _ tail => exact ih (fun a h => before a (.tail e h)) y tail

theorem keys_sorted {ord : KeyOrder} {xs : List Entry} (sorted : Ascending ord xs) :
    Sorted ord (keys xs) := by
  induction sorted with
  | nil => exact .nil
  | cons before _ ih => exact .cons (keys_mem before) ih

def found (r : Nat × Bool) : Option Nat := if r.2 then some r.1 else none

def findKey (ord : KeyOrder) (q : Bytes) (xs : List Entry) : Option (Option Nat) :=
  (position ord q (keys xs)).map found

def valueAt (xs : List Entry) : Option Nat → Option (Option Bytes)
  | none => some none
  | some i => (readAt xs i).map (fun x => some x.2)

def leafLookup (ord : KeyOrder) (q : Bytes) (xs : List Entry) : Option (Option Bytes) :=
  (findKey ord q xs).bind (valueAt xs)

private theorem rank_lookup {ord : KeyOrder} {xs : List Entry}
    (sorted : Ascending ord xs) (q : Bytes) :
    valueAt xs (found (rank ord q (keys xs))) = some (lookup ord q xs) := by
  induction sorted with
  | nil => rfl
  | @cons x xs before sorted ih =>
    change valueAt (x :: xs) (found (rank ord q (x.1 :: keys xs))) =
      some (if equivalent ord q x.1 then some x.2 else lookup ord q xs)
    rw [rank_cons]
    cases a : ord.lt x.1 q with
    | true =>
      have miss : equivalent ord q x.1 = false := by
        unfold equivalent
        rw [a, ord.asymm _ _ a]
        rfl
      rw [miss]
      change valueAt (x :: xs)
          (if (rank ord q (keys xs)).2 then some ((rank ord q (keys xs)).1 + 1) else none) =
        some (lookup ord q xs)
      rw [← ih]
      unfold found
      cases (rank ord q (keys xs)).2 <;> rfl
    | false =>
      cases eq : equivalent ord q x.1 with
      | true => rfl
      | false =>
        have miss : lookup ord q xs = none := by
          apply lookup_miss
          intro y mem
          unfold equivalent
          rw [ord.le_lt q x.1 y.1 a (before y mem)]
          rfl
        rw [miss]
        rfl

/-- A hit yields a readable value at the returned index. A miss agrees
with absence in the ordered map. -/
theorem leaf_lookup_correct {fmt raw ord xs} (fits : LeafFits fmt raw xs)
    (sorted : Ascending ord xs) (q : Bytes) :
    leafLookup ord q xs = some (lookup ord q xs) := by
  have count : (keys xs).length ≤ 65535 := by
    rw [keys_length]
    exact fits.2.1
  unfold leafLookup findKey
  rw [position_correct (keys_sorted sorted) count q]
  exact rank_lookup sorted q

/-- A row certifies strictly increasing separators. Each separator bounds
at least one binding from above, even if that separator is a prefix and
does not occur as a leaf key. -/
structure RowShape (ord : KeyOrder) (ps : List PageNo) (ks : List Bytes)
    (xs : List Entry) : Prop where
  count : ps.length = ks.length + 1
  sorted : Sorted ord ks
  inhabited : ∃ x, x ∈ xs
  witness : ∀ k, k ∈ ks → ∃ x, x ∈ xs ∧ ord.lt k x.1 = false

theorem row_shape {fmt decode ord s h ps ks pages xs}
    (row : Row fmt decode ord s h ps ks pages xs) : RowShape ord ps ks xs := by
  induction row with
  | @leaf p raw xs _ _ fits _ =>
    refine ⟨rfl, .nil, ?_, fun k mem => by cases mem⟩
    cases xs with
    | nil => exact False.elim (fits.1 rfl)
    | cons x xs => exact ⟨x, .head _⟩
  | @join h p ps ks left right xs ys sep _ _ partition first rest =>
    have before : ∀ k, k ∈ ks → ord.lt sep k = true := by
      intro k mem
      cases rest.witness k mem with
      | intro y bound =>
        exact ord.lt_le sep y.1 k (partition.2 y bound.1) bound.2
    cases first.inhabited with
    | intro x hx =>
      refine ⟨congrArg Nat.succ rest.count, .cons before rest.sorted,
        ⟨x, List.mem_append_left _ hx⟩, ?_⟩
      intro k mem
      cases mem with
      | head => exact ⟨x, List.mem_append_left _ hx, partition.1 x hx⟩
      | tail _ m =>
        cases rest.witness k m with
        | intro y bound => exact ⟨y, List.mem_append_right _ bound.1, bound.2⟩
  | branch _ _ _ _ children =>
    exact ⟨rfl, .nil, children.inhabited, fun k mem => by cases mem⟩

/-- Every leaf has at least one binding. Each branch has at least two
children at a common height, even after a merge or a root contraction. -/
theorem row_entries {fmt decode ord s h ps ks pages xs}
    (row : Row fmt decode ord s h ps ks pages xs) :
    Nat.pow 2 h * ps.length ≤ xs.length := by
  induction row with
  | @leaf _ _ xs _ _ fits _ =>
    cases xs with
    | nil => exact False.elim (fits.1 rfl)
    | cons _ _ => exact Nat.succ_pos _
  | @join h _ _ _ _ _ xs _ _ _ _ _ first rest =>
    change Nat.pow 2 h * 1 ≤ xs.length at first
    rw [Nat.mul_one] at first
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, List.length_append]
    exact Nat.add_le_add first rest
  | @branch h _ _ ps ks _ xs _ _ fits children ih =>
    have two : 2 ≤ ps.length := by
      rw [(row_shape children).count]
      cases ks with
      | nil => exact False.elim (fits.1 rfl)
      | cons _ _ => exact Nat.succ_le_succ (Nat.succ_pos _)
    change Nat.pow 2 (h + 1) * 1 ≤ xs.length
    rw [Nat.mul_one]
    change Nat.pow 2 h * 2 ≤ xs.length
    exact Nat.le_trans (Nat.mul_le_mul_left _ two) ih

/-- A tree whose entry count fits the u64 header has at most 63 branch
levels above its leaves. The argument uses no physical page size bound. -/
theorem height_bound {fmt decode ord s h p pages xs}
    (row : Row fmt decode ord s h [p] [] pages xs)
    (fits : xs.length < 18446744073709551616) : h < 64 := by
  have size : Nat.pow 2 h * 1 ≤ xs.length := row_entries row
  rw [Nat.mul_one] at size
  cases Nat.lt_or_ge h 64 with
  | inl small => exact small
  | inr large =>
    have lower : Nat.pow 2 64 ≤ xs.length :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) large) size
    exact False.elim (Nat.not_lt_of_ge lower fits)

private theorem rank_route (ord : KeyOrder) (q : Bytes)
    (ps : List PageNo) (ks : List Bytes) (count : ps.length = ks.length + 1) :
    readAt ps (rank ord q ks).1 = route ord q ps ks := by
  induction ks generalizing ps with
  | nil =>
    cases ps with
    | nil => cases count
    | cons p ps =>
      cases ps with
      | nil => rfl
      | cons _ _ => cases count
  | cons k ks ih =>
    cases ps with
    | nil => cases count
    | cons p ps =>
      rw [rank_cons, route]
      cases ord.lt k q with
      | false => rfl
      | true => exact ih ps (Nat.succ.inj count)

/-- The index remains valid past the last separator because a branch
contains one more child than separators. -/
def childForKey (ord : KeyOrder) (q : Bytes) (ps : List PageNo) (ks : List Bytes) :
    Option (Nat × PageNo) :=
  (position ord q ks).bind (fun r => (readAt ps r.1).map (fun p => (r.1, p)))

theorem child_for_key_correct {fmt decode ord s h ps ks pages xs raw}
    (row : Row fmt decode ord s h ps ks pages xs)
    (fits : BranchFits fmt raw ks) (q : Bytes) :
    ∃ i p, childForKey ord q ps ks = some (i, p) ∧ i < ps.length ∧
      readAt ps i = some p ∧ route ord q ps ks = some p := by
  have shape := row_shape row
  have valid : (rank ord q ks).1 < ps.length := by
    rw [shape.count]
    exact Nat.lt_succ_of_le (rank_bounds ord q ks).1
  cases read_exists valid with
  | intro p read =>
    refine ⟨_, p, ?_, valid, read, Eq.trans (rank_route ord q ps ks shape.count).symm read⟩
    unfold childForKey
    rw [position_correct shape.sorted fits.2.1 q]
    change (readAt ps (rank ord q ks).1).map (fun p => ((rank ord q ks).1, p)) = _
    rw [read]
    rfl

/-- Lookup that actually probes the decoded pages by binary search. The
outer fuel counts page visits, independently of the 16 probes per page. -/
def traverse (decode : Decoder) (ord : KeyOrder) (s : Store) (q : Bytes) :
    Nat → PageNo → Option (Option Bytes)
  | 0, _ => none
  | fuel + 1, p =>
    match (s p).bind decode with
    | none => none
    | some (.leaf xs) => leafLookup ord q xs
    | some (.branch ps ks) =>
      match childForKey ord q ps ks with
      | none => none
      | some (_, child) => traverse decode ord s q fuel child

private theorem traverse_search {fmt decode ord s h ps ks pages xs}
    (row : Row fmt decode ord s h ps ks pages xs) (q : Bytes) :
    ∀ p, route ord q ps ks = some p → ∀ fuel,
      traverse decode ord s q fuel p = search decode ord s q fuel p := by
  induction row with
  | @leaf p raw xs live read fits sorted =>
    intro child path fuel
    have eq : p = child := Option.some.inj path
    subst child
    cases fuel with
    | zero => rfl
    | succ fuel =>
      simp only [traverse, search, live, Option.bind, read]
      exact leaf_lookup_correct fits sorted q
  | @join h p ps ks left right xs ys sep _ _ _ first rest =>
    intro child path fuel
    rw [route] at path
    cases cmp : ord.lt sep q with
    | false =>
      rw [cmp] at path
      exact first child path fuel
    | true =>
      rw [cmp] at path
      exact rest child path fuel
  | @branch h p raw ps ks pages xs live read fits children ih =>
    intro child path fuel
    have eq : p = child := Option.some.inj path
    subst child
    cases fuel with
    | zero => rfl
    | succ fuel =>
      cases child_for_key_correct children fits q with
      | intro i success =>
        cases success with
        | intro next witness =>
          simp only [traverse, search, live, Option.bind, read, witness.1, witness.2.2.2]
          exact ih next witness.2.2.2 fuel

def binaryGet (fmt : Layout) (ord : KeyOrder) (s : Store) (root : Option PageNo)
    (q : Bytes) (fuel : Nat) : Option (Option Bytes) :=
  match root with
  | none => some none
  | some p => traverse (decodePage fmt) ord s q fuel p

/-- On a well-formed snapshot, binary search at every level implements
ordered map lookup. One bound works simultaneously for all queries. -/
theorem binary_get_correct {fmt ord s root xs} (tree : ValidTree fmt ord s root xs) :
    ∃ height, ∀ q fuel, height < fuel →
      binaryGet fmt ord s root q fuel = some (lookup ord q xs) := by
  cases get_correct tree with
  | intro height correct =>
    refine ⟨height, ?_⟩
    intro q fuel enough
    rw [← correct q fuel enough]
    cases root with
    | none => rfl
    | some p =>
      cases tree with
      | intro h witness =>
        cases witness with
        | intro pages pair => exact traverse_search pair.2 q p rfl fuel

/-- Btree::get_helper uses 0..MAX_BTREE_DEPTH in btree.rs:1196, with
MAX_BTREE_DEPTH = 128 in btree_base.rs:76. This budget covers the leaf
visit as well as every branch. The length bound follows from header
agreement and the u64 bound in Mutation.Counted. -/
theorem binary_get_redb {fmt ord s root xs} (tree : ValidTree fmt ord s root xs)
    (fits : xs.length < 18446744073709551616) (q : Bytes) :
    binaryGet fmt ord s root q 128 = some (lookup ord q xs) := by
  cases root with
  | none =>
    change xs = [] at tree
    subst xs
    rfl
  | some p =>
    cases tree with
    | intro h witness =>
      cases witness with
      | intro pages pair =>
        have budget : h < 128 := Nat.lt_trans (height_bound pair.2 fits) (by decide)
        cases pair.2.search_correct q 128 budget with
        | intro child result =>
          have eq : p = child := Option.some.inj result.1
          subst child
          exact Eq.trans (traverse_search pair.2 q p rfl 128) result.2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

abbrev usize (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

private theorem bits {n : Nat} (h : n ≤ 65535) : (BitVec.ofNat 128 n).toNat = n :=
  bv_toNat_ofNat_of_lt (Nat.lt_of_le_of_lt h (by decide))

private theorem bounded {n : Nat} (h : n ≤ 65535) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus .isize := by
  rw [bits h]
  exact Nat.lt_of_le_of_lt h (by decide)

private theorem wf {n : Nat} (h : n ≤ 65535) :
    ScalarVal.wf ⟨.isize, false, BitVec.ofNat 128 n⟩ = true := by
  unfold ScalarVal.wf
  dsimp only
  rw [truncateBits_of_toNat_lt (bounded h)]
  exact beq_self_eq_true _

/-- The same midpoint as in the loop, through the core-operation
dispatcher with the x86_64 usize representation. -/
theorem exec_midpoint (m : MemoryState) {lo hi : Nat} (running : lo < hi)
    (count : hi ≤ 65535) :
    execCoreCallWithMemOutcome m (.numMidpoint .isize false)
      [(.int .isize false, usize lo), (.int .isize false, usize hi)]
      (.int .isize false) = .ok (usize (Nat.div (lo + hi) 2)) m := by
  have small := Nat.le_trans (Nat.le_of_lt running) count
  dsimp only [execCoreCallWithMemOutcome, execCoreContractOpOutcome,
    execCoreContractOpInfallible, usize]
  rw [wf small, wf count, bits small, bits count]
  rfl

/-- The MIR guard agrees with the loop guard on entry and on exit. -/
theorem exec_guard {ks r lo hi} (inv : Invariant ks r lo hi)
    (count : ks.length ≤ 65535) :
    evalBinOp .lt (usize lo) (usize hi) = .ok (.bool (decide (lo < hi))) := by
  have upper := Nat.le_trans inv.valid count
  have lower := Nat.le_trans inv.lower (Nat.le_trans inv.upper upper)
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.1,
    decodeScalar_unsigned_of_lt (bounded lower), decodeScalar_unsigned_of_lt (bounded upper),
    bits lower, bits upper]
  cases Nat.lt_or_ge lo hi with
  | inl h => rw [decide_eq_true h, decide_eq_true ((int_ofNat_lt_iff lo hi).mpr h)]
  | inr h =>
    rw [decide_eq_false (Nat.not_lt_of_le h),
      decide_eq_false (fun lt => Nat.not_lt_of_le h ((int_ofNat_lt_iff lo hi).mp lt))]

/-- The probe is always readable. Even on a miss beyond the last key
the increment on the greater arm cannot trigger the overflow assertion. -/
theorem exec_probe {ks r lo hi} (inv : Invariant ks r lo hi)
    (count : ks.length ≤ 65535) (running : lo < hi) (m : MemoryState) :
    let mid := Nat.div (lo + hi) 2
    execCoreCallWithMemOutcome m (.numMidpoint .isize false)
      [(.int .isize false, usize lo), (.int .isize false, usize hi)]
      (.int .isize false) = .ok (usize mid) m ∧
    (∃ k, readAt ks mid = some k) ∧
    evalBinOp .addWithOverflow (usize mid) (usize 1) =
      .ok (.tuple [usize (mid + 1), .bool false]) := by
  have hiBound := Nat.le_trans inv.valid count
  have inside := (midpoint_bounds running).2
  have small := Nat.le_trans (Nat.le_of_lt inside) hiBound
  have one : 1 ≤ 65535 := by decide
  have exactSum : Nat.div (lo + hi) 2 + 1 < intWidthModulus .isize :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt inside) hiBound) (by decide)
  refine ⟨exec_midpoint m running hiBound,
    read_exists (Nat.lt_of_lt_of_le inside inv.valid), ?_⟩
  rw [evalBinOp_addWithOverflow_unsigned_eq .isize (bounded small) (bounded one),
    bits small, bits one, nat_mod_eq_of_lt exactSum, decide_eq_false (Nat.not_le_of_lt exactSum)]

end Anneal.Redb.BinarySearch

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Tree
import Decode
import Lex
import Init.Data.List.Pairwise
import Init.Data.List.TakeDrop

/-!
# Search and ordered map operations on redb page witnesses

These proofs describe the algorithms over decoded keys and values.
Separate MIR proofs check the cursor constructors and u64 comparison.
The generic proofs require a total order with byte equality.
-/

namespace MapProof
open Spec Trusted.MirAst Trusted.MirSemantics

private theorem irrefl {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    (x : Bytes) : ¬ c.lt x x := by
  intro h
  have bad := (ord.less x x).mpr h
  rw [(ord.equal x x).mpr rfl] at bad
  cases bad

private theorem row_at {α : Type} {xs : List α} {i : Nat} {a : α}
    (atI : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => cases atI
  | cons x xs ih =>
    cases i with
    | zero => cases atI; exact .head _
    | succ i => exact .tail _ (ih (i := i) atI)

private theorem index_of {α : Type} {xs : List α} {x : α}
    (atX : x ∈ xs) : ∃ i : Nat, xs[i]? = some x := by
  induction xs with
  | nil => cases atX
  | cons a xs ih =>
    cases List.mem_cons.mp atX with
    | inl eq => cases eq; exact ⟨0, rfl⟩
    | inr mem =>
      let ⟨i, atI⟩ := ih mem
      exact ⟨i + 1, atI⟩

private theorem of_map {α β : Type} {f : α → β} {xs : List α} {y : β}
    (mem : y ∈ xs.map f) : ∃ x, x ∈ xs ∧ f x = y := by
  let ⟨i, atI⟩ := index_of mem
  rw [List.getElem?_map] at atI
  cases h : xs[i]? with
  | none => rw [h] at atI; cases atI
  | some x =>
    rw [h] at atI
    cases atI
    exact ⟨x, row_at h, rfl⟩

private theorem sorted_keys {c : Config} {xs : List Entry}
    (sorted : ordered c xs) : (xs.map Prod.fst).Pairwise c.lt := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    let ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    refine .cons ?_ (ih rest)
    intro y hy
    let ⟨e, he, eq⟩ := of_map hy
    rw [← eq]
    exact first e he

private theorem earlier_index {c : Config} {ks : List Bytes} {i j : Nat}
    {a b : Bytes} (sorted : ks.Pairwise c.lt)
    (left : ks[i]? = some a) (right : ks[j]? = some b)
    (lt : i < j) : c.lt a b := by
  induction ks generalizing i j with
  | nil => cases left
  | cons x xs ih =>
    let ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    cases j with
    | zero => exact False.elim (Nat.not_lt_zero _ lt)
    | succ j =>
      cases i with
      | zero =>
        cases left
        exact first b (row_at (xs := xs) (i := j) right)
      | succ i =>
        exact ih (i := i) (j := j) rest left right (Nat.lt_of_succ_lt_succ lt)

-- The arithmetic here is on natural numbers. The captured midpoint
-- contract uses the mathematical sum even when lo + hi exceeds usize.
theorem midpoint {lo hi : Nat} (lt : lo < hi) :
    lo ≤ Nat.div (lo + hi) 2 ∧ Nat.div (lo + hi) 2 < hi := by
  constructor
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_two]
    exact Nat.add_le_add_left (Nat.le_of_lt lt) _
  · apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
    rw [Nat.mul_two]
    exact Nat.add_lt_add_right lt _

private def Below (c : Config) (ks : List Bytes) (q : Bytes) (lo : Nat) :=
  ∀ j k, ks[j]? = some k → j < lo → c.lt k q

private def Above (c : Config) (ks : List Bytes) (q : Bytes) (hi : Nat) :=
  ∀ j k, ks[j]? = some k → hi ≤ j → c.lt q k

private theorem hit {c : Config} {ks : List Bytes} {q : Bytes}
    {i : Nat} (sorted : ks.Pairwise c.lt) (atKey : ks[i]? = some q) :
    Located c ks q i true := by
  let ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp atKey
  refine ⟨Nat.le_of_lt hi, ⟨fun _ => atKey, fun _ => rfl⟩,
    fun _ _ h lt => earlier_index sorted h atKey lt, ?_⟩
  intro j k he le
  cases Nat.eq_or_lt_of_le le with
  | inl eq =>
    subst eq
    rw [atKey] at he
    cases he
    exact .inl ⟨rfl, rfl⟩
  | inr lt => exact .inr (earlier_index sorted atKey he lt)

private theorem miss {c : Config} {cmp : Compare} {ks : List Bytes}
    {q : Bytes} {i : Nat} (ord : KeyOrder c cmp) (hi : i ≤ ks.length)
    (below : Below c ks q i) (above : Above c ks q i) :
    Located c ks q i false := by
  refine ⟨hi, ⟨?_, ?_⟩, below, fun j k he le => .inr (above j k he le)⟩
  · intro h
    cases h
  · intro same
    exact False.elim (irrefl ord q (above i q same (Nat.le_refl _)))

-- Everything before lo is smaller and everything from hi on is greater.
-- The remaining interval shrinks strictly, so this result rules out both
-- failure cases of search, including exhaustion of fuel.
theorem search_ok {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    (q : Bytes) {ks : List Bytes} (sorted : ks.Pairwise c.lt)
    (fuel lo hi : Nat) (space : hi - lo < fuel)
    (range : lo ≤ hi) (limit : hi ≤ ks.length)
    (below : Below c ks q lo) (above : Above c ks q hi) :
    ∃ i found, search cmp q ks fuel lo hi = some (i, found) ∧
      Located c ks q i found := by
  induction fuel generalizing lo hi with
  | zero => exact False.elim (Nat.not_lt_zero _ space)
  | succ fuel ih =>
    rw [search]
    cases Nat.eq_or_lt_of_le range with
    | inl eq =>
      subst eq
      rw [ite_eq_right (Nat.lt_irrefl _)]
      exact ⟨_, false, rfl, miss ord limit below above⟩
    | inr lt =>
      let m := Nat.div (lo + hi) 2
      let ⟨low, high⟩ := midpoint lt
      have key : ∃ k, ks[m]? = some k :=
        ⟨_, List.getElem?_eq_some_iff.mpr
          ⟨Nat.lt_of_lt_of_le high limit, rfl⟩⟩
      let ⟨k, hk⟩ := key
      rw [ite_eq_left lt]
      dsimp only
      rw [hk]
      dsimp only
      cases he : cmp q k with
      | less =>
        have shrink := Nat.sub_lt_sub_right low high
        refine ih lo m (Nat.lt_of_lt_of_le shrink (Nat.le_of_lt_succ space))
          low (Nat.le_trans (Nat.le_of_lt high) limit) below ?_
        have l := (ord.less q k).mp he
        intro j x hx bound
        cases Nat.eq_or_lt_of_le bound with
        | inl eq =>
          subst j
          rw [hk] at hx
          cases hx
          exact l
        | inr h => exact ord.trans _ _ _ l (earlier_index sorted hk hx h)
      | equal =>
        have same := (ord.equal q k).mp he
        rw [← same] at hk
        exact ⟨m, true, rfl, hit sorted hk⟩
      | greater =>
        have shrink : hi - (m + 1) < hi - lo :=
          Nat.sub_lt_sub_left lt (Nat.lt_succ_of_le low)
        refine ih (m + 1) hi
          (Nat.lt_of_lt_of_le shrink (Nat.le_of_lt_succ space))
          high limit ?_ above
        have r := (ord.greater q k).mp he
        intro j x hx bound
        cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ bound) with
        | inl eq =>
          subst j
          rw [hk] at hx
          cases hx
          exact r
        | inr h => exact ord.trans _ _ _ (earlier_index sorted hx hk h) r

theorem position_ok {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    (q : Bytes) {ks : List Bytes} (sorted : ks.Pairwise c.lt) :
    ∃ i found, position cmp q ks = some (i, found) ∧
      Located c ks q i found := by
  refine search_ok ord q sorted (ks.length + 1) 0 ks.length
    (Nat.lt_succ_self _) (Nat.zero_le _) (Nat.le_refl _) ?_ ?_
  · exact fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)
  · intro j k hj outside
    let ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hj
    exact False.elim (Nat.not_lt_of_ge outside bound)

private theorem row_of_lookup {q v : Bytes} {xs : List Entry}
    (h : lookup q xs = some v) : (q, v) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons e es ih =>
    cases e with
    | mk k value =>
      rw [lookup] at h
      by_cases eq : q = k
      · rw [ite_eq_left eq] at h
        cases eq
        cases h
        exact .head _
      · rw [ite_eq_right eq] at h
        exact .tail _ (ih h)

private theorem lookup_of_row {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) {q v : Bytes} {xs : List Entry}
    (sorted : ordered c xs) (row : (q, v) ∈ xs) : lookup q xs = some v := by
  induction xs with
  | nil => cases row
  | cons e es ih =>
    cases e with
    | mk k value =>
      rw [lookup]
      let ⟨first, rest⟩ := List.pairwise_cons.mp sorted
      cases List.mem_cons.mp row with
      | inl eq =>
        cases eq
        exact ite_eq_left rfl
      | inr tail =>
        have lt : c.lt k q := first _ tail
        have ne : q ≠ k := fun eq => irrefl ord q (eq ▸ lt)
        rw [ite_eq_right ne]
        exact ih rest tail

private theorem lookup_miss {xs : List Entry} {q : Bytes}
    (noneHere : ∀ v, (q, v) ∈ xs → False) : lookup q xs = none := by
  cases h : lookup q xs with
  | none => rfl
  | some v => exact False.elim (noneHere v (row_of_lookup h))

private theorem find {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    {t : View} (sorted : ordered c t.rows) : FindLaw c cmp t := by
  intro q
  refine ⟨fun v => ⟨row_of_lookup, lookup_of_row ord sorted⟩, ?_⟩
  have sk : (t.rows.map Prod.fst).Pairwise c.lt :=
    sorted_keys sorted
  let ⟨i, flag, eq, loc⟩ := position_ok ord q sk
  refine ⟨i, flag, eq, loc, ?_⟩
  cases flag with
  | true =>
    have actual := loc.2.1.mp rfl
    rw [List.getElem?_map] at actual
    cases he : t.rows[i]? with
    | none => rw [he] at actual; cases actual
    | some e =>
      cases e with
      | mk k v =>
        rw [he] at actual
        change some k = some q at actual
        cases actual
        exact lookup_of_row ord sorted (row_at he)
  | false =>
    apply lookup_miss
    intro v hv
    let ⟨j, atJ⟩ := index_of hv
    have hj : (t.rows.map Prod.fst)[j]? = some q := by
      rw [List.getElem?_map, atJ]
      rfl
    cases Nat.lt_or_ge j i with
    | inl lt => exact irrefl ord q (loc.2.2.1 _ _ hj lt)
    | inr ge =>
      cases loc.2.2.2 _ _ hj ge with
      | inl e =>
        have same := e.2
        subst j
        cases loc.2.1.mpr hj
      | inr lt => exact irrefl ord q lt

/-! ## Routing a query by the ordered separators -/

private theorem lower_witness {c : Config} {vs : List View} {ks : List Bytes}
    (part : Partition c vs ks) (nonempty : live vs) :
    ∀ k, k ∈ ks → ∃ e, e ∈ contents vs ∧ (e.1 = k ∨ c.lt e.1 k) := by
  induction part with
  | last _ => intro k hk; cases hk
  | @next v vs pivot ks small _ _ ih =>
    intro k hk
    rw [Tree.contents_cons]
    cases List.mem_cons.mp hk with
    | inl eq =>
      subst eq
      let ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (nonempty v (.head _))
      exact ⟨e, List.mem_append.mpr (.inl he), small e he⟩
    | inr tail =>
      let ⟨e, he, bound⟩ := ih (fun w h => nonempty w (.tail _ h)) k tail
      exact ⟨e, List.mem_append.mpr (.inr he), bound⟩

private theorem sorted_separators {c : Config} {vs : List View}
    {ks : List Bytes}
    (tr : Spec.Transitive c) (part : Partition c vs ks) (ne : live vs) :
    ks.Pairwise c.lt := by
  induction part with
  | last _ => exact .nil
  | @next v vs k ks _ large rest ih =>
    have ok : live vs := fun x h => ne x (.tail v h)
    refine .cons ?_ (ih ok)
    intro b hb
    let ⟨e, he, l⟩ := lower_witness rest ok b hb
    cases l with
    | inl eq => rw [← eq]; exact large e he
    | inr lt => exact tr _ _ _ (large e he) lt

private theorem lookup_append (q : Bytes) (l r : List Entry) :
    lookup q (l ++ r) = (match lookup q l with
      | none => lookup q r
      | some v => some v) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | mk k v =>
      rw [List.cons_append, lookup, lookup]
      by_cases he : q = k
      · rw [ite_eq_left he, ite_eq_left he]
      · rw [ite_eq_right he, ite_eq_right he, ih]

private theorem next_index {c : Config} {ks : List Bytes} {q k : Bytes}
    {i : Nat} {found : Bool} (loc : Located c (k :: ks) q (i + 1) found) :
    Located c ks q i found :=
  ⟨Nat.le_of_succ_le_succ loc.1, loc.2.1,
    fun j x h lt => loc.2.2.1 (j + 1) x h (Nat.succ_lt_succ lt),
    fun j x h le => (loc.2.2.2 (j + 1) x h (Nat.succ_le_succ le)).imp
      (fun z => ⟨z.1, Nat.succ.inj z.2⟩) (fun z => z)⟩

private theorem choose {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    {vs : List View} {ks : List Bytes} (part : Partition c vs ks)
    {q : Bytes} {i : Nat} {found : Bool} (loc : Located c ks q i found) :
    ∃ v, vs[i]? = some v ∧ lookup q (contents vs) = v.get q := by
  induction part generalizing i with
  | last v =>
    have e : i = 0 := Nat.eq_zero_of_le_zero loc.1
    subst i
    rw [Tree.contents_one]
    exact ⟨v, rfl, rfl⟩
  | @next v vs k ks left right _ ih =>
    rw [Tree.contents_cons, lookup_append]
    cases i with
    | zero =>
      refine ⟨v, rfl, ?_⟩
      have skip : lookup q (contents vs) = none := by
        apply lookup_miss
        intro y hy
        have lt : c.lt k q := right (q, y) hy
        cases loc.2.2.2 0 k rfl (Nat.le_refl _) with
        | inl eq => exact irrefl ord q (eq.1 ▸ lt)
        | inr h => exact irrefl ord q (ord.trans _ _ _ h lt)
      rw [skip]
      unfold View.get
      cases lookup q v.rows <;> rfl
    | succ i =>
      let ⟨w, atW, recurse⟩ := ih (next_index loc)
      refine ⟨w, atW, ?_⟩
      have skip : lookup q v.rows = none := by
        apply lookup_miss
        intro y hy
        have lt := loc.2.2.1 0 k rfl (Nat.succ_pos _)
        cases left (q, y) hy with
        | inl he =>
          change q = k at he
          subst k
          exact irrefl ord q lt
        | inr h => exact irrefl ord q (ord.trans _ _ _ h lt)
      rw [skip]
      exact recurse

theorem route {c : Config} {cmp : Compare} (ord : KeyOrder c cmp) :
    RouteLaw c cmp := by
  intro vs ks part ne q
  let ⟨i, flag, atI, loc⟩ :=
    position_ok ord q (sorted_separators ord.trans part ne)
  let ⟨v, atV, same⟩ := choose ord part loc
  exact ⟨i, flag, v, atI, atV, same⟩

private def Closed (xs : List Entry) (p : Entry → Bool) : Prop :=
  xs.Pairwise (fun a b => p b = true → p a = true)

/-! ## Forward and reverse scans between cursor gaps -/

private theorem none_pass {xs : List Entry} {p : Entry → Bool}
    (failed : ∀ x, x ∈ xs → ¬ p x = true) : xs.filter p = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons_of_neg (failed x (.head _))]
    exact ih fun y hy => failed y (.tail _ hy)

private theorem all_pass {xs : List Entry} {p : Entry → Bool}
    (yes : ∀ x, x ∈ xs → p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons_of_pos (yes x (.head _))]
    exact congrArg (List.cons x) (ih fun y hy => yes y (.tail _ hy))

private theorem prefix_take {xs : List Entry} {p : Entry → Bool}
    (closed : Closed xs p) : xs.takeWhile p = xs.filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let ⟨front, tail⟩ := List.pairwise_cons.mp closed
    by_cases hx : p x = true
    · rw [List.takeWhile_cons_of_pos hx, List.filter_cons_of_pos hx, ih tail]
    · rw [List.takeWhile_cons_of_neg hx, List.filter_cons_of_neg hx]
      exact (none_pass (p := p) (xs := xs)
        (fun y hy yes => hx (front y hy yes))).symm

private theorem prefix_drop {xs : List Entry} {p : Entry → Bool}
    (closed : Closed xs p) :
    xs.dropWhile p = xs.filter (fun x => !p x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let ⟨front, tail⟩ := List.pairwise_cons.mp closed
    by_cases hx : p x = true
    · have neg : ¬ (!p x) = true := by rw [hx]; intro h; cases h
      rw [List.dropWhile_cons_of_pos hx,
        List.filter_cons_of_neg (p := fun y => !p y) neg, ih tail]
    · rw [List.dropWhile_cons_of_neg hx]
      symm
      apply all_pass
      intro y hy
      have notY : ¬ p y = true := by
        cases List.mem_cons.mp hy with
        | inl he => cases he; exact hx
        | inr ht => exact fun yes => hx (front y ht yes)
      change (!p y) = true
      cases he : p y with
      | true => exact False.elim (notY he)
      | false => rfl

private theorem closed_last {xs : List Entry} {p : Entry → Bool}
    {x : Entry} (closed : Closed xs p)
    (last : ∀ y, y ∈ xs → p x = true → p y = true) :
    Closed (xs ++ [x]) p := by
  induction xs with
  | nil => exact .cons (fun _ h => by cases h) .nil
  | cons y ys ih =>
    let ⟨first, rest⟩ := List.pairwise_cons.mp closed
    refine .cons ?_ (ih rest (fun z hz => last z (.tail _ hz)))
    intro z hz
    cases List.mem_append.mp hz with
    | inl h => exact first z h
    | inr h =>
      cases h with
      | head => exact last y (.head _)
      | tail _ ht => cases ht

-- Reversing the list exchanges prefixes and suffixes, even when the
-- bounds cross or one of their keys does not occur.
private theorem suffix_closed {xs : List Entry} {p : Entry → Bool}
    (closed : Closed xs p) : Closed xs.reverse (fun x => !p x) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    let ⟨first, rest⟩ := List.pairwise_cons.mp closed
    rw [List.reverse_cons]
    refine closed_last (ih rest) ?_
    intro y hy hx
    change (!p y) = true
    change (!p x) = true at hx
    cases he : p y with
    | false => rfl
    | true =>
      rw [first y (List.mem_reverse.mp hy) he] at hx
      cases hx

private theorem segment {xs : List Entry} {p q : Entry → Bool}
    (left : Closed xs p) (right : Closed xs q) :
    (xs.dropWhile p).takeWhile q =
      xs.filter (fun x => q x && !p x) := by
  rw [prefix_drop left, prefix_take (List.Pairwise.filter _ right)]
  exact List.filter_filter

private theorem earlier_before {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) (e : Entry) (k : Bytes) :
    earlier cmp e (.before k) = true ↔ c.lt e.1 k := by
  rw [← ord.less]
  dsimp only [earlier]
  cases cmp e.1 k <;> simp

private theorem earlier_after {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) (e : Entry) (k : Bytes) :
    earlier cmp e (.afterKey k) = true ↔ e.1 = k ∨ c.lt e.1 k := by
  rw [← ord.equal, ← ord.less]
  dsimp only [earlier]
  cases cmp e.1 k <;> simp

private theorem cut_closed {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) {xs : List Entry}
    (sorted : ordered c xs) (g : Gap Bytes) :
    Closed xs (fun x => earlier cmp x g) := by
  refine List.Pairwise.imp ?_ sorted
  intro a b lt hb
  cases g with
  | start => cases hb
  | past => rfl
  | before k =>
    exact (earlier_before ord a k).mpr
      (ord.trans _ _ _ lt ((earlier_before ord b k).mp hb))
  | afterKey k =>
    apply (earlier_after ord a k).mpr
    right
    cases (earlier_after ord b k).mp hb with
    | inl eq => rw [← eq]; exact lt
    | inr h => exact ord.trans _ _ _ lt h

private theorem lower_iff {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) (e : Entry) (a : Endpoint Bytes) :
    (!earlier cmp e (lower a)) = true ↔ matchesLower c e.1 a := by
  cases a with
  | unbounded => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | included k =>
    dsimp only [matchesLower, lower, earlier]
    rw [eq_comm (a := k), ← ord.equal, ← ord.greater]
    cases cmp e.1 k <;> simp
  | excluded k =>
    dsimp only [matchesLower, lower, earlier]
    rw [← ord.greater]
    cases cmp e.1 k <;> simp

private theorem upper_iff {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) (e : Entry) (b : Endpoint Bytes) :
    earlier cmp e (upper b) = true ↔ matchesUpper c e.1 b := by
  cases b with
  | unbounded => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | included k => exact earlier_after ord e k
  | excluded k => exact earlier_before ord e k

private theorem scan {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) {t : View} (sorted : ordered c t.rows) :
    ScanLaw c cmp t := by
  intro a b
  have lo := cut_closed ord sorted (lower a)
  have hi := cut_closed ord sorted (upper b)
  have f := find ord sorted
  dsimp only [forward, backward]
  rw [segment lo hi, segment (suffix_closed hi) (suffix_closed lo)]
  refine ⟨List.Pairwise.filter _ sorted, ?_, ?_⟩
  · rw [List.filter_reverse]
    apply congrArg List.reverse
    apply List.filter_congr
    intro e _
    rw [Bool.not_not, Bool.and_comm]
  · intro k v
    rw [List.mem_filter, (f k).1 v, Bool.and_eq_true,
      upper_iff ord, lower_iff ord]
    exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

/-! ## Point updates on the ordered sequence -/

private theorem front_edit {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) {xs : List Entry} {k : Bytes}
    (small : ∀ e, e ∈ xs → c.lt k e.1) (sorted : ordered c xs)
    (value : Option Bytes) :
    ordered c (changeValue k value xs) ∧
    ∀ q, lookup q (changeValue k value xs) =
      if q = k then value else lookup q xs := by
  cases value with
  | some v => exact ⟨.cons small sorted, fun _ => rfl⟩
  | none =>
    refine ⟨sorted, ?_⟩
    intro q
    by_cases eq : q = k
    · rw [ite_eq_left eq]
      subst q
      exact lookup_miss (fun v hv => irrefl ord k (small (k, v) hv))
    · exact (ite_eq_right eq).symm

private theorem ordered_edit {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) {xs : List Entry} (sorted : ordered c xs)
    (k : Bytes) (value : Option Bytes) :
    ordered c (edit cmp k value xs) ∧
    ∀ q, lookup q (edit cmp k value xs) =
      if q = k then value else lookup q xs := by
  induction xs with
  | nil => exact front_edit ord (fun _ h => by cases h) sorted value
  | cons e es ih =>
    cases e with
    | mk x y =>
      let ⟨front, tail⟩ := List.pairwise_cons.mp sorted
      rw [edit]
      cases h : cmp k x with
      | less =>
        have small := (ord.less k x).mp h
        refine front_edit ord ?_ sorted value
        intro a ha
        cases List.mem_cons.mp ha with
        | inl eq => cases eq; exact small
        | inr mem => exact ord.trans _ _ _ small (front a mem)
      | equal =>
        have same := (ord.equal k x).mp h
        subst x
        let ⟨s, changes⟩ := front_edit ord (k := k) front tail value
        refine ⟨s, ?_⟩
        intro q
        rw [changes, lookup]
        by_cases eq : q = k
        · rw [ite_eq_left eq, ite_eq_left eq]
        · rw [ite_eq_right eq, ite_eq_right eq, ite_eq_right eq]
      | greater =>
        have big := (ord.greater k x).mp h
        let ⟨s, changes⟩ := ih tail
        refine ⟨.cons ?_ s, ?_⟩
        · intro a ha
          by_cases eq : a.1 = k
          · change c.lt x a.1
            rw [eq]
            exact big
          · have got := lookup_of_row ord (q := a.1) (v := a.2) s ha
            rw [changes, ite_eq_right eq] at got
            exact front a (row_of_lookup got)
        · intro q
          rw [lookup, changes, lookup]
          by_cases eq : q = x
          · subst q
            have ne : x ≠ k := by
              intro he
              subst k
              exact irrefl ord x big
            rw [ite_eq_left rfl, ite_eq_right ne, ite_eq_left rfl]
          · rw [ite_eq_right eq, ite_eq_right eq]

theorem map_laws : MapLaws := by
  intro c cmp ord
  refine ⟨route ord, ?_⟩
  intro s h t ht
  have sorted := (Tree.tree_laws c s h t ht).2.1 ord.trans
  exact ⟨find ord sorted, scan ord sorted, ordered_edit ord sorted⟩

/-! ## Linking cursor results to borrowed keys -/

theorem lower_at {cm : CallerMemory} {arg : Endpoint Val}
    {k : Endpoint Bytes} (h : EndpointAt cm arg k) :
    GapAt cm (lower arg) (lower k) := by
  cases h with
  | included h => exact .before h
  | excluded h => exact .afterKey h
  | unbounded => exact .start

theorem upper_at {cm : CallerMemory} {arg : Endpoint Val}
    {k : Endpoint Bytes} (h : EndpointAt cm arg k) :
    GapAt cm (upper arg) (upper k) := by
  cases h with
  | included h => exact .afterKey h
  | excluded h => exact .before h
  | unbounded => exact .past

theorem cursor {p : Program} {i : Nat} {name : String}
    {f : Endpoint Val → Gap Val} {model : Endpoint Bytes → Gap Bytes}
    (spec : Specifies p i name (endpoint f))
    (decode : ∀ {cm x k}, EndpointAt cm x k → GapAt cm (f x) (model k)) :
    CursorLaw p i model := by
  intro b q arg x key body valid args bound encoded
  let ⟨b', hb, _, result⟩ := spec
  rw [hb] at body
  cases body
  let ⟨out, ho, exactOut⟩ := result q valid
  unfold endpoint at ho
  rw [args] at ho
  dsimp only at ho
  rw [bound] at ho
  cases ho
  exact ⟨f x, exactOut, decode encoded⟩

/-! ## Relocation without changing rows -/

private theorem child_member {vs : List View} {x : View} {q : Page}
    (child : x ∈ vs) (page : q ∈ x.pages) :
    q ∈ vs.flatMap View.pages := by
  induction vs with
  | nil => cases child
  | cons a vs ih =>
    rw [List.flatMap_cons, List.mem_append]
    cases List.mem_cons.mp child with
    | inl eq => cases eq; exact .inl page
    | inr mem => exact .inr (ih mem)

private theorem move_rows (f : Page → Page) (vs : List View) :
    contents (vs.map (relocate f)) = contents vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, Tree.contents_cons, Tree.contents_cons, ih]
    rfl

private theorem move_roots (f : Page → Page) (vs : List View) :
    (vs.map (relocate f)).map View.root = (vs.map View.root).map f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, ih]
    rfl

private theorem move_pages (f : Page → Page) (vs : List View) :
    (vs.map (relocate f)).flatMap View.pages =
      (vs.flatMap View.pages).map f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons,
      List.map_append, ih]
    rfl

private theorem move_partition {c : Config} {vs : List View} {ks : List Bytes}
    (f : Page → Page) (part : Partition c vs ks) :
    Partition c (vs.map (relocate f)) ks := by
  induction part with
  | last v => exact .last _
  | next left right _ ih =>
    refine .next left ?_ ih
    rw [move_rows]
    exact right

private theorem subset_move {s next : Store} {f : Page → Page}
    {as bs : List Page} (moves : Moved s next f as)
    (sub : ∀ x, x ∈ bs → x ∈ as) : Moved s next f bs := by
  intro x hx
  let ⟨valid, size, apart, copy⟩ := moves x (sub x hx)
  exact ⟨valid, size, fun y hy => apart y (sub y hy), copy⟩

private theorem move_separate {s next : Store} {f : Page → Page}
    {ps : List Page} (moves : Moved s next f ps)
    (apart : ps.Pairwise separate) :
    (ps.map f).Pairwise separate := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    let ⟨first, rest⟩ := List.pairwise_cons.mp apart
    refine .cons ?_ (ih (subset_move moves fun _ hy => .tail _ hy) rest)
    intro y hy
    let ⟨x, hx, eq⟩ := of_map hy
    rw [← eq]
    exact (moves p (.head _)).2.2.1 x (.tail _ hx) (first x hx)

private theorem move_tree {c : Config} {s next : Store} {f : Page → Page}
    {h : Nat} {t : View} (tree : WellFormedTree c s h t)
    (moves : Moved s next f t.pages) :
    WellFormedTree c next h (relocate f t) := by
  induction h generalizing t with
  | zero =>
    let ⟨empty, ne, n, sorted, keys, vals, pad, mem⟩ := tree
    let ⟨valid, size, _, copy⟩ := moves _ (.head _)
    let ⟨_, positive, tail, eq, room, fits⟩ := mem
    have bytes : next (f t.root) = some (image c pad t.rows ++ tail) :=
      copy _ eq
    refine ⟨?_, ne, n, sorted, keys, vals, pad, valid, positive, tail,
      bytes, ?_, fits⟩
    · change t.below.map f = []
      rw [empty]
      rfl
    · dsimp only [relocate]
      rw [size]
      exact room
  | succ h ih =>
    let ⟨vs, ks, raw, branch, part, rows, below, apart, kids⟩ := tree
    let ⟨valid, size, _, copy⟩ := moves _ (.head _)
    let ⟨used, wrote⟩ :=
      Decode.copied_branch branch (Decode.roots kids) valid size copy
    refine ⟨vs.map (relocate f), ks, used, ?_, move_partition f part,
      rows.trans (move_rows f vs).symm, ?_, move_separate moves apart, ?_⟩
    · rw [move_roots]
      exact wrote
    · change t.below.map f = _
      rw [below, move_pages]
    · intro v hv
      let ⟨x, hx, eq⟩ := of_map hv
      rw [← eq]
      refine ih (kids x hx) (subset_move moves ?_)
      intro q hq
      unfold View.pages
      rw [below]
      exact .tail _ (child_member hx hq)

theorem relocation : Relocation := by
  intro c s next move h t tree moves
  exact ⟨move_tree tree moves, fun _ => rfl⟩
/-! ## Editing a leaf and reassembling the search path -/

private theorem splice_eq {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    {xs : List Entry} {q : Bytes} {i : Nat} {hit : Bool}
    (loc : Located c (xs.map Prod.fst) q i hit) (value : Option Bytes) :
    splice q value xs i hit = edit cmp q value xs := by
  induction xs generalizing i with
  | nil =>
    have e := Nat.eq_zero_of_le_zero loc.1
    subst i
    cases hit <;> rfl
  | cons x xs ih =>
    rw [List.map_cons] at loc
    cases i with
    | zero =>
      rw [edit]
      cases hit with
      | true =>
        have same := loc.2.1.mp rfl
        change some x.1 = some q at same
        rw [(ord.equal q x.1).mpr (Option.some.inj same).symm]
        rfl
      | false =>
        cases loc.2.2.2 0 x.1 rfl (Nat.le_refl _) with
        | inl eq =>
          have h : (x.1 :: xs.map Prod.fst)[0]? = some q :=
            congrArg some eq.1
          cases loc.2.1.mpr h
        | inr less =>
          rw [(ord.less _ _).mpr less]
          rfl
    | succ i =>
      have smaller := loc.2.2.1 0 x.1 rfl (Nat.succ_pos _)
      rw [edit, (ord.greater _ _).mpr smaller]
      have recEq := ih (next_index loc)
      cases hit <;> exact congrArg (List.cons x) recEq

private theorem change_append (q : Bytes) (value : Option Bytes)
    (xs ys : List Entry) :
    changeValue q value (xs ++ ys) = changeValue q value xs ++ ys := by
  cases value <;> rfl

-- When all entries on one side of a split are beyond the key, editing
-- can stop in the other side, even on a miss at its last gap.
private theorem edit_before {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) {q : Bytes} {ys : List Entry}
    (before : ∀ e, e ∈ ys → c.lt q e.1) (value : Option Bytes)
    (xs : List Entry) :
    edit cmp q value (xs ++ ys) = edit cmp q value xs ++ ys := by
  induction xs with
  | nil =>
    rw [List.nil_append, edit, ← change_append, List.nil_append]
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [edit, (ord.less _ _).mpr (before y (.head _))]
  | cons x xs ih =>
    rw [List.cons_append, edit, edit]
    cases cmp q x.1 with
    | less => exact change_append q value (x :: xs) ys
    | equal => exact change_append q value xs ys
    | greater => exact congrArg (List.cons x) ih

private theorem edit_after {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) {q : Bytes} {xs : List Entry}
    (after : ∀ e, e ∈ xs → c.lt e.1 q) (value : Option Bytes)
    (ys : List Entry) :
    edit cmp q value (xs ++ ys) = xs ++ edit cmp q value ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, edit, (ord.greater _ _).mpr (after x (.head _))]
    exact congrArg (List.cons x) (ih fun y hy => after y (.tail _ hy))

private theorem plug_eq {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    {vs : List View} {ks : List Bytes} {q : Bytes} {i : Nat} {hit : Bool}
    {child : View} (part : Partition c vs ks) (loc : Located c ks q i hit)
    (atChild : vs[i]? = some child) (value : Option Bytes) :
    plug vs i (edit cmp q value child.rows) =
      edit cmp q value (contents vs) := by
  induction part generalizing i with
  | last v =>
    have eq : i = 0 := Nat.eq_zero_of_le_zero loc.1
    subst i
    cases atChild
    rw [Tree.contents_one, plug, show contents [] = [] from rfl,
      List.append_nil]
  | @next v vs k ks left right _ ih =>
    rw [Tree.contents_cons]
    cases i with
    | zero =>
      cases atChild
      rw [plug]
      symm
      refine edit_before ord ?_ value _
      intro e he
      have lt := right e he
      cases loc.2.2.2 0 k rfl (Nat.le_refl _) with
      | inl eq => rw [← eq.1]; exact lt
      | inr h => exact ord.trans _ _ _ h lt
    | succ i =>
      have lt := loc.2.2.1 0 k rfl (Nat.succ_pos _)
      rw [plug, ih (next_index loc) atChild]
      symm
      refine edit_after ord ?_ value _
      intro e he
      cases left e he with
      | inl eq => rw [eq]; exact lt
      | inr h => exact ord.trans _ _ _ h lt

private theorem living {c : Config} {s : Store} {h : Nat} {vs : List View}
    (kids : subtrees c s h vs) : live vs :=
  fun v hv => (Tree.tree_laws c s h v (kids v hv)).1

-- A well-formed tree always has a reachable leaf for the chosen key.
-- Each binary search must succeed, even at the rightmost gap.
private theorem reaches {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    {s : Store} {h : Nat} {v : View} (tree : WellFormedTree c s h v)
    (q : Bytes) (value : Option Bytes) :
    ∃ path prior ys, Walk c s cmp q value h v path prior ys := by
  induction h generalizing v with
  | zero =>
    let ⟨_, data⟩ := tree
    let ⟨_, _, found, _⟩ := position_ok ord q (sorted_keys data.2.2.1)
    exact ⟨_, _, _, .terminal data found⟩
  | succ h ih =>
    let ⟨vs, ks, raw, data, part, rows, below, _, kids⟩ := tree
    let ⟨i, hit, child, found, slot, _⟩ := route ord vs ks part (living kids) q
    let ⟨path, prior, ys, down⟩ := ih (kids child (row_at slot))
    exact ⟨_, _, _, .descend data part rows below kids found slot down⟩

private theorem walked {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    {s : Store} {h : Nat} {v : View} {q : Bytes} {value : Option Bytes}
    {path : List Page} {prior : Option Bytes} {ys : List Entry}
    (w : Walk c s cmp q value h v path prior ys) :
    path.length = h + 1 ∧ (∀ p, p ∈ path → p ∈ v.pages) ∧
    prior = v.get q ∧ ys = edit cmp q value v.rows := by
  induction w with
  | @terminal v i hit data found =>
    let ⟨j, flag, got, loc, read⟩ := (find ord (t := v) data.2.2.1 q).2
    rw [found] at got
    cases got
    refine ⟨rfl, ?_, read.symm, splice_eq ord loc value⟩
    intro p hp
    cases List.eq_of_mem_singleton hp
    exact .head _
  | @descend h v vs ks raw i hit child path prior ys
      _ part rows below kids found slot _ ih =>
    let ⟨length, reached, answer, update⟩ := ih
    let ⟨j, flag, got, loc⟩ := position_ok ord q
      (sorted_separators ord.trans part (living kids))
    rw [found] at got
    cases got
    let ⟨x, atX, eq⟩ := choose ord part loc
    rw [slot] at atX
    cases atX
    rw [List.length_cons, length, update]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro p hp
      cases List.mem_cons.mp hp with
      | inl e => cases e; exact .head _
      | inr ht =>
        unfold View.pages
        rw [below]
        exact .tail _ (child_member (row_at slot) (reached p ht))
    · rw [answer, ← eq, ← rows]
      rfl
    · rw [rows]
      exact plug_eq ord part loc slot value

theorem walk_law : WalkLaw := by
  intro c cmp ord s h v tree q value
  refine ⟨reaches ord tree q value, ?_⟩
  intro path prior ys w
  let ⟨length, reached, answer, update⟩ := walked ord w
  rw [update]
  exact ⟨length, reached, answer,
    ordered_edit ord ((Tree.tree_laws c s h v tree).2.1 ord.trans) q value⟩

theorem mutation_law : MutationLaw := by
  intro c cmp ord s h v tree q value path prior ys walk next level root writes
  let ⟨_, _, answer, asc, updated⟩ :=
    (walk_law c cmp ord s h v tree q value).2 path prior ys walk
  let ⟨rows, valid⟩ :=
    Tree.packing_law.2.2 c ord.trans s next level ys _ writes asc
  refine ⟨answer, ?_⟩
  cases root with
  | none =>
    change [] = ys at rows
    refine ⟨rows.symm, ?_⟩
    intro x
    rw [← updated x, ← rows]
    rfl
  | some t =>
    have same : t.rows = ys := (Tree.contents_one t).symm.trans rows
    refine ⟨⟨valid t (.head _), same⟩, ?_⟩
    intro x
    change lookup x t.rows = _
    rw [same]
    exact updated x

/-! ## Lookup and scanning from the root page number -/

private theorem path_read {c : Config} {s : Store} {cmp : Compare}
    {q : Bytes} {v : Option Bytes} {h : Nat} {t : View} {path : List Page}
    {prior : Option Bytes} {ys : List Entry}
    (walk : Walk c s cmp q v h t path prior ys) :
    seek c s cmp q (h + 1) t.root = some (path, prior) := by
  induction walk with
  | terminal data atKey =>
    rw [seek, Decode.leaf data]
    dsimp only
    rw [atKey]
  | descend data _ _ _ children atKey atChild _ ih =>
    rw [seek, Decode.branch data (Decode.roots children)]
    dsimp only
    rw [atKey]
    dsimp only
    rw [List.getElem?_map, atChild, Option.map_some]
    dsimp only
    rw [ih]
    rfl

private theorem read_key {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    {s : Store} {h : Nat} {t : View} (tree : WellFormedTree c s h t)
    (q : Bytes) :
    readKey c s cmp (h + 1) (some t.root) q = some (t.get q) := by
  let ⟨⟨path, prior, ys, found⟩, all⟩ := walk_law _ _ ord _ _ _ tree q none
  have answer := (all path prior ys found).2.2.1
  dsimp only [readKey]
  rw [path_read found, answer]
  rfl

theorem access_law : AccessLaw := by
  intro c cmp ord s h t tree get
  have hit := read_key ord tree
  refine ⟨hit, ?_, ?_, ?_⟩
  · intro a b
    let ⟨asc, rev, members⟩ := ((map_laws _ _ ord).2 _ _ _ tree).2.1 a b
    have root := (Decode.law.2.2 c s h t tree).1 (h + 1)
    rw [ite_eq_left (Nat.lt_succ_self _)] at root
    refine ⟨forward cmp (lower a) (upper b) t.rows, ?_, ?_, asc, ?_⟩
    · unfold readRange
      rw [root]
      rfl
    · unfold readRange
      rw [root]
      exact congrArg some rev
    · intro k v
      have he : get k = some (t.get k) := hit k
      rw [he, Option.some.injEq]
      exact members _ _
  · intro next move moved q
    let ⟨valid, agrees⟩ := relocation _ _ _ _ _ _ tree moved
    exact (read_key ord valid q).trans
      ((congrArg some (agrees q)).trans (hit q).symm)
  · intro q value path prior ys walk
    refine ⟨path_read walk, ?_⟩
    intro next level root writes x
    let ⟨_, good, update⟩ := mutation_law _ _ ord _ _ _ tree q value path
      prior ys walk next level root writes
    have correct :
        readKey c next cmp (level + 1) (root.map View.root) x =
          some (root.bind (fun u => u.get x)) := by
      cases root with
      | none => rfl
      | some u => exact read_key ord good.1 x
    have hx : get x = some (t.get x) := hit x
    rw [correct, update, hx]
    by_cases same : x = q
    · rw [ite_eq_left same, ite_eq_left same]
    · rw [ite_eq_right same, ite_eq_right same]

/-! ## Constructing separators for a rebuilt branch -/

-- Prove the local comparisons needed by check_tree directly from the
-- ordering of the new rows. This works for a whole run of children,
-- including the new left and right halves after a split.
private theorem across {c : Config} {xs ys : List Entry} {x y : Entry}
    (sorted : ordered c (xs ++ ys)) (left : x ∈ xs) (right : y ∈ ys) :
    c.lt x.1 y.1 := by
  induction xs with
  | nil => cases left
  | cons a xs ih =>
    let ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    cases List.mem_cons.mp left with
    | inl h => cases h; exact first y (List.mem_append.mpr (.inr right))
    | inr h => exact ih rest h

private theorem make {c : Config} {pick : Separator} (ok : Separates c pick)
    {vs : List View} (ne : vs ≠ []) (all : live vs)
    (asc : ordered c (contents vs)) :
    ∃ ks, separators pick vs = some ks ∧ ks.length + 1 = vs.length ∧
      Endpoints c vs ks := by
  induction vs with
  | nil => exact False.elim (ne rfl)
  | cons v vs ih =>
    have left := all v (.head _)
    cases vs with
    | nil =>
      let ⟨e, es, rows⟩ := List.exists_cons_of_ne_nil left
      refine ⟨[], ?_, rfl, .last v⟩
      rw [separators, rows]
      rfl
    | cons w vs =>
      rw [Tree.contents_cons] at asc
      have rest : live (w :: vs) := fun t ht => all t (.tail _ ht)
      let ⟨ks, made, count, tail⟩ := ih (by intro h; cases h) rest
        (List.Pairwise.sublist (List.sublist_append_right _ _) asc)
      let ⟨b, bs, rows⟩ := List.exists_cons_of_ne_nil (rest w (.head _))
      let a := v.rows.getLast left
      have last : v.rows.getLast? = some a := List.getLast?_eq_some_getLast left
      have first : w.rows.head? = some b := by rw [rows]; rfl
      have there : b ∈ contents (w :: vs) := by
        rw [Tree.contents_cons, rows]
        exact .head _
      let ⟨lo, hi, _⟩ := ok a.1 b.1
        (across asc (List.mem_of_getLast? last) there)
      refine ⟨pick a.1 b.1 :: ks, ?_, congrArg Nat.succ count,
        .next ⟨a, last, lo⟩ ⟨b, first, hi⟩ tail⟩
      rw [separators, last, first, made]

theorem separator_law : SeparatorLaw := by
  refine ⟨ByteKeys.separates, fun _ _ _ h =>
    ⟨.inl rfl, h, Nat.le_refl _, fun _ => rfl⟩, ?_⟩
  intro c cmp ord pick ok old next h xs vs run sorted count
  have ne : vs ≠ [] := by
    intro empty
    subst vs
    cases count
  let ⟨rows, kids⟩ :=
    Tree.packing_law.2.2 c ord.trans old next h xs vs run sorted
  have asc : ordered c (contents vs) := by rw [rows]; exact sorted
  let ⟨ks, made, len, bounds⟩ := make ok ne (living kids) asc
  refine ⟨ks, made, len,
    (Tree.endpoint_law c ord.trans next h vs ks kids).mp bounds, ?_⟩
  intro p bytes
  have wrote : Rebuild c old next (h + 1) xs [assemble p vs] :=
    .promote run bounds bytes
  have tree := (Tree.packing_law.2.2 c ord.trans old next _ _ _ wrote
    sorted).2 _ (.head _)
  refine ⟨tree, ?_⟩
  intro q
  rw [← rows]
  exact (access_law c cmp ord next _ _ tree).1 q

/-! ## Empty roots and the count after an edit -/

private theorem edit_count {c : Config} {cmp : Compare} (ord : KeyOrder c cmp)
    {xs : List Entry} (asc : ordered c xs) (k : Bytes) (v : Option Bytes) :
    (edit cmp k v xs).length + (lookup k xs).toList.length =
      xs.length + v.toList.length := by
  induction xs with
  | nil => cases v <;> rfl
  | cons e es ih =>
    cases e with
    | mk x y =>
      let ⟨first, rest⟩ := List.pairwise_cons.mp asc
      rw [edit]
      cases h : cmp k x with
      | less =>
        have lt := (ord.less k x).mp h
        have miss : lookup k ((x, y) :: es) = none := by
          apply lookup_miss
          intro a mem
          cases List.mem_cons.mp mem with
          | inl eq => cases eq; exact irrefl ord _ lt
          | inr ha => exact irrefl ord _ (ord.trans _ _ _ lt (first _ ha))
        rw [miss]
        cases v <;> rfl
      | equal =>
        have eq := (ord.equal k x).mp h
        rw [lookup, ite_eq_left eq]
        cases v <;> rfl
      | greater =>
        have ne : k ≠ x := by
          intro eq
          cases eq
          exact irrefl ord _ ((ord.greater _ _).mp h)
        rw [lookup, ite_eq_right ne]
        dsimp only [List.length_cons]
        rw [Nat.succ_add, ih rest, Nat.succ_add]

theorem root_law : RootLaw := by
  intro c cmp ord s
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro next p k v placed
    let t : View := ⟨p, [], [(k, v)]⟩
    have run : Rebuild c s next 0 t.rows [t] := by
      refine .leaves (.write [(k, v)] (by change 1 ≤ 131070; decide)) ?_
      intro u mem
      cases List.eq_of_mem_singleton mem
      exact ⟨rfl, placed⟩
    have asc : ordered c t.rows := .cons (fun _ mem => by cases mem) .nil
    have valid := (Tree.packing_law.2.2 c ord.trans s next 0 _ _ run asc).2
      t (.head _)
    exact ⟨run, valid, read_key ord valid⟩
  · intro h t tree q value path prior ys walk next level root writes
    let ⟨_, _, old, changed⟩ := walked ord walk
    have asc := (Tree.tree_laws c s h t tree).2.1 ord.trans
    have new := (walk_law c cmp ord s h t tree q value).2 path prior ys walk
    have rows :=
      (Tree.packing_law.2.2 c ord.trans s next level _ _ writes new.2.2.2.1).1
    rw [rows, changed, old]
    exact edit_count ord asc q value

namespace Sample
open Tree

-- The scan tests use both missing keys and shared byte prefixes.
private def rows : List Entry :=
  [([], [0]), ([0], [1]), ([0, 255], [2]), ([128], [3]), ([255], [4])]

theorem prefix_position :
    position compareBytes [0, 1] (rows.map Prod.fst) = some (2, false) := rfl

theorem last_position :
    position compareBytes [255, 1] (rows.map Prod.fst) = some (5, false) := rfl

theorem between :
    forward compareBytes (lower (.excluded [0])) (upper (.included [128]))
      rows = [([0, 255], [2]), ([128], [3])] := rfl

theorem reverse_between :
    backward compareBytes (lower (.excluded [0])) (upper (.included [128]))
      rows = [([128], [3]), ([0, 255], [2])] := rfl

theorem reverse_all :
    backward compareBytes (lower .unbounded) (upper .unbounded) rows =
      rows.reverse := rfl

theorem exclude_both :
    forward compareBytes (lower (.excluded [0])) (upper (.excluded [0]))
      rows = [] := rfl

theorem cross :
    backward compareBytes (lower (.included [128])) (upper (.included []))
      rows = [] := rfl

theorem no_equal :
    forward compareBytes (lower (.included [1])) (upper (.included [1]))
      rows = [] := rfl

theorem singleton_hit :
    forward compareBytes (lower (.included [128])) (upper (.included [128]))
      rows = [([128], [3])] := rfl

theorem insert_more :
    edit compareBytes [1] (some [7]) [([0], []), ([2], [])] =
      [([0], []), ([1], [7]), ([2], [])] := rfl

theorem overwrite :
    edit compareBytes [1] (some [8]) [([0], []), ([1], [])] =
      [([0], []), ([1], [8])] := rfl

theorem delete :
    edit compareBytes [1] none [([0], []), ([1], []), ([2], [])] =
      [([0], []), ([2], [])] := rfl

theorem missing :
    edit compareBytes [1] none rows = rows := rfl

theorem across_slot :
    plug [Tree.Sample.left, Tree.Sample.right] 1 [([4], [6]), ([5], [87])] =
      [([2], [91]), ([4], [6]), ([5], [87])] := rfl

-- The root separator [3] does not occur in either leaf. Equality
-- sends the query left, where it misses. A larger key goes right.
theorem at_separator :
    let c := byteKeys Tree.Sample.cfg
    let get := fun q => seek c Tree.Sample.data compareBytes q 2
      (Tree.Sample.page 0)
    get [3] = some ([Tree.Sample.page 0, Tree.Sample.page 1], none) ∧
    get [5] = some ([Tree.Sample.page 0, Tree.Sample.page 2], some [87]) :=
  ⟨rfl, rfl⟩

-- Move all three pages to the next region. The new root contains
-- different checksums and the region bit in both child numbers.
namespace Transfer
open Tree.Sample

private def move (p : Page) : Page := { p with region := p.region + 1 }

private def destination (p : Page) : Option Bytes :=
  if p.region = 1 then
    if p.index = 0 then
      some ([2, 0, 1, 0] ++ zeros 4 ++ List.replicate 32 7 ++
        [1, 0, 16] ++ zeros 5 ++ [2, 0, 16] ++ zeros 5 ++
        [61, 0, 0, 0, 3] ++ zeros 3)
    else data p
  else none

private theorem moved : Moved data destination move root.pages := by
  intro p hp
  have apart : ∀ q, q ∈ root.pages → separate p q →
      separate (move p) (move q) := by
    intro q _ sep
    cases sep with
    | inl h => exact Or.inl (fun eq => h (Nat.succ.inj eq))
    | inr h => exact Or.inr h
  refine ⟨?_, rfl, apart, ?_⟩
  · have ok : ∀ i, i < 1048576 → (move (page i)).valid :=
      fun i hi => ⟨(show 1 < 1048576 by decide), (valid i hi).2⟩
    cases List.mem_cons.mp hp with
    | inl eq => cases eq; exact ok _ (by decide)
    | inr h =>
      cases List.mem_cons.mp h with
      | inl eq => cases eq; exact ok _ (by decide)
      | inr hh => cases List.eq_of_mem_singleton hh; exact ok _ (by decide)
  · intro bs h
    cases List.mem_cons.mp hp with
    | inl e =>
      cases e
      cases h
      exact ⟨List.replicate 32 7, rfl, rfl⟩
    | inr h' =>
      cases List.mem_cons.mp h' with
      | inl e => cases e; cases h; rfl
      | inr h'' => cases List.eq_of_mem_singleton h''; cases h; rfl

theorem transferred :
    WellFormedTree cfg destination 1 (relocate move root) ∧
    seek (byteKeys cfg) destination compareBytes [5] 2 (move root.root) =
      some ([move root.root, move (page 2)], some [87]) :=
  ⟨(relocation _ _ _ _ _ _ good moved).1, rfl⟩

theorem reject_stale_children : ¬ Moved data data move root.pages := by
  intro stale
  have decoded := Decode.reconstruct (relocation _ _ _ _ _ _ good stale).1 2
  have first := congrArg (fun v => v.map (fun t =>
    t.below.head?.map Page.region)) decoded
  change some (some 0) = some (some 1) at first
  cases first

end Transfer

-- Removing the last key writes no page. Every lookup on the resulting
-- empty tree must miss.
theorem remove_last :
    ∀ x, (none : Option View).bind (fun t => t.get x) =
      if x = [2] then none else Tree.Sample.left.get x := by
  let c := byteKeys Tree.Sample.cfg
  have tree : WellFormedTree c Tree.Sample.data 0 Tree.Sample.left := by
    let ⟨atLeaf, ne, count, _, layout⟩ := Tree.Sample.leaves.1
    exact ⟨atLeaf, ne, count, .cons (fun _ h => by cases h) .nil, layout⟩
  have walk : Walk c Tree.Sample.data compareBytes [2] none 0 Tree.Sample.left
      [Tree.Sample.page 1] (some [91]) [] :=
    .terminal (i := 0) (hit := true) tree.2 rfl
  have writes : Rebuild c Tree.Sample.data (fun _ => none) 0 [] [] :=
    .leaves (.write [] (by decide)) (fun _ h => by cases h)
  exact (mutation_law c compareBytes (ByteKeys.byte_law.1 _) _ _ _ tree
    _ _ _ _ _ walk _ 0 none writes).2.2

end Sample

end MapProof

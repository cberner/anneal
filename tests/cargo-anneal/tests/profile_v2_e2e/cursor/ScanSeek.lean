-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanRoute

namespace Scan
open Spec

variable {w : World} {c : Config} {cmp : Compare} {s : Store}
variable {l r xs : List Entry} {g : Gap Bytes} {k : Bytes}

private theorem below (ord : KeyOrder c cmp)
    (key : g = .before k ∨ g = .afterKey k) {e : Entry} (lt : c.lt e.1 k) :
    earlier cmp e g = true := by
  cases key with
  | inl eq => rw [eq, earlier, (ord.less _ _).mpr lt]
  | inr eq => rw [eq, earlier, (ord.less _ _).mpr lt]

private theorem above (ord : KeyOrder c cmp)
    (key : g = .before k ∨ g = .afterKey k) {e : Entry} (lt : c.lt k e.1) :
    earlier cmp e g = false := by
  cases key with
  | inl eq => rw [eq, earlier, (ord.greater _ _).mpr lt]
  | inr eq => rw [eq, earlier, (ord.greater _ _).mpr lt]

theorem cut_start (cmp : Compare) (xs : List Entry) : Cut cmp .start [] xs :=
  ⟨fun _ h => (by cases h), fun _ _ => rfl⟩

theorem cut_past (cmp : Compare) (xs : List Entry) : Cut cmp .past xs [] :=
  ⟨fun _ _ => rfl, fun _ h => (by cases h)⟩

theorem Cut.unique {l' r' : List Entry} (x : Cut cmp g l r)
    (y : Cut cmp g l' r') (rows : l ++ r = l' ++ r') :
    l = l' ∧ r = r' := by
  have eq : r = r' := by
    have same := congrArg (List.dropWhile (fun e => earlier cmp e g)) rows
    rw [dropPrefix x.1, dropPrefix y.1] at same
    have keep : ∀ zs : List Entry, (∀ e, e ∈ zs → earlier cmp e g = false) →
        zs.dropWhile (fun e => earlier cmp e g) = zs := by
      intro zs ok
      cases zs with
      | nil => rfl
      | cons z zs => simp only [List.dropWhile_cons, ok z (.head _), Bool.false_eq_true,
          ↓reduceIte]
    rw [keep _ x.2, keep _ y.2] at same
    exact same
  rw [eq] at rows
  exact ⟨List.append_inj_left' rows rfl, eq⟩

private theorem cut_keys (i : Nat) (bound : i ≤ xs.length)
    (before : ∀ j e, xs[j]? = some e → j < i → earlier cmp e g = true)
    (after : ∀ j e, xs[j]? = some e → i ≤ j → earlier cmp e g = false) :
    ∃ l r, xs = l ++ r ∧ l.length = i ∧ Cut cmp g l r := by
  refine ⟨xs.take i, xs.drop i, (List.take_append_drop _ _).symm,
    List.length_take_of_le bound, ?_, ?_⟩
  · intro e he
    let ⟨j, hj⟩ := getIndex he
    rw [List.getElem?_take] at hj
    cases Nat.lt_or_ge j i with
    | inl lt => rw [ite_eq_left lt] at hj; exact before j _ hj lt
    | inr le => rw [ite_eq_right (Nat.not_lt_of_ge le)] at hj; cases hj
  · intro e he
    let ⟨j, hj⟩ := getIndex he
    rw [List.getElem?_drop] at hj
    exact after _ e hj (Nat.le_add_right i _)

private theorem key_at {i : Nat} {e : Entry} (he : xs[i]? = some e) :
    (xs.map Prod.fst)[i]? = some e.1 := by
  rw [List.getElem?_map, he]
  rfl

private theorem after_bound {i : Nat} {hit : Bool}
    (loc : Located c (xs.map Prod.fst) k i hit) : offset i hit ≤ xs.length := by
  have hi : i ≤ xs.length := by rw [← List.length_map (f := Prod.fst)]; exact loc.1
  cases hit with
  | false => exact hi
  | true =>
    let ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp (loc.2.1.mp rfl)
    rw [List.length_map] at lt
    exact lt

private theorem cut_leaf (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    {page : Bytes} (fields : Fields.LeafFields w.cfg page xs)
    (sorted : ordered w.cfg xs) (g : Gap Bytes) :
    ∃ l r, xs = l ++ r ∧ Cut w.cmp g l r ∧ LeafSlot w page xs g l.length := by
  cases g with
  | start => exact ⟨[], xs, rfl, cut_start _ _, .first⟩
  | past => exact ⟨xs, [], (List.append_nil _).symm, cut_past _ _, .last⟩
  | before k =>
    let ⟨i, hit, loc, result, probe⟩ := route.1 page xs fields sorted k
    have hi := loc.1
    rw [List.length_map] at hi
    have key : Gap.before k = .before k ∨ Gap.before k = .afterKey k := .inl rfl
    have left := fun j e he lt =>
      below ord key (e := e) (loc.2.2.1 j _ (key_at (xs := xs) he) lt)
    have right : ∀ j e, xs[j]? = some e → i ≤ j →
        earlier w.cmp e (.before k) = false := by
      intro j e he le
      cases loc.2.2.2 j _ (key_at he) le with
      | inl eq => rw [earlier, (ord.equal _ _).mpr eq.1]
      | inr lt => exact above ord key lt
    let ⟨l, r, rows, len, cut⟩ := cut_keys i hi left right
    refine ⟨l, r, rows, cut, ?_⟩
    rw [len]
    exact .before probe result
  | afterKey k =>
    let ⟨i, hit, loc, result, probe⟩ := route.1 page xs fields sorted k
    have hi := after_bound loc
    have key : Gap.afterKey k = .before k ∨ Gap.afterKey k = .afterKey k := .inr rfl
    have left : ∀ j e, xs[j]? = some e → j < offset i hit →
        earlier w.cmp e (.afterKey k) = true := by
      intro j e he lt
      cases Nat.lt_or_ge j i with
      | inl small => exact below ord key (loc.2.2.1 j _ (key_at he) small)
      | inr big =>
        cases hit with
        | false => exact False.elim (Nat.not_lt_of_ge big lt)
        | true =>
          have eq : j = i := Nat.le_antisymm (Nat.le_of_lt_succ lt) big
          subst j
          have same := Option.some.inj ((key_at he).symm.trans (loc.2.1.mp rfl))
          rw [earlier, (ord.equal _ _).mpr same]
    have right : ∀ j e, xs[j]? = some e → offset i hit ≤ j →
        earlier w.cmp e (.afterKey k) = false := by
      intro j e he le
      have big : i ≤ j := Nat.le_trans (by cases hit <;> simp [offset]) le
      cases loc.2.2.2 j _ (key_at he) big with
      | inr lt => exact above ord key lt
      | inl eq =>
        have atJ := key_at he
        rw [eq.1, ← eq.2] at atJ
        rw [loc.2.1.mpr atJ] at le
        rw [eq.2] at le
        exact False.elim (Nat.lt_irrefl j le)
    let ⟨l, r, rows, len, cut⟩ := cut_keys _ hi left right
    refine ⟨l, r, rows, cut, ?_⟩
    rw [len]
    exact .after probe result hi

variable {vs a b : List View} {ks : List Bytes} {u t : View} {h : Nat}

-- Only the selected subtree can straddle the requested gap. Equality
-- with a separator stays on the left for both Before and After.
private theorem around (ord : KeyOrder c cmp)
    (key : g = .before k ∨ g = .afterKey k)
    (part : Partition c (a ++ u :: b) ks)
    {hit : Bool} (loc : Located c ks k a.length hit) :
    Cut cmp g (contents a) (contents b) := by
  induction a generalizing ks with
  | nil =>
    cases part with
    | last => exact ⟨fun _ h => (by cases h), fun _ h => by cases h⟩
    | @next _ _ fence _ _ right _ =>
      refine ⟨fun _ h => (by cases h), ?_⟩
      intro e he
      apply above ord key
      cases loc.2.2.2 0 fence rfl (Nat.le_refl _) with
      | inl same => rw [← same.1]; exact right e he
      | inr lt => exact ord.trans _ _ _ lt (right e he)
  | cons v a ih =>
    rw [List.cons_append] at part
    generalize eq : a ++ u :: b = vs at part
    cases part with
    | last =>
      have nonempty := List.mem_append_right a (List.Mem.head (a := u) b)
      rw [eq] at nonempty
      cases nonempty
    | @next _ vs fence fs cap _ part =>
      subst vs
      have less := loc.2.2.1 0 fence rfl (Nat.succ_pos _)
      have next : Located c fs k a.length hit :=
        ⟨Nat.le_of_succ_le_succ loc.1, loc.2.1,
          fun j x atJ lt => loc.2.2.1 (j + 1) x atJ (Nat.succ_lt_succ lt),
          fun j x atJ le => (loc.2.2.2 (j + 1) x atJ (Nat.succ_le_succ le)).imp
            (fun eq => ⟨eq.1, Nat.succ.inj eq.2⟩) (fun lt => lt)⟩
      have outside := ih part next
      rw [Tree.contents_cons]
      refine ⟨?_, outside.2⟩
      intro e he
      cases List.mem_append.mp he with
      | inr tail => exact outside.1 _ tail
      | inl first =>
        apply below ord key
        cases cap e first with
        | inl same => rw [same]; exact less
        | inr lt => exact ord.trans _ _ _ lt less

private theorem cut_branch (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (level : Level w.cfg w.store h t vs ks) {page used : Bytes}
    (fields : Fields.BranchFields w.cfg page used (vs.map View.root) ks)
    (g : Gap Bytes) :
    ∃ a u b, vs = a ++ u :: b ∧ Cut w.cmp g (contents a) (contents b) ∧
      ChildSlot w t.root page ks u.root g a.length := by
  have count := fields.count
  rw [List.length_map] at count
  cases g with
  | start =>
    cases vs with
    | nil => cases count
    | cons v rest => exact ⟨[], v, rest, rfl, cut_start _ _, .first⟩
  | past =>
    have lt : ks.length < vs.length := count.symm ▸ Nat.lt_succ_self _
    let ⟨a, b, eq, len⟩ := split_child (List.getElem?_eq_getElem lt)
    have last : b = [] := by
      rw [eq, List.length_append, List.length_cons, len] at count
      exact List.eq_nil_of_length_eq_zero
        (Nat.succ.inj (Nat.add_left_cancel count))
    subst b
    refine ⟨a, vs[ks.length], [], eq, cut_past _ _, ?_⟩
    rw [len]
    exact .last
  | before k =>
    let ⟨i, hit, v, slot, loc, result, probe⟩ :=
      route.2 t.root page vs ks used fields level.split level.valid k
    let ⟨a, b, eq, len⟩ := split_child slot
    subst vs
    subst i
    exact ⟨a, v, b, rfl, around ord (.inl rfl) level.split loc, .before probe result⟩
  | afterKey k =>
    let ⟨i, hit, v, slot, loc, result, probe⟩ :=
      route.2 t.root page vs ks used fields level.split level.valid k
    let ⟨a, b, eq, len⟩ := split_child slot
    subst vs
    subst i
    exact ⟨a, v, b, rfl, around ord (.inr rfl) level.split loc, .after probe result⟩

theorem Cut.join {l' r' : List Entry} (outer : Cut cmp g l r)
    (inner : Cut cmp g l' r') : Cut cmp g (l ++ l') (r' ++ r) :=
  ⟨fun e he => (List.mem_append.mp he).elim (outer.1 e) (inner.1 e),
    fun e he => (List.mem_append.mp he).elim (inner.2 e) (outer.2 e)⟩

theorem AtGap.rows {x : Focus} (path : AtGap c s h t x l r) :
    t.rows = l ++ r := by
  induction path with
  | here _ rows => exact rows
  | via level _ ih =>
    rw [level.rows, Tree.contents_append, Tree.contents_cons, ih]
    simp only [List.append_assoc]

theorem seek (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (tree : WellFormedTree w.cfg w.store h t) (g : Gap Bytes) :
    ∃ l r x, Cut w.cmp g l r ∧ AtGap w.cfg w.store h t x l r ∧ Down w g t.root x := by
  induction h generalizing t with
  | zero =>
    have data : Spec.leaf w.cfg w.store t.root t.rows := tree.2
    let ⟨page, load, fields⟩ := Fields.leaf_fields data
    let ⟨l, r, rows, cut, slot⟩ := cut_leaf ord route fields data.2.2.1 g
    exact ⟨l, r, _, cut, .here data rows, .tip load fields slot⟩
  | succ h ih =>
    let ⟨vs, ks, used, data, part, rows, belowPages, disjoint, children⟩ := tree
    have level : Level w.cfg w.store h t vs ks :=
      ⟨⟨used, data⟩, part, rows, belowPages, disjoint, children⟩
    let ⟨page, bytes, load, fields⟩ := level.images
    let ⟨a, u, b, eq, outside, slot⟩ := cut_branch ord route level fields g
    subst vs
    have atU := at_child a b u
    let ⟨left, right, x, cut, path, down⟩ :=
      ih (children u (List.mem_of_getElem? atU))
    let ⟨next, child⟩ := child_bytes fields atU
    exact ⟨_, _, _, outside.join cut, .via level path, .step load fields slot next child down⟩

theorem seek_cut (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (tree : WellFormedTree w.cfg w.store h t) (rows : t.rows = l ++ r)
    (cut : Cut w.cmp g l r) :
    ∃ x, AtGap w.cfg w.store h t x l r ∧ Down w g t.root x := by
  let ⟨_, _, x, other, path, down⟩ := seek ord route tree g
  let ⟨left, right⟩ := cut.unique other (rows.symm.trans path.rows)
  rw [left, right]
  exact ⟨x, path, down⟩

end Scan

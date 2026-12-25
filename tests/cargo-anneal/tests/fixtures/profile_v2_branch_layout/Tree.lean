-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Init.Data.List.Lemmas
import Init.Data.List.Pairwise
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.TakeDrop
import Init.Data.List.Sublist

/-!
# Structural rules for the page-store model

The branch law relates the length of the serialized data to the result
of the captured Rust computation. The tree laws work on the page witnesses
in Spec. They do not assume that an arbitrary sequence of MIR writes
constructs a valid page.
-/

namespace Tree
open Spec

-- Use the list constructors directly. Some general list lemmas prove
-- extensional equalities of predicates and would add quotient soundness
-- to the checked claims.
private theorem member {α β : Type} {xs : List α} {f : α → List β} {y : β} :
    y ∈ xs.flatMap f ↔ ∃ x, x ∈ xs ∧ y ∈ f x := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; let ⟨_, inList, _⟩ := h; cases inList
  | cons a as ih =>
    rw [List.flatMap_cons, List.mem_append]
    constructor
    · intro h
      cases h with
      | inl ha => exact ⟨a, .head _, ha⟩
      | inr rest =>
        let ⟨x, hx, hy⟩ := ih.mp rest
        exact ⟨x, .tail _ hx, hy⟩
    · intro h
      let ⟨x, hx, hy⟩ := h
      cases List.mem_cons.mp hx with
      | inl he => cases he; exact .inl hy
      | inr hxs => exact .inr (ih.mpr ⟨x, hxs, hy⟩)

private theorem singleton {α : Type} (r : α → α → Prop) (x : α) :
    [x].Pairwise r := .cons (fun _ h => by cases h) .nil

private theorem ordered_append {c : Config} {xs ys : List Entry}
    (left : ordered c xs) (right : ordered c ys)
    (cross : ∀ a, a ∈ xs → ∀ b, b ∈ ys → c.lt a.1 b.1) :
    ordered c (xs ++ ys) := by
  induction left with
  | nil => exact right
  | @cons x xs here _ ih =>
    refine .cons ?_ (ih (fun a ha => cross a (.tail x ha)))
    intro b hb
    cases List.mem_append.mp hb with
    | inl h => exact here b h
    | inr h => exact cross x (.head _) b h

theorem little_length (w n : Nat) : (little w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => exact congrArg Nat.succ (ih _)

theorem ends_length (xs : List Bytes) (pos : Nat) :
    (ends pos xs).length = 4 * xs.length := by
  induction xs generalizing pos with
  | nil => rfl
  | cons x xs ih =>
    rw [ends, List.length_append, little_length, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

theorem offset_length (width : Option Nat) (pos : Nat) (xs : List Bytes) :
    (offsets width pos xs).length = offsetBytes xs.length width.isSome := by
  cases width with
  | none => exact ends_length xs pos
  | some _ => rfl

theorem pages_length (ps : List Page) :
    (ps.flatMap Page.encode).length = 8 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, List.length_append, Page.encode, little_length, ih,
      List.length_cons, Nat.mul_succ, Nat.add_comm]

-- The count equation alone admits one child and zero separators.
-- Redb passes that child up to the caller after deletion.
theorem branch_fanout {c : Config} {s : Store} {p : Page} {ps : List Page}
    {ks : List Bytes} {used : Bytes} (h : branch c s p ps ks used) :
    2 ≤ ps.length := by
  rw [h.2.2.1]
  exact Nat.succ_le_succ (List.length_pos_iff.mpr h.1)

theorem branch_length {c : Config} {s : Store} {p : Page} {ps : List Page}
    {ks : List Bytes} {used : Bytes} (h : branch c s p ps ks used) :
    used.length = branchSize ks.length ks.flatten.length c.keyWidth.isSome ∧
    used.length < 18446744073709551616 := by
  let ⟨_, _, hn, _, store, pad, rest, sums, hr, hs, he⟩ := h
  let ⟨_, _, tail, _, _, small⟩ := store
  constructor
  · rw [he, List.length_append, List.length_append, offset_length,
      List.length_append, pages_length, List.length_append, hs,
      List.length_append, hr, List.length_append, little_length, hn]
    unfold branchSize
    rw [Nat.add_assoc _ (16 * _) (8 * _), ← Nat.add_mul]
    rfl
  · rw [List.length_append] at small
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) small

private theorem keep {c : Config} {s other : Store} {p : Page} {used : Bytes}
    (h : storedPage c s p used) (same : other p = s p) :
    storedPage c other p used := by
  let ⟨hp, hc, tail, he, room⟩ := h
  exact ⟨hp, hc, tail, same.trans he, room⟩

private theorem keep_leaf {c : Config} {s other : Store} {v : View}
    (h : leaf c s v.root v.rows) (same : other v.root = s v.root) :
    leaf c other v.root v.rows := by
  let ⟨hne, hn, asc, hk, hv, pad, hs⟩ := h
  exact ⟨hne, hn, asc, hk, hv, pad, keep hs same⟩

private theorem keep_branch {c : Config} {s other : Store} {p : Page}
    {ps : List Page} {ks : List Bytes} {used : Bytes}
    (h : branch c s p ps ks used) (same : other p = s p) :
    branch c other p ps ks used := by
  let ⟨hne, hn, hc, key, stored, bytes⟩ := h
  exact ⟨hne, hn, hc, key, keep stored same, bytes⟩

theorem contents_cons (v : View) (vs : List View) :
    contents (v :: vs) = v.rows ++ contents vs := List.flatMap_cons

theorem contents_one (v : View) : contents [v] = v.rows :=
  (contents_cons v []).trans (List.append_nil _)

theorem contents_append (l r : List View) :
    contents (l ++ r) = contents l ++ contents r := List.flatMap_append

-- A separator need not equal the last key. In either case the adjacent
-- child bounds give strict ordering across the boundary.
private theorem across {c : Config} (tr : Transitive c) {a b d : Bytes}
    (l : a = b ∨ c.lt a b) (r : c.lt b d) : c.lt a d := by
  cases l with
  | inl he => cases he; exact r
  | inr h => exact tr a b d h r

private def Sequence (c : Config) (xs : List Entry) : Prop :=
  xs ≠ [] ∧ (Transitive c → ordered c xs)

private theorem sorted {c : Config} {vs : List View} {ks : List Bytes}
    (h : Partition c vs ks)
    (children : ∀ v, v ∈ vs → Sequence c v.rows) :
    Sequence c (contents vs) := by
  induction h with
  | last v =>
    rw [contents_one]
    exact children v (.head [])
  | @next v vs k ks smaller larger _ ih =>
    have front := children v (.head _)
    have rest := ih (fun t ht => children t (.tail v ht))
    rw [contents_cons]
    refine ⟨fun e => front.1 (List.append_eq_nil_iff.mp e).1, ?_⟩
    intro tr
    exact ordered_append (front.2 tr) (rest.2 tr)
      (fun a ha b hb => across tr (smaller a ha) (larger b hb))

theorem tree_laws : TreeLaws := by
  intro c s h
  induction h with
  | zero =>
    intro t ht
    let ⟨hn, hl⟩ := ht
    refine ⟨hl.1, fun _ => hl.2.2.1, ?_, fun other same =>
      ⟨hn, keep_leaf hl (same _ (.head _))⟩⟩
    unfold View.pages
    rw [hn]
    exact singleton _ _
  | succ h ih =>
    intro t ht
    let ⟨vs, ks, used, hs, part, he, hp, disjoint, kids⟩ := ht
    have ord := sorted part (fun v hv =>
      ⟨(ih v (kids v hv)).1, (ih v (kids v hv)).2.1⟩)
    rw [← he] at ord
    refine ⟨ord.1, ord.2, disjoint, ?_⟩
    intro other same
    refine ⟨vs, ks, used, keep_branch hs (same _ (.head _)), part, he, hp,
      disjoint, ?_⟩
    intro v hv
    apply (ih v (kids v hv)).2.2.2 other
    intro q hq
    apply same
    unfold View.pages
    rw [hp]
    exact .tail _ (member.mpr ⟨v, hv, hq⟩)

-- In a nonempty block of children, an actual entry relates the incoming
-- lower bound to the outgoing upper bound. An empty block would make this
-- step invalid.
private theorem gap {c : Config} (tr : Transitive c) {vs : List View}
    {ks : List Bytes} (p : Partition c vs ks) (hv : live vs) {a b : Bytes}
    (low : ∀ e, e ∈ contents vs → c.lt a e.1)
    (high : ∀ e, e ∈ contents vs → e.1 = b ∨ c.lt e.1 b) : c.lt a b := by
  have ne : ∃ v, v ∈ vs := by
    cases p <;> exact ⟨_, .head _⟩
  let ⟨v, hv'⟩ := ne
  let ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (hv _ hv')
  have hm : e ∈ contents vs := member.mpr ⟨v, hv', he⟩
  have hl := low e hm
  cases high e hm with
  | inl eq => rw [← eq]; exact hl
  | inr lt => exact tr _ _ _ hl lt

private theorem tail_live {v : View} {vs : List View}
    (h : live (v :: vs)) : live vs := fun w hw => h w (.tail _ hw)

private theorem prefix_row {vs : List View} {i : Nat} {e : Entry}
    (h : e ∈ contents (vs.take i)) : e ∈ contents vs := by
  let ⟨v, hv, he⟩ := member.mp h
  exact member.mpr ⟨v, List.mem_of_mem_take hv, he⟩

private theorem reassemble (vs : List View) (i : Nat) :
    contents (vs.take i) ++ contents (vs.drop i) = contents vs := by
  rw [← contents_append, List.take_append_drop]

theorem split_children {c : Config} (tr : Transitive c) {vs : List View}
    {ks : List Bytes} (h : Partition c vs ks) (hv : live vs) :
    ∀ i, i < ks.length → SplitAt c vs ks i := by
  induction h with
  | last v =>
    intro i hi
    exact False.elim (Nat.not_lt_zero _ hi)
  | @next v vs k ks lo hi tail ih =>
    intro i pos
    cases i with
    | zero =>
      refine ⟨k, rfl, .last v, tail, ⟨?_, hi⟩, reassemble _ _⟩
      intro e he
      change e ∈ contents [v] at he
      rw [contents_one] at he
      exact lo e he
    | succ i =>
      have rest := tail_live hv
      let ⟨pivot, atKey, left, right, bounds, _⟩ :=
        ih rest i (Nat.lt_of_succ_lt_succ pos)
      have before : c.lt k pivot :=
        gap tr left (fun t ht => rest _ (List.mem_of_mem_take ht))
          (fun e he => hi _ (prefix_row he)) bounds.1
      refine ⟨pivot, atKey, .next lo (fun _ he => hi _ (prefix_row he)) left,
        right, ⟨?_, bounds.2⟩, reassemble _ _⟩
      intro e he
      change e ∈ contents (v :: vs.take (i + 1)) at he
      rw [contents_cons] at he
      cases List.mem_append.mp he with
      | inl hf => exact Or.inr (across tr (lo _ hf) before)
      | inr hr => exact bounds.1 _ hr

theorem join_children {c : Config} (tr : Transitive c)
    {l r : List View} {ks js : List Bytes} {k : Bytes}
    (left : Partition c l ks) (right : Partition c r js)
    (hv : live l) (boundary : divides c l k r) :
    Partition c (l ++ r) (ks ++ (k :: js)) := by
  induction left with
  | last v =>
    have lo := boundary.1
    rw [contents_one] at lo
    exact .next lo boundary.2 right
  | @next v vs j ts lo hi tail ih =>
    have upper := boundary.1
    rw [contents_cons] at upper
    have rest : divides c vs k r :=
      ⟨fun e he => upper e (List.mem_append.mpr (Or.inr he)), boundary.2⟩
    have before := gap tr tail (tail_live hv) hi rest.1
    refine .next lo ?_ (ih (tail_live hv) rest)
    intro e he
    change e ∈ contents (vs ++ r) at he
    rw [contents_append] at he
    cases List.mem_append.mp he with
    | inl ht => exact hi _ ht
    | inr hr => exact tr _ _ _ before (boundary.2 _ hr)

-- With three or more keys a midpoint split leaves at least one key in
-- each output branch. The separator belongs to neither output.
theorem midpoint {n : Nat} (h : 3 ≤ n) :
    0 < Nat.div n 2 ∧ Nat.div n 2 + 1 < n := by
  have hd : 0 < 2 := by decide
  have he : 1 ≤ Nat.div n 2 :=
    (Nat.le_div_iff_mul_le hd).mpr (Nat.le_trans (by decide : 1 * 2 ≤ 3) h)
  have bound : Nat.div n 2 * 2 ≤ n := Nat.div_mul_le_self n 2
  cases Nat.eq_or_lt_of_le he with
  | inl eq =>
    rw [← eq]
    exact ⟨by decide, h⟩
  | inr lt =>
    have step := Nat.add_lt_add_left lt (Nat.div n 2)
    rw [Nat.mul_two] at bound
    exact ⟨he, Nat.lt_of_lt_of_le step bound⟩

theorem branch_laws : BranchLaws := by
  intro c tr
  constructor
  · intro vs ks p hv hn i
    let ⟨hl, hr⟩ := midpoint hn
    have hi : i < ks.length := Nat.lt_trans (Nat.lt_succ_self i) hr
    refine ⟨?_, ?_, split_children tr p hv i hi⟩
    · rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
      exact hl
    · rw [List.length_drop]
      exact Nat.sub_pos_of_lt hr
  · intro l r ks js k hl hr liveL bound
    exact ⟨join_children tr hl hr liveL bound, contents_append _ _⟩


private theorem still_live {c : Config} {s : Store} {h : Nat} {vs : List View}
    (kids : subtrees c s h vs) : live vs :=
  fun v hv => (tree_laws c s h v (kids v hv)).1

private theorem through_last {c : Config} (tr : Transitive c)
    {a : Entry} {k : Bytes} {xs : List Entry} (asc : ordered c xs)
    (last : xs.getLast? = some a) (le : a.1 = k ∨ c.lt a.1 k) :
    ∀ x, x ∈ xs → x.1 = k ∨ c.lt x.1 k := by
  induction xs with
  | nil => cases last
  | cons y ys ih =>
    cases ys with
    | nil =>
      intro x hx
      cases List.eq_of_mem_singleton hx
      cases last
      exact le
    | cons z zs =>
      have tail : (z :: zs).getLast? = some a := last
      let ⟨head, rest⟩ := List.pairwise_cons.mp asc
      intro x hx
      cases List.mem_cons.mp hx with
      | inr hs => exact ih rest tail x hs
      | inl he =>
        cases he
        have lt := head a (List.mem_of_getLast? tail)
        cases le with
        | inl eq => rw [← eq]; exact .inr lt
        | inr ha => exact .inr (tr _ _ _ lt ha)

-- Local endpoint comparisons are enough even for a long sequence of
-- children. Use the first key of the entire ordered suffix as its lower
-- bound. Nonempty children are essential in the converse direction.
theorem endpoint_law : EndpointLaw := by
  intro c tr s h vs ks kids
  constructor
  · intro bounds
    induction bounds with
    | last v => exact .last v
    | @next v w vs k ks left right _ ih =>
      have after : subtrees c s h (w :: vs) :=
        fun u hu => kids u (.tail _ hu)
      have rest := ih after
      refine .next ?_ ?_ rest
      · let ⟨a, last, le⟩ := left
        exact through_last tr ((tree_laws _ _ _ _ (kids v (.head _))).2.1 tr)
          last le
      · let ⟨b, first, lt⟩ := right
        have decomp : ∃ xs, w.rows = b :: xs := by
          cases eq : w.rows with
          | nil => rw [eq] at first; cases first
          | cons y ys =>
            rw [eq] at first
            cases first
            exact ⟨ys, rfl⟩
        let ⟨xs, eq⟩ := decomp
        have asc := (sorted rest (fun u hu =>
          let valid := tree_laws c s h u (after u hu)
          ⟨valid.1, valid.2.1⟩)).2 tr
        intro x hx
        rw [contents_cons, eq, List.cons_append] at asc hx
        cases List.mem_cons.mp hx with
        | inl he => cases he; exact lt
        | inr hs => exact tr _ _ _ lt ((List.pairwise_cons.mp asc).1 x hs)
  · intro part
    induction part with
    | last v => exact .last v
    | @next v vs k ks left right _ ih =>
      have tail := ih (fun u hu => kids u (.tail _ hu))
      cases vs with
      | nil => cases tail
      | cons w ws =>
        have hv := (tree_laws c s h v (kids v (.head _))).1
        have hw := (tree_laws c s h w (kids w (.tail _ (.head _)))).1
        have last := List.getLast?_eq_some_getLast hv
        let ⟨b, xs, eq⟩ := List.exists_cons_of_ne_nil hw
        refine .next ⟨_, last, left _ (List.mem_of_getLast? last)⟩
          ⟨b, ?_, right b ?_⟩ tail
        · rw [eq]; rfl
        · rw [contents_cons, eq]
          exact .head _

private theorem frame {c : Config} {s next : Store} {h : Nat}
    {vs : List View} (kids : subtrees c s h vs) (same : retained s next vs) :
    subtrees c next h vs :=
  fun v hv => (tree_laws c s h v (kids v hv)).2.2.2 next (same v hv)

private theorem build {c : Config} {s : Store} {h : Nat} {p : Page}
    {vs : List View} {ks : List Bytes} (w : written c s p vs ks)
    (part : Partition c vs ks) (kids : subtrees c s h vs) :
    WellFormedTree c s (h + 1) (assemble p vs) := by
  let ⟨⟨data, bytes⟩, disjoint⟩ := w
  exact ⟨vs, ks, data, bytes, part, rfl, rfl, disjoint, kids⟩

theorem rebalance : Rebalance := by
  intro c tr s next h
  constructor
  · intro vs ks part kids same size i
    have kept := frame kids same
    let ⟨k, atKey, left, right, bounds, rows⟩ :=
      ((branch_laws c tr).1 vs ks part (still_live kids) size).2.2
    refine ⟨k, atKey, ?_⟩
    intro a b p l r nodes wa wb wp
    have hl := build wa left (h := h)
      (fun v hv => kept v (List.mem_of_mem_take hv))
    have hr := build wb right (h := h)
      (fun v hv => kept v (List.mem_of_mem_drop hv))
    have root : Partition c nodes [k] := by
      refine .next bounds.1 ?_ (.last _)
      rw [contents_one]
      exact bounds.2
    refine ⟨build wp root ?_, ?_⟩
    · intro v hv
      cases List.mem_cons.mp hv with
      | inl e => cases e; exact hl
      | inr e => cases List.eq_of_mem_singleton e; exact hr
    · change contents [assemble a l, assemble b r] = contents vs
      rw [contents_cons, contents_one]
      exact rows
  · intro l r ks js k p hl hr kids same bounds w
    have kept := frame kids same
    have ll : live l := fun v hv =>
      still_live kept v (List.mem_append.mpr (.inl hv))
    let ⟨part, rows⟩ := (branch_laws c tr).2 l r ks js k hl hr ll bounds
    exact ⟨build w part kept, rows⟩

theorem image_length (c : Config) (pad : BitVec 8) (xs : List Entry) :
    (image c pad xs).length = leafSize c xs := by
  unfold image
  rw [List.length_append, List.length_append, List.length_append,
    List.length_append, List.length_append, little_length, offset_length,
    offset_length, List.length_map, List.length_map, Nat.add_assoc _ _
      (xs.map Prod.snd).flatten.length]
  rfl

theorem split_bounds (xs : List Entry) (n : 1 < xs.length) (b : Nat) :
    0 < division b xs ∧ division b xs < xs.length := by
  induction xs generalizing b with
  | nil => cases n
  | cons x xs ih =>
    cases xs with
    | nil => exact False.elim ((Nat.lt_irrefl 1) n)
    | cons y ys =>
      rw [division]
      split
      · exact ⟨Nat.zero_lt_succ _, n⟩
      · refine ⟨Nat.zero_lt_succ _, Nat.succ_lt_succ ?_⟩
        cases ys with
        | nil => exact Nat.zero_lt_succ _
        | cons z zs =>
          exact (ih (Nat.succ_lt_succ (Nat.zero_lt_succ _)) _).2

-- Both counts fit even if one pair contains almost all the bytes.
theorem clamped {n i : Nat} (room : n ≤ 131070) (lo : 0 < i) (hi : i < n) :
    0 < clamp n i ∧ clamp n i < n ∧
    clamp n i ≤ 65535 ∧ n - clamp n i ≤ 65535 := by
  have pos := Nat.lt_trans lo hi
  have lower : n - 65535 ≤ clamp n i := Nat.le_min.mpr
    ⟨Nat.le_max_right _ _, Nat.sub_le_iff_le_add.mpr room⟩
  have high : max i (n - 65535) < n :=
    Nat.max_lt.mpr ⟨hi, Nat.sub_lt pos (by decide)⟩
  exact ⟨Nat.lt_min.mpr
      ⟨Nat.lt_of_lt_of_le lo (Nat.le_max_left _ _), by decide⟩,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) high, Nat.min_le_right _ _,
    Nat.sub_le_iff_le_add'.mpr (Nat.sub_le_iff_le_add.mp lower)⟩

private def Sized (xs : List Entry) (groups : List (List Entry)) : Prop :=
  groups.flatten = xs ∧ ∀ ys, ys ∈ groups → ys ≠ [] ∧ ys.length < 65536

private theorem one {xs : List Entry} (h : xs.length ≤ 65535) :
    Sized xs (single xs) := by
  cases xs with
  | nil => exact ⟨rfl, fun _ mem => by cases mem⟩
  | cons x xs =>
    change Sized (x :: xs) [x :: xs]
    refine ⟨List.append_nil _, ?_⟩
    intro ys mem
    cases List.eq_of_mem_singleton mem
    exact ⟨List.cons_ne_nil _ _, Nat.lt_succ_of_le h⟩

private theorem packed (c : Config) {xs : List Entry}
    (count : xs.length ≤ 131070) :
    Sized xs (pack c xs) := by
  unfold pack
  split
  · rename_i need
    let i := division (Nat.div (payload xs) 2) xs
    let j := clamp xs.length i
    let ⟨lo, hi⟩ := split_bounds xs need.1 (Nat.div (payload xs) 2)
    let ⟨first, last, l, r⟩ := clamped count lo hi
    change Sized xs [xs.take j, xs.drop j]
    refine ⟨?_, ?_⟩
    · rw [List.flatten_cons, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.take_append_drop]
    intro ys mem
    cases List.mem_cons.mp mem with
    | inl e =>
      subst ys
      rw [← List.length_pos_iff, List.length_take,
        Nat.min_eq_left (Nat.le_of_lt last)]
      exact ⟨first, Nat.lt_succ_of_le l⟩
    | inr e =>
      cases List.eq_of_mem_singleton e
      rw [← List.length_pos_iff, List.length_drop]
      exact ⟨Nat.sub_pos_of_lt last, Nat.lt_succ_of_le r⟩
  · rename_i no
    apply one
    exact Nat.le_of_not_lt (fun h =>
      no ⟨Nat.lt_trans (by decide : 1 < 65535) h, .inr h⟩)

private theorem planned {c : Config} {xs : List Entry}
    {groups : List (List Entry)} (plan : Plan c xs groups) :
    Sized xs groups := by
  cases plan with
  | write _ count => exact packed c count
  | delete side l r left right =>
    unfold repair
    dsimp only
    by_cases merge : (if side then absorbs c l r else absorbs c r l) = true
    · rw [ite_eq_left merge]
      apply packed
      rw [List.length_append]
      exact Nat.add_le_add left right
    · rw [ite_eq_right merge]
      let ⟨hl, al⟩ := one left
      let ⟨hr, ar⟩ := one right
      refine ⟨?_, fun ys h => (List.mem_append.mp h).elim (al ys) (ar ys)⟩
      rw [List.flatten_append, hl, hr]

private theorem member_rows {v : View} {vs : List View} (mem : v ∈ vs) :
    v.rows ∈ vs.map View.rows := by
  induction mem with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem packing_law : PackingLaw := by
  refine ⟨image_length, fun _ _ _ plan => planned plan, ?_⟩
  intro c tr old next h xs vs run
  induction run with
  | @keep h v was same =>
    intro _
    refine ⟨contents_one v, ?_⟩
    intro u mem
    cases List.eq_of_mem_singleton mem
    exact (tree_laws c old h v was).2.2.2 next same
  | @leaves xs vs plan bytes =>
    intro asc
    let ⟨rows, counts⟩ := planned plan
    refine ⟨rows, ?_⟩
    intro v mem
    have present : v.rows ∈ vs.map View.rows := member_rows mem
    let ⟨ne, fits⟩ := counts v.rows present
    let ⟨bottom, data⟩ := bytes v mem
    rw [← rows] at asc
    exact ⟨bottom, ne, fits,
      List.Pairwise.sublist (List.sublist_flatten_of_mem present) asc, data⟩
  | join _ _ left right =>
    intro asc
    let ⟨hl, al⟩ :=
      left (List.Pairwise.sublist (List.sublist_append_left _ _) asc)
    let ⟨hr, ar⟩ :=
      right (List.Pairwise.sublist (List.sublist_append_right _ _) asc)
    refine ⟨?_, fun v h => (List.mem_append.mp h).elim (al v) (ar v)⟩
    rw [contents_append, hl, hr]
  | promote _ bounds bytes ih =>
    intro asc
    let ⟨rows, kids⟩ := ih asc
    refine ⟨(contents_one _).trans rows, ?_⟩
    intro u mem
    cases List.eq_of_mem_singleton mem
    exact build bytes ((endpoint_law _ tr _ _ _ _ kids).mp bounds) kids

namespace Sample

-- A two-child root with one variable-width separator. The encoded child
-- numbers start at 40. Each leaf has one one-byte key and a one-byte value.

def cfg : Config := ⟨64, none, some 1,
  fun a b => (a.headD 0).toNat < (b.headD 0).toNat⟩

def page (n : Nat) : Page := ⟨0, n, 0⟩
def zeros (n : Nat) : Bytes := List.replicate n 0

def rootData : Bytes :=
  [2, 0, 1, 0] ++ zeros 36 ++ [1] ++ zeros 7 ++ [2] ++ zeros 7 ++
  [61, 0, 0, 0, 3]

def data : Store := fun p =>
  match p.index with
  | 0 => some (rootData ++ zeros 3)
  | 1 => some ([1, 0, 1, 0, 9, 0, 0, 0, 2, 91] ++ zeros 54)
  | 2 => some ([1, 0, 1, 0, 9, 0, 0, 0, 5, 87] ++ zeros 54)
  | _ => none

def left : View := ⟨page 1, [], [([2], [91])]⟩
def right : View := ⟨page 2, [], [([5], [87])]⟩
def root : View := ⟨page 0, [page 1, page 2], [([2], [91]), ([5], [87])]⟩

theorem separated (i j : Nat) (h : i < j) : separate (page i) (page j) := by
  right
  left
  change (i + 1) * 1 ≤ j * 1
  rw [Nat.mul_one, Nat.mul_one]
  exact h

theorem valid (n : Nat) (hn : n < 1048576) : (page n).valid :=
  ⟨(show 0 < 1048576 by decide), (show 0 ≤ 20 by decide), by
    change (n + 1) * 1 ≤ 1048576
    rw [Nat.mul_one]
    exact hn⟩

theorem leaves : WellFormedTree cfg data 0 left ∧
    WellFormedTree cfg data 0 right := by
  constructor <;>
    refine ⟨rfl, ?_, by decide, singleton _ _, ?_,
      ?_, 0, valid _ (by decide), by decide, zeros 54, rfl, rfl, by decide⟩
  · intro h; cases h
  · change 9 < 4294967296
    decide
  · intro x hx; cases List.eq_of_mem_singleton hx; rfl
  · intro h; cases h
  · change 9 < 4294967296
    decide
  · intro x hx; cases List.eq_of_mem_singleton hx; rfl

theorem goodBranch : branch cfg data (page 0) [page 1, page 2] [[3]] rootData :=
  ⟨(by intro h; cases h), by decide, rfl, (by change 61 < 4294967296; decide),
    ⟨valid 0 (by decide), by decide, zeros 3, rfl, rfl, by decide⟩,
    0, zeros 4, zeros 32, rfl, rfl, rfl⟩

theorem good : WellFormedTree cfg data 1 root := by
  refine ⟨[left, right], [[3]], rootData, goodBranch,
    .next ?_ ?_ (.last right), rfl, rfl, ?_, ?_⟩
  · intro e he
    cases List.eq_of_mem_singleton he
    exact Or.inr (show 2 < 3 by decide)
  · intro e he
    change e ∈ [([5], [87])] at he
    cases List.eq_of_mem_singleton he
    exact (show 3 < 5 by decide)
  · refine .cons ?_ (.cons ?_ (singleton _ _))
    · intro p hp
      cases List.mem_cons.mp hp with
      | inl h => cases h; exact separated 0 1 (by decide)
      | inr h =>
        cases List.eq_of_mem_singleton h
        exact separated 0 2 (by decide)
    · intro p hp
      cases List.eq_of_mem_singleton hp
      exact separated 1 2 (by decide)
  · intro v hv
    cases List.mem_cons.mp hv with
    | inl h => cases h; exact leaves.1
    | inr h => cases List.eq_of_mem_singleton h; exact leaves.2

theorem overlap : ¬ separate ⟨0, 1, 2⟩ ⟨0, 6, 0⟩ := by
  unfold separate
  decide

theorem no_empty : ¬ leaf cfg data (page 1) [] := fun h => h.1 rfl

theorem need_two (used : Bytes) :
    ¬ branch cfg data (page 0) [page 1] [] used := by
  intro h
  exact Nat.not_succ_le_self 1 (branch_fanout h)

theorem wrong_child_count :
    ¬ branch cfg data (page 0) [page 1] [[3]] rootData := by
  intro h
  cases h.2.2.1

theorem wrong_bound :
    ¬ Partition cfg [left, right] [[5]] := by
  intro h
  cases h with
  | next _ higher _ =>
    have bad := higher ([5], [87]) List.mem_cons_self
    exact Nat.lt_irrefl 5 bad

-- The three bytes match the actual prefix, including the count's low
-- byte. Rejection must follow from the missing bytes.
theorem reject_truncated_header :
    ¬ branch cfg data (page 0) [page 1, page 2] [[3]] [2, 0, 1] := by
  intro h
  have bad := (branch_length h).1
  change 3 = 61 at bad
  cases bad

-- The count cap can force a cut in either direction even when most of
-- the bytes are in the first or last pair.
theorem skew : clamp 131070 1 = 65535 ∧ clamp 131070 131069 = 65535 :=
  ⟨rfl, rfl⟩

private def row (n : Nat) : List Entry := [(zeros n, [6])]

theorem threshold :
    absorbs cfg (row 11) right.rows = true ∧
    absorbs cfg (row 12) right.rows = false ∧
    repair cfg true [] right.rows = [right.rows] := ⟨rfl, rfl, rfl⟩

theorem large_neighbor :
    leafSize cfg (row 55) = 64 ∧
    absorbs cfg left.rows (row 55) = false ∧
    pack cfg (row 56) = [row 56] := ⟨rfl, rfl, rfl⟩

-- The retained left entry is underfull. The two right entries fit
-- together, but all three need 66 bytes. Redistributing moves the
-- middle key to the left instead of restoring the original groups.
private def middle : Entry := (3 :: zeros 30, [6])
private def high : Entry := (5 :: zeros 14, [7])

theorem split_again :
    ordered cfg (left.rows ++ [middle, high]) ∧
    leafSize cfg [middle, high] = 60 ∧
    leafSize cfg (left.rows ++ [middle, high]) = 66 ∧
    absorbs cfg left.rows [middle, high] = true ∧
    repair cfg true left.rows [middle, high] =
      [left.rows ++ [middle], [high]] := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  change List.Pairwise (fun a b : Entry =>
    (a.1.headD 0).toNat < (b.1.headD 0).toNat) (left.rows ++ [middle, high])
  decide

-- One variable-width separator uses 60 bytes before the key itself.
-- The integer cutoff on a 512-byte page is 170, even though 170 * 3
-- is less than 512. A partial root has no sibling to merge with.
theorem branch_threshold :
    let finish := fun root n =>
      finishBranch { cfg with pageSize := 512 } root (page 1) [page 2]
        [zeros n]
    finish false 109 = .merge ∧ finish false 110 = .build ∧
      finish true 109 = .build ∧
      finishBranch cfg true (page 1) [] [] = .single (page 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

private def joined : View := ⟨page 3, [], root.rows⟩

private def afterMerge : Store := fun p =>
  if p.index = 3 then
    some ([1, 0, 2, 0, 13, 0, 0, 0, 14, 0, 0, 0, 2, 5, 91, 87] ++ zeros 48)
  else none

theorem collapse : WellFormedTree cfg afterMerge 0 joined := by
  have writes : Rebuild cfg data afterMerge 0 root.rows [joined] := by
    refine .leaves (.delete false left.rows right.rows
      (by decide) (by decide)) ?_
    intro v hv
    cases List.eq_of_mem_singleton hv
    refine ⟨rfl, (by change 14 < 4294967296; decide), ?_, 0,
      valid 3 (by decide), by decide, zeros 48, rfl, rfl, by decide⟩
    intro x hx
    change x ∈ [[91], [87]] at hx
    cases List.mem_cons.mp hx with
    | inl h => cases h; rfl
    | inr h => cases List.eq_of_mem_singleton h; rfl
  have asc : ordered cfg root.rows :=
    (tree_laws _ _ _ _ good).2.1 (fun _ _ _ => Nat.lt_trans)
  have tr : Transitive cfg := fun _ _ _ => Nat.lt_trans
  exact (packing_law.2.2 _ tr _ _ _ _ _ writes asc).2 joined (.head _)

end Sample

end Tree

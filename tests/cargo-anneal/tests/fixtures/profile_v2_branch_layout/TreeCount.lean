-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeUnique

namespace TreeEdit
open Spec PageLog TreeFlow

variable {c : Config} {d : Directory} {s : Store} {h : Nat} {t : View}
  {p q : Page} {xs : List Entry}

-- Project the leaves in key order first. Their pages are a subsequence
-- of the traversal, so disjointness survives removal of branch pages.
private def Leaves (d : Directory) (ps : List Page) (rows : List Entry) :=
  ∃ ls : List (Page × List Entry), (ls.map Prod.fst).Sublist ps ∧
    (∀ x, x ∈ ls → d x.1 = some (.leaf x.2)) ∧
    (ls.map Prod.snd).flatten = rows

private theorem collect {vs : List View}
    (each : ∀ v, v ∈ vs → Leaves d v.pages v.rows) :
    Leaves d (vs.flatMap View.pages) (contents vs) := by
  induction vs with
  | nil => exact ⟨[], .slnil, (fun _ m => nomatch m), rfl⟩
  | cons v vs ih =>
    let ⟨a, left, ha, ra⟩ := each v (.head _)
    let ⟨b, right, hb, rb⟩ := ih fun u m => each u (.tail v m)
    refine ⟨a ++ b, ?_, ?_, ?_⟩
    · rw [List.map_append, List.flatMap_cons]
      exact left.append right
    · intro x m
      exact (List.mem_append.mp m).elim (ha x) (hb x)
    · rw [List.map_append, List.flatten_append, ra, rb, contents, contents,
        List.flatMap_cons]

private theorem leaves (a : Image c d h t) : Leaves d t.pages t.rows := by
  induction h generalizing t with
  | zero =>
    refine ⟨[(t.root, t.rows)], .cons_cons _ (List.nil_sublist _),
      ?_, List.append_nil _⟩
    intro x mem
    rw [List.eq_of_mem_singleton mem]
    exact a.2
  | succ h ih =>
    let ⟨vs, _, _, _, rows, below, sub⟩ := a
    let ⟨ls, pages, live, eq⟩ := collect (vs := vs) fun v m => ih (sub v m)
    rw [View.pages, below, rows]
    exact ⟨ls, .cons _ pages, live, eq⟩

private theorem span : p.start < p.stop := by
  rw [Page.start, Page.stop, Nat.succ_mul]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

private theorem earlier (ok : p.valid) (lt : p.region < q.region) :
    slot p < slot q := by
  have limit := Nat.mul_le_mul_left 1048576 lt
  rw [Nat.mul_succ] at limit
  exact Nat.lt_of_lt_of_le
    (Nat.add_lt_add_left (Nat.lt_of_lt_of_le span ok.2.2) _)
    (Nat.le_trans limit (Nat.le_add_right _ _))

private theorem distinct (a : p.valid) (b : q.valid) (off : separate p q) :
    slot p < slot q ∨ slot q < slot p := by
  cases Nat.lt_trichotomy p.region q.region with
  | inl h => exact .inl (earlier a h)
  | inr rest =>
    cases rest with
    | inr h => exact .inr (earlier b h)
    | inl eq =>
      rw [slot, slot, eq]
      cases off with
      | inl ne => exact False.elim (ne eq)
      | inr range =>
        exact range.imp
          (fun h => Nat.add_lt_add_left (Nat.lt_of_lt_of_le span h) _)
          (fun h => Nat.add_lt_add_left (Nat.lt_of_lt_of_le span h) _)

-- Page numbers need not follow the key order. Insert each leaf in
-- physical order, accounting for every row exactly once.
private theorem addLeaf {lo : Nat} {ls : List (Page × List Entry)}
    (data : Present c s d) (start : lo ≤ slot p) (atP : d p = some (.leaf xs))
    (live : CountedFrom d lo ls) (off : ∀ y, y ∈ ls → separate p y.1) :
    ∃ out : List (Page × List Entry), CountedFrom d lo out ∧
      (out.map Prod.snd).flatten.length = xs.length + (ls.map Prod.snd).flatten.length ∧
      ∀ y, y ∈ out → y = (p, xs) ∨ y ∈ ls := by
  induction ls generalizing lo with
  | nil =>
    refine ⟨[(p, xs)], ⟨start, atP, trivial⟩, ?_, ?_⟩
    · exact List.length_append
    · exact fun _ m => .inl (List.eq_of_mem_singleton m)
  | cons x ls ih =>
    obtain ⟨q, ys⟩ := x
    obtain ⟨pos, atQ, more⟩ := live
    have a := Cascade.valid data (p := p) ⟨_, atP⟩
    have b := Cascade.valid data (p := q) ⟨_, atQ⟩
    cases distinct a b (off _ (.head _)) with
    | inl before =>
      refine ⟨(p, xs) :: (q, ys) :: ls,
        ⟨start, atP, before, atQ, more⟩, List.length_append, ?_⟩
      exact fun _ m => List.mem_cons.mp m
    | inr after =>
      let ⟨out, done, count, mem⟩ := ih after more fun _ m => off _ (.tail _ m)
      refine ⟨(q, ys) :: out, ⟨pos, atQ, done⟩, ?_, ?_⟩
      · rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons,
          List.length_append, List.length_append, count, Nat.add_left_comm]
      · intro y m
        cases m with
        | head => exact .inr (.head _)
        | tail _ rest => exact (mem _ rest).imp_right (List.Mem.tail _)

-- Project a leaf membership directly. List.mem_map also imports
-- function extensionality into the verification receipt.
private theorem pageMem {y : Page × List Entry} {ls : List (Page × List Entry)}
    (m : y ∈ ls) : y.1 ∈ ls.map Prod.fst := by
  induction m with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

private theorem orderLeaves {ls : List (Page × List Entry)}
    (data : Present c s d) (live : ∀ x, x ∈ ls → d x.1 = some (.leaf x.2))
    (apart : (ls.map Prod.fst).Pairwise separate) :
    ∃ out : List (Page × List Entry), CountedFrom d 0 out ∧
      (out.map Prod.snd).flatten.length = (ls.map Prod.snd).flatten.length ∧
      ∀ y, y ∈ out → y ∈ ls := by
  induction ls with
  | nil => exact ⟨[], trivial, rfl, fun _ m => m⟩
  | cons x ls ih =>
    obtain ⟨p, xs⟩ := x
    cases apart with
    | cons off tail =>
      let ⟨out, done, count, mem⟩ := ih (fun _ m => live _ (.tail _ m)) tail
      let ⟨ys, ok, eq, sub⟩ := addLeaf (p := p) (xs := xs) data (Nat.zero_le _)
        (live _ (.head _)) done fun y m =>
          off _ (pageMem (mem _ m))
      refine ⟨ys, ok, ?_, fun _ m => List.mem_cons.mpr ((sub _ m).imp_right (mem _))⟩
      rw [eq, count, List.map_cons, List.flatten_cons, List.length_append]

theorem Starts.counted (a : Starts c d s h t) : Counted d t.rows.length := by
  let ⟨ls, pages, live, eq⟩ := leaves a.image
  have apart := (Tree.tree_laws _ _ _ _ a.2.1).2.2.1
  let ⟨out, ok, count, _⟩ := orderLeaves a.1.2.2 live (apart.sublist pages)
  exact ⟨out, ok, (congrArg List.length eq).symm.trans count.symm⟩

theorem Starts.short (a : Starts c d s h t) : t.rows.length < 2 ^ 56 :=
  a.counted.bound a.1.2.2

end TreeEdit

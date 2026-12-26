-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiftBuildSpec
import Init.Data.List.Lemmas
import TreeEffect
import BuilderLimit
import LiftFinish

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

def bonus (b : Add) (j : Nat) := if j ≤ b.l.i then 1 else 0

variable {b : Add} {i : Nat} {p : Page} {ps : List Page} {ks : List Bytes}

private theorem emit (b : Add) (j : Nat) (p : Page) (xs : List Item) (m n : Nat)
    (len : (nodes b.a xs).length = m + bonus b (j + 1))
    (size : (keys xs).length = n + bonus b (j + 1)) :
    (nodes b.a (b.emit j p xs)).length = m + 1 + bonus b j ∧
    (keys (b.emit j p xs)).length = n + bonus b j := by
  unfold Add.emit bonus
  unfold bonus at len size
  by_cases pos : j = b.l.i
  · subst j
    rw [ite_eq_right (Nat.not_succ_le_self _)] at len size
    rw [ite_eq_left rfl, ite_eq_left (Nat.le_refl _)]
    exact ⟨congrArg Nat.succ (congrArg Nat.succ len), congrArg Nat.succ size⟩
  have eq : (if j ≤ b.l.i then 1 else 0) = (if j + 1 ≤ b.l.i then 1 else 0) := by
    by_cases le : j ≤ b.l.i
    · rw [ite_eq_left le, ite_eq_left (show j + 1 ≤ b.l.i from
        Nat.lt_of_le_of_ne le pos)]
    rw [ite_eq_right le, ite_eq_right (fun h => le (Nat.le_of_succ_le h))]
  rw [ite_eq_right pos, eq, Nat.add_right_comm m]
  exact ⟨congrArg Nat.succ len, size⟩

private theorem tail (b : Add) (i : Nat) (ps : List Page) (ks : List Bytes)
    (len : ps.length = ks.length) (pos : b.l.i < i + 1 + ps.length) :
    (nodes b.a (b.tail i ps ks)).length = ps.length + bonus b (i + 1) ∧
    (keys (b.tail i ps ks)).length = ks.length + bonus b (i + 1) := by
  induction ps generalizing i ks with
  | nil =>
    cases ks with
    | nil =>
      have no : ¬i + 1 ≤ b.l.i := Nat.not_le_of_lt pos
      rw [bonus, ite_eq_right no]
      exact ⟨rfl, rfl⟩
    | cons => contradiction
  | cons p ps ih =>
    cases ks with
    | nil => contradiction
    | cons k ks =>
      have bound : b.l.i < i + 1 + 1 + ps.length := by
        rw [Nat.add_right_comm]
        exact pos
      let ⟨len, size⟩ := ih (i + 1) ks (Nat.succ.inj len) bound
      let ⟨a, c⟩ := emit b (i + 1) p _ _ _ len size
      exact ⟨a, (congrArg Nat.succ c).trans (Nat.add_right_comm _ _ 1)⟩

theorem lengths (seen : Visited b.l) :
    b.parts.keys.length = b.a.ks.length + 1 ∧
    b.parts.nodes.length = b.a.ps.length + 1 := by
  have pos : b.l.i < b.a.ps.length := seen.2.1
  have links : b.a.ps.length = b.a.ks.length + 1 := seen.2.2.1
  unfold Add.parts Add.plan
  cases h : b.a.ps with
  | nil => rw [h] at pos; contradiction
  | cons p ps =>
    rw [h] at pos links
    have bound : b.l.i < 0 + 1 + ps.length := by rw [Nat.add_comm]; exact pos
    let ⟨len, size⟩ := tail b 0 ps b.a.ks (Nat.succ.inj links) bound
    let ⟨a, c⟩ := emit b 0 p _ _ _ len size
    exact ⟨c, a⟩

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {c : Config} {d : Directory} {s : Store} {b : Parts}

theorem fitsCount (ok : Fits c b) : b.pages.length = b.keys.length + 1 := by
  rw [Parts.pages, List.length_map, ok.count]

theorem pack (pages : PageLog.Law) (plans : PageLog.BranchPlan)
    (sizing : BranchSplit) : PackLaw := by
  intro c b d s support fit ne free base
  have bound := BuilderLimit.requests.2 c _ fit.lengths fit.limit
  let ⟨stay, divide⟩ := plans c b.pages b.keys support.1 fit.lengths fit.valid
    fit.width (fitsCount fit) ne fit.limit
  refine ⟨bound, ?_, ?_⟩
  · intro small g ga
    have ready := stay small d g.p g.buf (nodeSum b.nodes)
      ga.1.1 ga.1.2 ga.2
    exact ⟨verified pages support free base ⟨ready, trivial⟩,
      fun _ _ h => verified pages support free base (freshThenRetire ready ga.1.1 h)⟩
  intro big
  let ⟨_, _, _, _, _, _, _, _, _, _, sep, idx, _⟩ :=
    sizing c b.pages b.keys (fitsCount fit) big.1 fit.limit
  refine ⟨sep, idx, ?_⟩
  intro g h ga hb
  let ⟨front, back⟩ := divide big
  have lo := front d g.p g.buf (nodeSum b.nodes) ga.1.1 ga.1.2 ga.2
  have hi := back (PageLog.advance d (left b g)) h.p h.buf
    (fun j => nodeSum b.nodes (mid b + 1 + j)) hb.1.1 hb.1.2 hb.2
  refine ⟨verified pages support free base ⟨lo, hi, trivial⟩, ?_⟩
  intro p node was
  have kept : PageLog.advance d (left b g) p = some node :=
    (away _ _ (different ga.1.1 was)).trans was
  exact verified pages support free base ⟨lo, freshThenRetire hi hb.1.1 kept⟩

end TreeFlow.Lift

namespace TreeFlow.Lift
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {b : Add}

def Correct (a : Branch) (xs : List Item) :=
  childrenValid ((nodes a xs).map Prod.fst) ∧
    ∀ k, k ∈ keys xs → Key a.c k

def Incoming (b : Add) :=
  b.r.left.1.valid ∧ b.y.1.valid ∧ Key b.l.c b.k

private theorem cons {α : Type} {p : α → Prop} {x : α} {xs : List α}
    (ok : p x) (rest : ∀ u, u ∈ xs → p u) : ∀ u, u ∈ x :: xs → p u := by
  intro u h
  cases List.mem_cons.mp h with
  | inl eq => exact eq.symm ▸ ok
  | inr mem => exact rest u mem

private theorem emitValid (new : Incoming b) (i : Nat) (p : Page)
    (xs : List Item) (ok : p.valid) (valid : Correct b.a xs) :
    Correct b.a (b.emit i p xs) := by
  unfold Add.emit
  by_cases eq : i = b.l.i
  · rw [ite_eq_left eq]
    exact ⟨cons (p := Page.valid) new.1 (cons new.2.1 valid.1),
      cons (p := Key b.l.c) new.2.2 valid.2⟩
  rw [ite_eq_right eq]
  exact ⟨cons (p := Page.valid) ok valid.1, valid.2⟩

private theorem tailValid (new : Incoming b) (i : Nat) (ps : List Page)
    (ks : List Bytes) (pages : childrenValid ps)
    (ok : ∀ k, k ∈ ks → Key b.l.c k) : Correct b.a (b.tail i ps ks) := by
  induction ps generalizing ks i with
  | nil => exact ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩
  | cons p ps ih =>
    cases ks with
    | nil => exact ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩
    | cons k ks =>
      have valid := ih (i + 1) ks (fun _ h => pages _ (.tail _ h))
        (fun _ h => ok _ (.tail _ h))
      have output := emitValid new (i + 1) p _ (pages _ (.head _)) valid
      exact ⟨output.1, cons (p := Key b.l.c) (ok _ (.head _)) output.2⟩

theorem fit {d : Directory} {s : Store} (seen : Visited b.l) (base : Base b.l d s)
    (new : Incoming b) (size : Keys b.a.ks) : Fits b.l.c b.parts := by
  let ⟨_, _, present, found, _⟩ := base
  have old : Valid b.l.c s b.l.p (.branch b.a.ps b.a.ks) := present _ _ found
  let ⟨pages, _, _, limit, _, widths, _⟩ := old
  have key (k) (h : k ∈ b.a.ks) : Key b.l.c k := by
    refine ⟨?_, size k h⟩
    intro w eq
    rw [eq] at widths
    exact widths _ h
  have all : Correct b.a b.plan := by
    unfold Add.plan
    cases h : b.a.ps with
    | nil => exact ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩
    | cons p ps =>
      rw [h] at pages
      exact emitValid new 0 p _ (pages _ (.head _))
        (tailValid new _ _ _ (fun _ h => pages _ (.tail _ h)) key)
  let ⟨keys, children⟩ := lengths seen
  refine ⟨?_, ?_, all.1, fun k h => (all.2 k h).1, fun k h => (all.2 k h).2⟩
  · rw [children, keys]
    exact congrArg Nat.succ seen.2.2.1
  · rw [keys]
    exact Nat.le_trans limit (by decide)

theorem insert (pages : PageLog.Law) (packs : PackLaw) : Insert := by
  intro b d s base size child other key
  have seen := visited pages base
  have good := fit seen base ⟨child, other, key⟩ size
  let ⟨k, n⟩ := lengths seen
  have ne := List.length_pos_iff.mp (show 0 < b.parts.keys.length from by
    rw [k]
    exact Nat.succ_pos _)
  have result := packs b.l.c b.parts d s base.1 good ne base.2.1 base.2.2.1
  refine ⟨seen, k, n, good, result, growCall seen, ?_⟩
  intro big
  let ⟨sep, found, _⟩ := result.2.2 big
  exact ⟨sep, found, fun _ _ => promoteCall seen big _ _ sep⟩

theorem law (pages : PageLog.Law) (plans : BranchPlan) (split : BranchSplit) :
    Law :=
  ⟨noSibling pages, pack pages plans split,
    insert pages (pack pages plans split)⟩

end TreeFlow.Lift

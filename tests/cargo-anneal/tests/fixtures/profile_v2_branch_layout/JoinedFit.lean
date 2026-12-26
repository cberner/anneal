-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RepairDropSpec
import Init.Data.List.Lemmas
import Init.Data.List.Nat.TakeDrop
import Neighbors
import JoinedSpec

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {p : Parent} {out : Data}

def keysAt (p : Parent) (out : Data) (i : Nat) :=
  Run body_0 (success out) 47
    (Dispatch.pack (p.initial ++ [(92, .range i p.endKey)]))

def done (p : Parent) (out : Data) := p.finalize out ++ [p.close]

theorem keyLoop (p : Parent) (out : Data) (i : Nat) (ks : List Bytes)
    (len : i + ks.length = p.endKey) :
    keysAt p out i (p.keys i ks ++ done p out) := by
  induction ks generalizing i with
  | nil =>
    have stop := Nat.le_of_eq len.symm
    exact .stop rfl stop (.jump rfl (.call rfl (.call rfl (.jump rfl (.jump rfl
      (.jump rfl (.jump rfl (.jump rfl (.call rfl (.jump rfl
      (.done rfl rfl)))))))))))
  | cons k ks ih =>
    have next : i + 1 + ks.length = p.endKey := by
      rw [Nat.add_right_comm]
      exact len
    have more := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq next))
    have tail := ih _ next
    unfold Parent.keys
    rw [exceptAt]
    by_cases skip : i = p.i
    · rw [ite_eq_left skip]
      exact .more rfl more (.jump rfl (.yes rfl skip (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 92] (tail)))))
    rw [ite_eq_right skip, List.flatten_cons]
    exact .more rfl more (.jump rfl (.no rfl skip (.call rfl (.jump rfl (.call rfl
      (.jump rfl (.trim [1, 2, 3, 5, 32, 36, 92] (tail))))))))

theorem range (p : Parent) (out : Data) (valid : p.Valid) :
    Run body_0 (success out) 29 (Dispatch.pack p.initial)
      (p.a.count :: p.a.count :: (p.keys 0 p.kept ++ done p out)) := by
  have bound := valid.2.2.1
  have one := Nat.not_lt_of_ge (Nat.le_trans (show 1 ≤ 2 by decide) bound)
  have two := Nat.not_lt_of_ge bound
  have size : p.kept.length = p.endKey := by
    rw [Parent.kept, List.length_take, Nat.min_eq_left]
    have eq := valid.2.2.2.1
    unfold Parent.endKey
    rw [eq]
    split
    · exact Nat.sub_le p.a.ks.length 1
    · exact Nat.le_refl _
  have tail := keyLoop p out 0 p.kept ((Nat.zero_add _).trans size)
  unfold keysAt Parent.endKey at tail
  by_cases last : p.i = p.n - 1
  · rw [ite_eq_left last] at tail
    exact .call rfl (.check rfl one (.yes rfl last (.call rfl (.check rfl two
      (.jump rfl (.jump rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 92] (tail)))))))))
  rw [ite_eq_right last] at tail
  exact .call rfl (.check rfl one (.no rfl last (.call rfl (.check rfl one
    (.jump rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 3, 5, 32, 36, 92] (tail)))))))))

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

def childAt (p : Parent) (out : Data) (i : Nat) :=
  Run body_0 (success out) 26
    (Dispatch.pack (p.initial ++ [(51, .range i p.n)]))

noncomputable def remaining (p : Parent) (out : Data) :=
  p.a.count :: p.a.count :: (p.keys 0 p.kept ++ done p out)

theorem childLoop (p : Parent) (out : Data) (i : Nat) (ps : List Page)
    (len : i + ps.length = p.n) (valid : p.Valid) :
    childAt p out i (p.children i ps ++ remaining p out) := by
  induction ps generalizing i with
  | nil =>
    have stop := Nat.le_of_eq len.symm
    exact .stop rfl stop (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36] (range p out valid)))
  | cons q ps ih =>
    have next : i + 1 + ps.length = p.n := by
      rw [Nat.add_right_comm]
      exact len
    have more := Nat.lt_of_succ_le (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_of_eq next))
    have tail := ih _ next
    unfold Parent.children
    rw [exceptAt]
    by_cases skip : i = p.i
    · rw [ite_eq_left skip]
      exact .more rfl more (.jump rfl (.yes rfl skip (.jump rfl
        (.trim [1, 2, 3, 5, 32, 36, 51] (tail)))))
    rw [ite_eq_right skip, List.flatten_cons]
    exact .more rfl more (.jump rfl (.no rfl skip (.call rfl (.jump rfl (.call rfl
      (.jump rfl (.call rfl (.jump rfl
      (.trim [1, 2, 3, 5, 32, 36, 51] (tail))))))))))

theorem drop (p : Parent) (out : Data) (ok : p.Valid) : p.drop out := by
  have run := childLoop p out 0 p.a.ps (Nat.zero_add _) ok
  exact .call rfl (.jump rfl (.call rfl (.call rfl (.call rfl (.call rfl
    (.call rfl (.jump rfl (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 3, 5, 32, 36, 51] (run))))))))))))

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {f : Nat → α → β}

theorem retain {P : α → Prop} {Q : β → Prop}
    (maps : ∀ i x, P x → Q (f i x)) (i j : Nat) (xs : List α)
    (valid : ∀ x, x ∈ xs → P x) :
    ∀ y, y ∈ exceptAt f j i xs → Q y := by
  induction xs generalizing i with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    have rest := ih (i + 1) (fun _ h => valid _ (.tail _ h))
    rw [exceptAt]
    by_cases eq : i = j
    · rw [ite_eq_left eq]
      exact rest
    rw [ite_eq_right eq]
    intro y mem
    cases List.mem_cons.mp mem with
    | inl same => exact same.symm ▸ maps _ _ (valid x (.head _))
    | inr h => exact rest _ h

theorem keptLength (f : Nat → α → β) (i j : Nat) (xs : List α)
    (absent : j < i ∨ i + xs.length ≤ j) :
    (exceptAt f j i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have ne : i ≠ j := by
      cases absent with
      | inl h => exact Nat.ne_of_gt h
      | inr h =>
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (Nat.succ_pos _)) h)
    rw [exceptAt, ite_eq_right ne, List.length_cons, List.length_cons]
    apply congrArg Nat.succ
    apply ih
    cases absent with
    | inl h => exact .inl (Nat.lt_succ_of_lt h)
    | inr h => rw [Nat.add_right_comm]; exact .inr h

theorem removedLength (f : Nat → α → β) (i j : Nat) (xs : List α)
    (lower : i ≤ j) (upper : j < i + xs.length) :
    (exceptAt f j i xs).length + 1 = xs.length := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_le_of_lt upper lower)
  | cons x xs ih =>
    rw [exceptAt, List.length_cons]
    cases Nat.eq_or_lt_of_le lower with
    | inl eq =>
      rw [ite_eq_left eq, keptLength f _ _ _ (.inl (eq ▸ Nat.lt_succ_self _))]
    | inr lt =>
      rw [ite_eq_right (Nat.ne_of_lt lt), List.length_cons]
      have next : j < i + 1 + xs.length := by rw [Nat.add_right_comm]; exact upper
      exact congrArg Nat.succ (ih _ lt next)

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

theorem lengths (p : Parent) (ok : p.Valid) :
    p.without.nodes.length = p.n - 1 ∧ p.without.keys.length = p.n - 2 := by
  have h := ok.2.1
  have nodes := removedLength p.skip 0 p.i p.a.ps (Nat.zero_le _)
    (by rw [Nat.zero_add]; exact h)
  have n : p.n - 1 = p.a.ks.length := by rw [ok.2.2.2.1]; rfl
  have less := Nat.le_sub_one_of_lt h
  refine ⟨?_, ?_⟩
  · change _ = p.a.ps.length - 1
    rw [← nodes]
    rfl
  let f := fun (_ : Nat) (k : Bytes) => k
  change (exceptAt f p.i 0 p.kept).length = _
  by_cases last : p.i = p.n - 1
  · have len : p.kept.length = p.n - 2 := by
      rw [Parent.kept, Parent.endKey, ite_eq_left last, List.length_take]
      apply Nat.min_eq_left
      rw [← n]
      exact Nat.sub_le_sub_left (by decide) _
    have off : 0 + p.kept.length ≤ p.i := by
      rw [Nat.zero_add, len, last]
      exact Nat.sub_le_sub_left (by decide) _
    exact (keptLength f 0 p.i p.kept (.inr off)).trans len
  have len : p.kept.length = p.n - 1 := by
    rw [Parent.kept, Parent.endKey, ite_eq_right last, List.length_take, n,
      Nat.min_self]
  have upper : p.i < 0 + p.kept.length := by
    rw [Nat.zero_add, len]
    exact Nat.lt_of_le_of_ne less last
  have keys := removedLength f 0 p.i p.kept (Nat.zero_le _) upper
  rw [show p.n - 2 = (p.n - 1) - 1 from rfl, ← len, ← keys]
  rfl

theorem validChildren (xs : List Child)
    (valid : ∀ x, x ∈ xs → x.1.valid) : childrenValid (xs.map Prod.fst) := by
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons x xs ih =>
    intro p mem
    cases List.mem_cons.mp mem with
    | inl eq => exact eq.symm ▸ valid x (.head _)
    | inr h => exact ih (fun y hy => valid y (.tail _ hy)) p h

theorem smaller (p : Parent) (ok : p.Valid) : Parts.Fits p.c p.without := by
  let ⟨_, _, two, links, size, children, keys⟩ := ok
  let ⟨count, length⟩ := lengths p ok
  have saved : ∀ k, k ∈ p.without.keys → Grow.Key p.c k :=
    retain (P := Grow.Key p.c) (Q := Grow.Key p.c) (fun _ _ h => h)
      _ _ _ (fun _ h => keys _ ((List.take_sublist _ _).subset h))
  refine ⟨?_, ?_, ?_, fun k h => (saved k h).1, fun k h => (saved k h).2⟩
  · rw [count, length, show p.n - 2 = p.n - 1 - 1 from rfl]
    exact (Nat.sub_add_cancel (show 1 ≤ p.n - 1 from
      Nat.le_sub_of_add_le two)).symm
  · rw [length, links]
    exact Nat.le_trans (Nat.sub_le p.a.ks.length 1) size
  · apply validChildren
    exact retain (P := Page.valid) (Q := fun x : Child => x.1.valid)
      (f := p.skip) (fun _ _ h => h) _ _ _ children

theorem deleted (pages : PageLog.Law) : Deleted := by
  intro p d s h
  have ok := valid pages h
  exact ⟨ok, (lengths p ok).1, finalized pages p.c _ h.1 (smaller p ok),
    fun out => drop p out ok, verified pages h.1 h.2.1 h.2.2.1
      ⟨⟨_, h.2.2.2.1⟩, trivial⟩⟩

end TreeFlow.Repair

namespace TreeFlow.Repair
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Grow BuilderBudget

variable {p : Parent} {x : Joined}

theorem intervalSize (f : Nat → α) (i n : Nat) : (interval f i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (i + 1))

theorem inside {P : α → Prop} {f : Nat → α} {i n limit : Nat}
    (h : ∀ j, j < limit → P (f j)) (bound : i + n ≤ limit) :
    ∀ y, y ∈ interval f i n → P y := by
  induction n generalizing i with
  | zero => exact fun _ h => nomatch h
  | succ n ih =>
    intro y mem
    cases List.mem_cons.mp mem with
    | inl eq =>
      rw [eq]
      exact h _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) bound)
    | inr later =>
      exact ih (i := i + 1) (by rw [Nat.add_right_comm]; exact bound) y later

theorem each {P : α → Prop} {l r : List α} (a : ∀ z, z ∈ l → P z)
    (b : ∀ z, z ∈ r → P z) : ∀ z, z ∈ l ++ r → P z :=
  fun z h => (List.mem_append.mp h).elim (a z) (b z)

theorem ends (h : p.Adjacent) :
    p.low + 2 + p.beyond = p.n ∧ p.high + p.beyond = p.n - 1 := by
  have ok : p.high + 1 + p.beyond = p.n := Nat.add_sub_of_le h.both
  exact ⟨by rw [h.consecutive] at ok; exact ok,
    (show p.high + p.beyond + 1 = p.n by rw [Nat.add_right_comm, ok]) ▸ rfl⟩

theorem dimensions (h : p.Adjacent) (x : Joined) :
    (p.rebuilt x).nodes.length ≤ p.n ∧
    (p.rebuilt x).nodes.length = (p.rebuilt x).keys.length + 1 := by
  have eq := (ends h).1
  unfold Parent.rebuilt
  dsimp only
  simp only [List.length_append, intervalSize]
  cases x with
  | one q =>
    exact ⟨Nat.le_trans (Nat.add_le_add_right (Nat.le_succ _) _) (Nat.le_of_eq eq),
      Nat.add_right_comm _ 1 _⟩
  | two q k y => exact ⟨Nat.le_of_eq eq, Nat.add_right_comm (p.low + 1) 1 _⟩

private theorem entries {c : Config} (good : x.Good c) :
    (∀ z, z ∈ x.nodes → z.1.valid) ∧ (∀ k, k ∈ x.keys → Key c k) := by
  cases x with
  | one y =>
    exact ⟨fun z h => (List.mem_singleton.mp h).symm ▸ good,
      fun _ h => nomatch h⟩
  | two y k z =>
    refine ⟨?_, fun u h => (List.mem_singleton.mp h).symm ▸ good.2.1⟩
    intro u mem
    cases List.mem_cons.mp mem with
    | inl eq => exact eq.symm ▸ good.1
    | inr tail => exact (List.mem_singleton.mp tail).symm ▸ good.2.2

theorem joined (pages : PageLog.Law) : JoinLaw := by
  intro p support h x good
  have children (i) (pos : i < p.n) : (p.node i).1.valid := (h.reads.1 i pos).2
  have keys (i) (pos : i < p.n - 1) : Key p.c (p.key i) := (h.reads.2 i pos).2
  have top : 0 + p.low ≤ p.n - 1 := by
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_sub_one_of_lt h.valid.2.1)
  have size := ends h
  have keyOk : ∀ k, k ∈ (p.rebuilt x).keys → Key p.c k :=
    each (each (inside keys top) (entries good).2)
      (inside keys (Nat.le_of_eq size.2))
  let ⟨count, shape⟩ := dimensions h x
  refine ⟨count, finalized pages _ _ support
    ⟨shape, ?_, validChildren _ ?_, fun k mem => (keyOk _ mem).1,
     fun k mem => (keyOk _ mem).2⟩⟩
  · rw [shape, h.valid.2.2.2.1] at count
    exact Nat.le_trans (Nat.le_of_succ_le_succ count) h.valid.2.2.2.2.1
  · exact each (each (inside children (Nat.le_trans top (Nat.sub_le _ _)))
      (entries good).1) (inside children (Nat.le_of_eq (Nat.add_sub_of_le h.both)))

end TreeFlow.Repair

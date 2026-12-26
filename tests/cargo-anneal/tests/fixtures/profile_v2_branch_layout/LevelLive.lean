-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LevelBuildSpec
import TailLayout
import LeafMore
import LevelFeed
import TreeEffect
import LevelLiveSpec

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {all : List Arm} {i j start n : Nat} {out : Data}
  {rest : List Event} {rs : List Data} {front : List (List Arm)}
  {a b : List Arm}

theorem unchanged (one : 1 ≤ rs.length)
    (last : rs[rs.length - 1]? = some (.range i (i + n))) (many : n ≠ 1)
    (next : prepared c all rs out rest) :
    ready c all rs out rest := by
  have low := Nat.not_lt_of_ge one
  have no : i + n - i ≠ 1 := by rw [Nat.add_sub_cancel_left]; exact many
  refine .jump rfl (.check rfl low (.index rfl last (.jump rfl (.no rfl no
    (.jump rfl (.jump rfl (.trim [1, 2, 10] ?_)))))))
  exact next

def revisit (c : Config) (all : List Arm) (rs : List Data)
    (i j n : Nat) (out : Data) :=
  Run body_124 out 52 (Dispatch.pack
    [(1, helper c), (2, vector all), (10, .vector rs),
     (89, .range j n), (97, .range i j), (108, .word (j - i)), (110, .word 65535)])

theorem reconsider (one : b.length = 1)
    (next : revisit c all (ranges 0 front) front.flatten.length
      (front.flatten.length + a.length)
      (front.flatten.length + a.length + b.length) out rest) :
    ready c all (ranges 0 (front ++ [a,b])) out (trimCall front a b :: rest) := by
  let ⟨many, last, prev⟩ := Packing.tailAt front a b
  have low := Nat.not_lt_of_ge (Nat.le_trans (by decide : 1 ≤ 2) many)
  have two := Nat.not_lt_of_ge many
  have yes : front.flatten.length + a.length + b.length -
      (front.flatten.length + a.length) = 1 := (Nat.add_sub_cancel_left _ _).trans one
  refine .jump rfl (.check rfl low (.index rfl last (.jump rfl (.yes rfl yes
    (.jump rfl (.yes rfl many (.jump rfl (.check rfl low (.index rfl last
    (.jump rfl (.jump rfl (.check rfl two (.index rfl prev (.jump rfl
    (.call rfl (.jump rfl (.jump rfl
    (.trim [1, 2, 10, 89, 97, 108, 110] ?_))))))))))))))))))
  exact next

theorem join (room : rs.length < 2 ^ 63) (fits : ¬65535 < j - i)
    (next : prepared c all (rs ++ [.range i n]) out rest) :
    revisit c all rs i j n out rest := by
  refine .no rfl fits (.check rfl room (.jump rfl (.jump rfl
    (.trim [1, 2, 10] ?_))))
  exact next

theorem lend (room : rs.length + 1 < 2 ^ 63) (full : 65535 < j - i)
    (next : prepared c all (rs ++ [.range i (j - 1), .range (j - 1) n]) out rest) :
    revisit c all rs i j n out rest := by
  have start : 1 ≤ j := Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 65536) full)
    (Nat.sub_le _ _)
  have yes := Nat.not_lt_of_ge start
  have space := Nat.lt_trans (Nat.lt_succ_self _) room
  have second : (rs ++ [Data.range i (j - 1)]).length < 2 ^ 63 := by
    rw [List.length_append]
    exact room
  refine .yes rfl full (.check rfl yes (.check rfl space (.check rfl second
    (.jump rfl (.jump rfl (.trim [1, 2, 10] ?_))))))
  have eq := List.append_assoc rs [Data.range i (j - 1)] [Data.range (j - 1) n]
  rw [← show rs ++ [Data.range i (j - 1)] ++ [Data.range (j - 1) n] =
    rs ++ [.range i (j - 1), .range (j - 1) n] from eq] at next
  exact next

end TreeFlow.Level

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {all xs ys : List Arm} {x y : Arm} {i n : Nat}
  {out : Data} {rest : List Event} {front groups : List (List Arm)}
  {a b : List Arm}

theorem repairPair (front : List (List Arm)) (a b : List Arm) :
    Splice.repairTail (front ++ [a,b]) = front ++ Splice.repairTail [a,b] := by
  induction front with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, List.cons_append, ← ih]
    match xs with
    | [] => rfl
    | [y] => rfl
    | y :: z :: ys => rfl

theorem donate (one : b.length = 1) (full : 65535 < a.length)
    (room : (Splice.repairTail (front ++ [a,b])).length < 2 ^ 63)
    (next : prepared c all (ranges 0 (Splice.repairTail (front ++ [a,b]))) out rest) :
    ready c all (ranges 0 (front ++ [a,b])) out (trimCall front a b :: rest) := by
  rw [repairPair, Splice.repairTail, ite_eq_left one, ite_eq_left full] at room next
  rw [List.length_append] at room
  have space : (ranges 0 front).length + 1 < 2 ^ 63 := by
    rw [Packing.rangeCount]
    exact Nat.lt_trans (Nat.lt_succ_self _) room
  have pos : 1 ≤ a.length := Nat.le_trans (by decide : 1 ≤ 65536) full
  apply reconsider one
  apply lend space (by rw [Nat.add_sub_cancel_left]; exact full)
  rw [Packing.rangeApp, Nat.zero_add, Packing.ranges, Packing.ranges,
    Packing.ranges, List.length_take_of_le (Nat.sub_le _ _),
    List.length_append, List.length_drop, ← Nat.add_assoc,
    Nat.sub_sub_self pos, Nat.add_assoc _ (a.length - 1), Nat.sub_add_cancel pos] at next
  rw [Nat.add_sub_assoc pos]
  exact next

theorem combine (one : b.length = 1) (fits : ¬65535 < a.length)
    (room : (Splice.repairTail (front ++ [a,b])).length < 2 ^ 63)
    (next : prepared c all (ranges 0 (Splice.repairTail (front ++ [a,b]))) out rest) :
    ready c all (ranges 0 (front ++ [a,b])) out (trimCall front a b :: rest) := by
  rw [repairPair, Splice.repairTail, ite_eq_left one, ite_eq_right fits] at room next
  rw [List.length_append] at room
  have space : (ranges 0 front).length < 2 ^ 63 := by
    rw [Packing.rangeCount]
    exact Nat.lt_trans (Nat.lt_succ_self _) room
  apply reconsider one
  apply join space (by rw [Nat.add_sub_cancel_left]; exact fits)
  rw [Packing.rangeApp, Nat.zero_add, Packing.ranges, Packing.ranges,
    List.length_append, ← Nat.add_assoc] at next
  exact next

theorem tweak (h : Inputs c all) (flat : (Splice.repairTail groups).flatten = all)
    (many : ∀ xs, xs ∈ Splice.repairTail groups → 2 ≤ xs.length) :
    ∃ es, Tweak groups es ∧ ∀ out rest,
      prepared c all (ranges 0 (Splice.repairTail groups)) out rest →
      ready c all (ranges 0 groups) out (es ++ rest) := by
  have size := Packing.countLimit (Splice.repairTail groups) (fun xs mem =>
    List.length_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) (many xs mem)))
  rw [flat] at size
  have room := Nat.lt_of_le_of_lt size h.small
  by_cases two : 2 ≤ groups.length
  · obtain ⟨front, a, b, eq⟩ := Packing.lastPair groups two
    subst groups
    by_cases one : b.length = 1
    · refine ⟨_, .fix front a b one, ?_⟩
      intro out rest next
      by_cases full : 65535 < a.length
      · exact donate one full room next
      · exact combine one full room next
    · refine ⟨[], .same front a b one, ?_⟩
      intro out rest next
      rw [repairPair, Splice.repairTail, ite_eq_right one] at next
      let ⟨pos, last, _⟩ := Packing.tailAt front a b
      exact unchanged (Nat.le_trans (by decide : 1 ≤ 2) pos) last one next
  · match groups with
    | [] =>
      have no : ([] : List Arm) = all := flat
      exact False.elim (Nat.not_lt_of_ge h.many (no ▸ (by decide : 0 < 2)))
    | [a] =>
      have long := many a (.head _)
      refine ⟨[], .one a, ?_⟩
      intro out rest next
      exact unchanged (i := 0) (n := a.length) (Nat.le_refl 1) rfl
        (Nat.ne_of_gt long) next
    | a :: b :: rest =>
      exact False.elim (two (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

end TreeFlow.Level

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {all xs pre post : List Arm} {x : Arm} {out : Data}
  {rest : List Event} {ds rs : List Data} {groups : List (List Arm)} {k : Nat}
  {gs : Packing.Supply} {p : Page}

theorem each (small : all.length < 2 ^ 63) (eq : all = pre ++ xs ++ post)
    (many : 2 ≤ xs.length) (room : ds.length < rs.length)
    (take : k < rs.length)
    (get : rs[k]? = some (.range pre.length (pre.length + xs.length)))
    (next : loop c all rs (ds ++ [elem (formed xs p)]) (k + 1) out rest) :
    loop c all rs ds k out (.call Site.keyWidth [] (width c.keyWidth) ::
      Branch.create c xs.length :: (xs.map enqueue ++
        (giveKeys xs.dropLast ++ (Branch.build p ++ owned (right xs).k :: rest)))) := by
  have live := Nat.lt_of_lt_of_le (by decide : 0 < 2) many
  have low := Nat.lt_of_lt_of_le live (Nat.le_add_left xs.length pre.length)
  have ne := List.length_pos_iff.mp live
  have keyAt : all = pre ++ xs.dropLast ++ (right xs :: post) := by
    rw [List.append_assoc, ← List.singleton_append, ← List.append_assoc xs.dropLast,
      toRight ne, ← List.append_assoc]
    exact eq
  have count : 0 + xs.dropLast.length = xs.length - 1 := by
    rw [Nat.zero_add, List.length_dropLast]
  exact create take get (addChildren small (entryAt eq) (Nat.zero_add _)
    (toKeys live (addKeys small (entryAt keyAt) count
      (made room low (previous eq ne rfl) next))))

theorem pack (small : all.length < 2 ^ 63) (eq : all = pre ++ groups.flatten)
    (many : ∀ xs, xs ∈ groups → 2 ≤ xs.length)
    (span : rs.drop k = ranges pre.length groups) (count : ds.length = k) :
    loop c all rs ds k
      (success (.buffer rs.length (ds ++ (promote gs k groups).map elem)))
      (send c gs k groups) := by
  induction groups generalizing k ds pre with
  | nil =>
    change loop _ _ _ _ _ (success (.buffer rs.length (ds ++ []))) []
    rw [List.append_nil]
    exact endAt (List.drop_eq_nil_iff.mp span)
  | cons xs more ih =>
    rw [List.flatten_cons, ← List.append_assoc] at eq
    rw [Packing.ranges] at span
    let ⟨take, get, later⟩ := Packing.current span
    have room := Nat.lt_of_le_of_lt (Nat.le_of_eq count) take
    rw [promote, List.map_cons, send]
    refine each small eq (many _ (.head _)) room take get ?_
    have newer : (ds ++ [elem (formed xs (gs k).p)]).length = k + 1 := by
      rw [List.length_append, count]; rfl
    have step := ih eq (fun x m => many x (.tail _ m))
      (by rw [List.length_append]; exact later) newer
    rw [List.append_assoc] at step
    exact step

theorem promoted (gs : Packing.Supply) (k : Nat) (groups : List (List Arm)) :
    (promote gs k groups).length = groups.length := by
  induction groups generalizing k with
  | nil => rfl
  | cons x xs ih => rw [promote, List.length_cons, ih, List.length_cons]

theorem build (h : Inputs c all) (branch : Splice.BranchLaw) : Build c all gs := by
  unfold Build
  intro plan
  obtain ⟨flat, sized⟩ := branch c all h.many
  have many : ∀ xs, xs ∈ plan → 2 ≤ xs.length := fun xs m => (sized xs m).1
  obtain ⟨es, change, applyTail⟩ := tweak h flat many
  refine ⟨es, change, scanPlan h (applyTail _ _ (initiate ?_))⟩
  have built := pack (c := c) (groups := plan) (gs := gs) (pre := []) (ds := []) (k := 0)
    (rs := ranges 0 plan) h.small flat.symm many rfl rfl
  have same : (ranges 0 plan).length = (promote gs 0 plan).length := by
    rw [Packing.rangeCount, promoted]
  have eq : (success (.buffer (ranges 0 plan).length ((promote gs 0 plan).map elem))) =
      success (vector (promote gs 0 plan)) := by rw [same]; rfl
  rw [← eq]
  exact built

end TreeFlow.Level

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {all xs : List Arm} {groups : List (List Arm)}
  {a : List Arm} {k : Nat} {gs : Packing.Supply} {p : Page}

theorem reserve {d : Directory} (grants : Grants c gs d k groups)
    (allowed : ∀ xs, xs ∈ groups →
      BranchGrant c (xs.map Arm.p) (xs.dropLast.map Arm.key)) :
    Prepared c d (writes gs k groups) := by
  induction groups generalizing d k with
  | nil => trivial
  | cons xs groups ih =>
    let ⟨⟨fresh, buffer⟩, ends, more⟩ := grants
    refine ⟨allowed xs (.head _) _ _ _ _ fresh buffer ends, ?_⟩
    exact ih more (fun _ m => allowed _ (.tail _ m))

theorem smaller (enough : 2 ≤ all.length) (flat : groups.flatten = all)
    (many : ∀ xs, xs ∈ groups → 2 ≤ xs.length) :
    groups.length < all.length := by
  subst all
  cases groups with
  | nil => exact False.elim (Nat.not_lt_of_ge enough (by decide : 0 < 2))
  | cons a more =>
    have tail := Packing.countLimit more (fun _ h => List.length_pos_iff.mp
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) (many _ (.tail a h))))
    rw [List.length_cons, List.flatten_cons, List.length_append, Nat.add_comm]
    exact Nat.add_lt_add_of_lt_of_le (many _ (.head _)) tail

theorem law (pages : PageLog.Law) (branch : PageLog.BranchSplice)
    (packing : Splice.BranchLaw) : Law := by
  refine ⟨fun _ => bound, ?_⟩
  intro c xs h plan
  obtain ⟨flat, sized⟩ := packing c xs h.many
  refine ⟨flat, sized, ?_⟩
  intro gs
  have reduce := smaller h.many flat (fun _ m => (sized _ m).1)
  refine ⟨build h packing, promoted gs 0 plan, reduce, ?_⟩
  intro d s support free base grants
  have allowed := branch c xs support.1 h.limits h.pages h.fixed h.many
  exact verified pages support free base (reserve grants allowed)

end TreeFlow.Level

namespace TreeFlow.Level
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open BuilderBudget
open Splice (Arm)
open Packing (ranges)

variable {c : Config} {xs ys : List Arm} {x y : Arm} {rest : List Event}
  {groups : List (List Arm)} {a b : List Arm} {k : Nat} {gs : Packing.Supply}
  {p : Page}

theorem complete (h : Complete xs) : Known xs :=
  fun _ m => h _ (List.dropLast_subset _ m)

theorem appendSound (a : Sound c xs) (b : Sound c ys) :
    Sound c (xs ++ ys) := by
  intro x m
  exact (List.mem_append.mp m).elim (a x) (b x)

theorem appendKnown (a : Complete xs) (b : Known ys) : Known (xs ++ ys) := by
  cases ys with
  | nil => rw [List.append_nil]; exact complete a
  | cons y ys =>
    intro x m
    rw [List.dropLast_append_cons] at m
    exact (List.mem_append.mp m).elim (a x) (b x)

theorem appendComplete (a : Complete xs) (b : Complete ys) :
    Complete (xs ++ ys) := by
  intro x m
  exact (List.mem_append.mp m).elim (a x) (b x)

theorem origin {α β} {f : α → β} {xs : List α} {v : β}
    (m : v ∈ xs.map f) : ∃ x, x ∈ xs ∧ f x = v := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    rw [List.map_cons] at m
    cases m with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ h =>
      obtain ⟨y, mem, eq⟩ := ih h
      exact ⟨y, .tail _ mem, eq⟩

theorem presentKey (h : Live c xs) (key : Bytes) (m : key ∈ xs.dropLast.map Arm.key) :
    Grow.Key c key := by
  obtain ⟨x, inside, rfl⟩ := origin m
  exact (h.sound x (List.dropLast_subset _ inside)).2 _ (h.known x inside)

theorem inputs (h : Live c xs) (many : 2 ≤ xs.length) : Inputs c xs := by
  refine ⟨many, h.small, h.known, fun key m => (presentKey h key m).2,
    ?_, fun key m => (presentKey h key m).1⟩
  intro q m
  obtain ⟨x, inside, rfl⟩ := origin m
  exact (h.sound x inside).1

theorem existsGroup {α} {gs : List (List α)} (ne : gs ≠ [])
    (many : ∀ xs, xs ∈ gs → 2 ≤ xs.length) : gs.flatten ≠ [] := by
  have enough := Packing.countLimit gs (fun xs m => List.length_pos_iff.mp
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) (many xs m)))
  exact List.length_pos_iff.mp (Nat.lt_of_lt_of_le (List.length_pos_iff.mpr ne) enough)

theorem carried {d : Directory} (sized : ∀ xs, xs ∈ groups → 2 ≤ xs.length)
    (grants : Grants c gs d k groups) (sound : Sound c groups.flatten)
    (known : Known groups.flatten) :
    Sound c (promote gs k groups) ∧ Known (promote gs k groups) := by
  induction groups generalizing d k with
  | nil => exact ⟨(fun _ h => nomatch h), fun _ h => nomatch h⟩
  | cons xs more ih =>
    let ⟨⟨_, buffer⟩, _, rest⟩ := grants
    have live := List.length_pos_iff.mp (Nat.lt_of_lt_of_le
      (by decide : 0 < 2) (sized _ (.head _)))
    have last : right xs ∈ xs := by
      have pos : right xs ∈ xs.dropLast ++ [right xs] :=
        List.mem_append.mpr (.inr (.head _))
      rw [toRight live] at pos
      exact pos
    rw [List.flatten_cons] at sound known
    have h := sound (right xs) (List.mem_append.mpr (.inl last))
    have tail : ∀ group, group ∈ more → 2 ≤ group.length :=
      fun _ m => sized _ (.tail _ m)
    have sub := List.sublist_append_right xs more.flatten
    obtain ⟨valid, keys⟩ := ih tail rest (fun _ m => sound _ (sub.subset m))
      (fun _ m => known _ ((SpliceBranches.omitLast sub).subset m))
    rw [promote]
    constructor
    · intro a m
      cases m with
      | head => exact ⟨buffer.valid, h.2⟩
      | tail _ m => exact valid _ m
    · by_cases empty : more = []
      · subst more
        exact fun _ m => nomatch m
      have full : (right xs).k = some (right xs).key := by
        apply known
        rw [List.dropLast_append_of_ne_nil (existsGroup empty tail)]
        exact List.mem_append.mpr (.inl last)
      apply appendKnown (xs := [formed xs (gs k).p]) _ keys
      intro a m
      cases List.eq_of_mem_singleton m
      exact full

theorem progress (law : Law) : Progress := by
  intro c d s xs gs support free base live many grants
  obtain ⟨flat, sized, result⟩ := law.2 c xs (inputs live many)
  obtain ⟨trace, length, fewer, ok⟩ := result gs
  have eq : (batches c xs).flatten = xs := flat
  obtain ⟨sound, known⟩ := carried (fun _ m => (sized _ m).1)
    grants (eq.symm ▸ live.sound) (eq.symm ▸ live.known)
  have short : (parents c xs gs).length < xs.length := length.symm ▸ fewer
  refine ⟨trace, ok d s support free base grants,
    ⟨?_, Nat.lt_trans short live.small, sound, known⟩, short⟩
  apply List.length_pos_iff.mp
  unfold parents
  rw [length]
  exact List.length_pos_iff.mpr (fun nil => live.one (flat.symm.trans
    (congrArg List.flatten nil)))

end TreeFlow.Level

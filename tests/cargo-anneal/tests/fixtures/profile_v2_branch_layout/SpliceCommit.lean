-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceLog
import SpliceRunSpec

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {p : Page} {node : Node}
  {xs : List Arm} {x : Arm} {n : Nat}

theorem single (live : Level.Live c xs) (stop : ¬1 < xs.length) :
    ∃ x, xs = [x] ∧ x.p.valid := by
  cases xs with
  | nil => exact False.elim (live.one rfl)
  | cons x xs =>
    cases xs with
    | nil => exact ⟨x, rfl, (live.sound _ (.head _)).1⟩
    | cons => exact False.elim (stop (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.zero_le _))))

theorem rise (pages : PageLog.Law) (law : Level.Law) : Rise := by
  intro c d s place n xs support free base live fuel space
  induction n generalizing xs d s with
  | zero =>
    exact False.elim (Nat.not_le_of_lt (List.length_pos_iff.mpr live.one) fuel)
  | succ n ih =>
    rw [climb]
    by_cases run : 1 < xs.length
    · rw [ite_eq_left run]
      let ⟨grants, later⟩ := space run
      let ⟨build, checked, safe, less⟩ :=
        Level.progress law c d s xs (place n) support free base live run grants
      obtain ⟨db, _, _, saved, valid⟩ := next checked
      have enough := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le less fuel)
      obtain ⟨inner, one, result, retained⟩ := ih _ db _ valid saved safe enough later
      refine ⟨fun _ => ⟨Level.inputs live run, build, inner⟩, one,
        verified pages support free base (combine checked.1 result.1), ?_⟩
      intro p node found
      have keep := freshSteps found grants
      exact untouched keep (retained p node ((preserved keep).trans found))
    · rw [ite_eq_right run]
      exact ⟨fun h => False.elim (run h), single live run,
        verified pages support free base trivial, fun _ _ _ _ h => nomatch h⟩

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {p q : Page} {xs ys : List Arm} {x : Arm} {n i : Nat}
  {ps : List Page} {rest : List Event} {old : Data} {delta count : Nat}
  {root : Page} {gone : List Page}

def route (p : Page) (n : Nat) :=
  Path body_13 (fun _ => False)
    (stores body_13 119 126 (success unit) (present (header p 999 n)))

def rootLoop (c : Config) (xs : List Arm) (gone : List Page)
    (count delta : Nat) (old : Data) (root : Page) :=
  route root (count + delta) 96 (Dispatch.pack
    [(1, helper c), (4, .word delta), (17, .word count), (30, Level.vector xs),
     (61, .vector (gone.map num)), (1000, old)])

def dispose (c : Config) (gone : List Page) (i : Nat) (p : Page) (n : Nat) :=
  route p n 111 (Dispatch.pack
    [(1, helper c), (61, .vector (gone.map num)),
     (205, .range i (gone.map num).length), (1000, present (header p 999 n))])

theorem releaseAll (atEnd : (gone.map num).drop i = ps.map num) :
    dispose c gone i p n (ps.map (released c)) := by
  induction ps generalizing i with
  | nil =>
    have stop := List.drop_eq_nil_iff.mp atEnd
    exact .stop rfl stop (.jump rfl (.jump rfl (.jump rfl
      (.jump rfl (.cut ⟨rfl, _, _, rfl, rfl, rfl⟩)))))
  | cons q ps ih =>
    rw [List.map_cons] at atEnd
    obtain ⟨take, get, next⟩ := Packing.current atEnd
    refine .more rfl take (.jump rfl (.index rfl get (.call rfl (.jump rfl
      (.trim [1, 61, 205, 1000] ?_)))))
    exact ih next

theorem install (safe : count + delta < 2^64) :
    rootLoop c [x] gone count delta old x.p
      (setRoot x.p 999 (count + delta) :: gone.map (released c)) := by
  have stop : ¬1 < ([x].map Level.elem).length := Nat.lt_irrefl 1
  have get : ([x].map Level.elem)[0]? = some (Level.elem x) := rfl
  have fits := Nat.not_le_of_lt safe
  refine .jump rfl (.no rfl stop (.index rfl get (.check rfl fits (.call rfl
    (.jump rfl (.jump rfl (.jump rfl (.trim [1, 61, 205, 1000] ?_))))))))
  exact releaseAll (gone := gone) (i := 0) rfl

theorem ascend (run : 1 < xs.length)
    (next : rootLoop c ys gone count delta old p rest) :
    rootLoop c xs gone count delta old p (Repack.packNodes c xs ys :: rest) := by
  have test : 1 < (xs.map Level.elem).length := by rw [List.length_map]; exact run
  refine .jump rfl (.yes rfl test (.call rfl (.jump rfl (.jump rfl (.jump rfl
    (.jump rfl (.jump rfl (.trim [1, 4, 17, 30, 61, 1000] ?_))))))))
  exact next

end TreeFlow.SpliceRun

namespace TreeFlow.SpliceRun
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

open Repair Grow
open Splice (Arm)
open Packing (Supply)
open Repack (Compact)

variable {c : Config} {d : Directory} {s : Store} {p q : Page} {node : Node}
  {xs : List Arm} {x : Arm} {n : Nat} {ps : List Page} {old : Data}
  {delta count : Nat} {gone : List Page}

theorem installAll {place : Supplies} (safe : count + delta < 2^64)
    (last : (climb c place n xs).nodes = [x]) :
    rootLoop c xs gone count delta old x.p
      ((climb c place n xs).events ++
        setRoot x.p 999 (count + delta) :: gone.map (released c)) := by
  induction n generalizing xs with
  | zero =>
    change xs = [x] at last
    subst xs
    exact install safe
  | succ n ih =>
    rw [climb] at last ⊢
    by_cases more : 1 < xs.length
    · rw [ite_eq_left more] at last ⊢
      exact ascend more (ih last)
    · rw [ite_eq_right more] at last ⊢
      change xs = [x] at last
      subst xs
      exact install safe

def Held (d : Directory) (ps : List Page) :=
  ∀ p, p ∈ ps → ∃ node, d p = some node

theorem retiring (live : Held d ps) (unique : ps.Nodup) :
    Prepared c d (ps.map retire) := by
  induction ps generalizing d with
  | nil => trivial
  | cons p ps ih =>
    have tail : Held (PageLog.advance d (retire p)) ps := by
      intro q m
      obtain ⟨node, present⟩ := live q (.tail _ m)
      cases unique with
      | cons ne _ => exact ⟨node, (away _ _ (Ne.symm (ne q m))).trans present⟩
    cases unique with
    | cons _ distinct => exact ⟨live p (.head _), ih tail distinct⟩

theorem finish {place : Supplies} (pages : PageLog.Law) (level : Level.Law)
    (support : Supported c) (free : Disjoint d) (base : Present c s d)
    (live : Level.Live c xs) (space : Space c place xs.length xs d)
    (held : Held d gone) (distinct : gone.Nodup) (safe : count + delta < 2 ^ 64)
    (old : Data) :
    let t := climb c place xs.length xs
    Levels c place xs.length xs ∧
    (∃ x, t.nodes = [x] ∧ x.p.valid ∧
      rootLoop c xs gone count delta old x.p
        (t.events ++ setRoot x.p 999 (count + delta) :: gone.map (released c))) ∧
    Verified c d s (t.writes ++ gone.map retire) := by
  intro t
  let ⟨checked, ⟨x, last, valid⟩, done, kept⟩ :=
    rise pages level _ _ _ _ _ _ support free base live (Nat.le_refl _) space
  have retained : Held (final d t.writes) gone := by
    intro p m
    obtain ⟨node, found⟩ := held p m
    exact ⟨node, (preserved (kept p node found)).trans found⟩
  exact ⟨checked, ⟨x, last, valid, installAll safe last⟩,
    verified pages support free base (combine done.1 (retiring retained distinct))⟩

end TreeFlow.SpliceRun

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushFrameSpec
import Init.RCases

namespace TableProgress

-- Expose only the live registers at a join, while retaining the original
-- values of all other registers. This is pointwise equality, not a rule
-- that can discard cleanup flags or elide intervening effects.
namespace Frame
open Dispatch (Data Regs put)

abbrev Slots := List (Nat × Data)

def Holds (s : Regs) : Slots → Prop
  | [] => True
  | (i, v) :: xs => s i = some v ∧ Holds s xs

def restore (s : Regs) : Slots → Regs
  | [] => s
  | (i, v) :: xs => put (restore s xs) i (some v)

theorem expose {s : Regs} {xs : Slots} (live : Holds s xs) :
    ∀ i, s i = restore s xs i := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons p xs ih =>
    rcases p with ⟨j, v⟩
    have ⟨here, more⟩ := live
    intro i
    rw [restore, put]
    split
    · subst i; exact here
    exact ih more i

theorem owner (v : Data) {s : Regs} (h : s 1 = some v) :
    ∀ i, s i = put s 1 (some v) i := expose (xs := [(1, v)]) ⟨h, trivial⟩

end Frame

end TableProgress

namespace TableProgress.Flush
open Spec Point TableApi
open Dispatch (Data unit)

theorem ready (r) : Ready r := by
  rcases r with ⟨d, _, _, _, _⟩
  cases d <;> rfl

theorem idle (a pos r q) : Idle a pos r q := by
  refine ⟨⟨rfl, .done 12 rfl rfl⟩, ⟨rfl, .yes 8 rfl rfl (.done 15 rfl rfl)⟩, ?_⟩
  exact fun _ => ⟨rfl, .done 9 rfl rfl⟩

open Dispatch (Regs)
open TreeFlow (boolean)

def saved (r : Pending) := if r.descending then present (.bytes r.edge.1) else absent

private def live (a : Owner) (r : Pending) (z : End) : Frame.Slots :=
  [(1, a.editor (state absent absent false)), (2, boolean z.reseek), (14, r.box),
   (23, saved r), (27, r.resume), (32, Buffer.handle), (130, .word 1),
   (131, .word 0), (132, .word 0)]

private def finish (a : Owner) (u : Install) (c : Config) (p : Option Place) (r : Pending) (z : End) :=
  a.setup c :: splice c p r.count z.install u :: (z.after (u.apply a) r.gap ++ [dropBox r])

private def Rest (a : Owner) (z : End) (pc : Nat) (s : Regs) (past es : List Event) :=
  Written .flushInsert z.result (z.post a)
    ⟨[], List.reverseAux es past⟩ pc s ⟨es.map Event.result, past⟩

private theorem stop (a u c p r z) (s : Regs) (past : List Event)
    (liveNow : Frame.Holds s ((33, prior p) :: live a r z)) :
    Rest (u.apply a) z 30 s past (finish a u c p r z) := by
  refine .same (Frame.expose liveNow) ?_
  rcases r with ⟨d, opening, prev, edge, count⟩
  cases z with
  | finished => exact .done 27 rfl rfl
  | rejected =>
    refine .more 10 rfl ?_
    exact .done 25 rfl rfl
  | moved pos =>
    cases d <;> refine .more 10 rfl ?_ <;>
      refine .same (Frame.owner ((u.apply a).editor (state absent absent false)) rfl) ?_
    · refine .more 9 rfl ?_; exact .done 9 rfl rfl
    · refine .more 7 rfl ?_; exact .done 9 rfl rfl
  | denied =>
    cases d <;> refine .more 10 rfl ?_ <;>
      refine .same (Frame.owner ((u.apply a).editor (state absent absent false)) rfl) ?_
    · refine .more 11 rfl ?_; exact .done 12 rfl rfl
    · refine .more 9 rfl ?_; exact .done 12 rfl rfl

private def placed (a : Owner) (p : Option Place) (r : Pending) (z : End) : Frame.Slots :=
  (34, position p) :: (28, boolean r.descending) :: live a r z

private theorem collect (a u c p r z) (s : Regs) (past : List Event)
    (liveNow : Frame.Holds s (placed a p r z)) :
    Rest (u.apply a) z 14 s past (load c r.descending p ++ finish a u c p r z) := by
  refine .same (Frame.expose liveNow) ?_
  cases p with
  | none =>
    refine .more 3 rfl ?_
    exact stop a u c none r z _ past ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  | some p =>
    let after := List.reverseAux (load c r.descending (some p)) past
    rcases r with ⟨d, opening, prev, edge, count⟩
    cases d <;> refine .more 8 rfl ?_
    · refine .more 7 rfl ?_
      exact stop a u c (some p) ⟨false, opening, prev, edge, count⟩ z _ after
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    · refine .same (Frame.expose (xs :=
        (34, p.pos) :: live a ⟨true, opening, prev, edge, count⟩ z)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩) ?_
      refine .more 4 rfl ?_
      refine .more 4 rfl ?_
      exact stop a u c (some p) ⟨true, opening, prev, edge, count⟩ z _ after
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem applied (a u c p r z) (live : r.count ≠ 0) : Applied a u c p r z := by
  let past := [Event.mk .buffered [r.body] r.peek]
  rcases r with ⟨d, opening, prev, edge, count⟩
  cases p <;> cases d <;> refine ⟨rfl, .no 8 rfl live ?_⟩ <;> refine .more 4 rfl ?_
  · refine collect a u c none ⟨false, opening, prev, edge, count⟩ z _ past ?_
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · refine collect a u c none ⟨true, opening, prev, edge, count⟩ z _ past ?_
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · rename_i p
    refine collect a u c (some p) ⟨false, opening, prev, edge, count⟩ z _ past ?_
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · rename_i p
    refine collect a u c (some p) ⟨true, opening, prev, edge, count⟩ z _ past ?_
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩

end TableProgress.Flush

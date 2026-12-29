-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MergeEditLayout
import TraceSites

namespace MergeEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend Cache)
open Hit (c row pick)
open SplitEdit (target leafBytes key value)
open PlanDelete Descent.Client

open SplitEdit (branchBytes sep after)

noncomputable def view := localView task method (task.adapter history)
noncomputable def watch := monitor true test.e view

noncomputable def retained := Guard.payload c right.root (leafBytes 2 10)
  0 value (Guard.source job)
def pending := pendingLeaf (leafBytes 2 10) (one 0)
noncomputable def promoted := Guard.reply (collapse (target 5) 999) retained

noncomputable def lower : Row :=
  let reply := Guard.reply pending retained
  [(143, some reply), (180, some reply),
   (197, some (success (.fields [pending, absent, retained])))]

noncomputable def leafCharge := plan.q.subtree.take 1

-- Read every frame from the publishing instruction down to remove.
-- The slot helper releases the right leaf before returning to the
-- parent. The other three writes occur during the parent's repair.
def onSlot : CallStack :=
  [(197, 54, 2), (180, 8, 15), (143, 5, 9), (179, 8, 8),
   (143, 4, 9), (86, 5, 8), (37, 2, 2), (11, 1, 13)]

def viaParent : CallStack :=
  [(179, 18, 17), (143, 4, 9), (86, 5, 8), (37, 2, 2), (11, 1, 13)]

def onBuild : CallStack :=
  (67, 77, 5) :: (54, 16, 11) :: (196, 158, 7) :: viaParent

def onFree (pc : Nat) : CallStack :=
  (162, 0, 7) :: (172, 1, 5) :: (196, pc, 7) :: viaParent

noncomputable def posts : List Posting :=
  [(onSlot, leafCharge), (onBuild, Payment.batch plan.q 1 2),
   (onFree 195, Payment.batch plan.q 2 3),
   (onFree 427, Payment.batch plan.q 3 4)]

noncomputable def checkpoint (n : Nat) (s : State) : Journal :=
  let pos := test.visible s
  let log : Ledger :=
    if n ≤ 4 then ⟨[], Payment.batch plan.q 0 pos, []⟩
    else ⟨lower, Payment.batch plan.q 1 pos, [[], [], leafCharge]⟩
  ⟨log, posts.take pos⟩

noncomputable def completed : Ledger :=
  ⟨(143, some promoted) :: (179, some promoted) :: lower, [],
   [[], plan.q.subtree.drop 1, [], [], leafCharge]⟩

noncomputable def journal : Journal := ⟨completed, posts⟩

def start : Table.Snapshot Cache := ⟨after, dir, 1, tree, 999⟩

theorem current : Table.Ready backend c start := by
  refine ⟨tracks, starts.1, starts.2.1, by decide, ?_⟩
  intro t same
  cases Option.some.inj same
  refine ⟨starts.2.2, ?_⟩
  intro p _
  constructor
  · intro xs atPage
    rcases entries atPage with rfl | rfl | rfl
    · cases atPage
    · cases atPage
      exact cells.1
    · cases atPage
      exact cells.2.1
  · intro ps ks atPage
    rcases entries atPage with rfl | rfl | rfl
    · cases atPage
      intro k m
      cases List.eq_of_mem_singleton m
      decide
    · cases atPage
    · cases atPage

theorem room : Table.Space true c compareWords pick backend start supply key none := by
  refine ⟨fun _ => rfl, ?_⟩
  intro _ b read ps branch pos choose q next page read' xs stored ix seek
  have root : branchBytes = b := Option.some.inj read
  cases root
  have data : (children, [sep]) = ps := Option.some.inj branch
  cases data
  have route : (1, false) = pos := Option.some.inj choose
  cases route
  have which : right.root = q := Option.some.inj next
  cases which
  have image : leafBytes 2 10 = page := Option.some.inj read'
  cases image
  have two : right.rows = xs := Option.some.inj stored
  cases two
  have hit : (0, true) = ix := Option.some.inj seek
  cases hit
  refine ⟨?_, Or.inr ⟨?_, Or.inr ⟨?_, space, Or.inl ⟨rfl, rfl, trivial⟩⟩⟩⟩
  · intro h
    cases h
  · intro h
    have bad : 2 = 1 := h.1
    cases bad
  · intro h
    exact (show ¬(64 < 52 ∨ 65535 < 3) by decide) h.2

end MergeEdit

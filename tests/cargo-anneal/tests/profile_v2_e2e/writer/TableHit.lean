-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableReopen
import HitResult
import HitClock
import HitSlot
import HitMeasure

namespace TableExample
open Trusted.MirSemantics Trusted.Framework Spec Update Update.Machine
open WriterPage (page)
open Direct.Example (Cache backend)
open Hit (engine c held resolve resume tree dir supply)

open Hit (key row)

-- Keep the second copy of 9. Check the exact slot and the actual
-- pending publication against the version left by the second call.
def After (out : Out) (y : Cache) (n : Nat) :=
  Hit.Released out (backend.read y page) ∧ Reloaded out y ∧
    ∃ pending, ∃ t : Table.Snapshot Cache,
      Table.Deferred key (some (little 8 9)) due pending ∧
      Direct.Run backend c held pending y ∧
      t.directory = PageLog.final dir pending ∧
      t.version = y ∧ t.root = some (page, 999) ∧ Table.Ready backend c t ∧
      (Update.rows t.tree).length = n ∧ Update.rows t.tree = [row 0 8, row 2 9] ∧
      Output true c compareWords Hit.db 0 (some tree) key none
        (some (little 8 9)) (backend.read y) (some (page, 999)) n

def Second (previous : Out) :=
  ∃ input out n, reopen previous = some input ∧
    Caller.invoke engine resume input 3600 = some out ∧
    Hit.Deferred.Kept ∧
    Descent.Versioned.Counted engine resume input out Hit.test.visible 0 ∧
    (∀ z, (Hit.history held).state (Hit.Deferred.shifted engine Hit.test.visible z) =
      (Hit.history held).state (Hit.test.visible z)) ∧
    ¬Descent.Versioned.Counted engine resume input out
      (Hit.Deferred.shifted engine Hit.test.visible) 0 ∧
    Caller.ReturnSlot.AtReturn 11 engine Hit.Deferred.reader resume input out ∧
    (Hit.adapter held).held out.callerMem = held ∧
    Direct.Run backend c held Hit.schedule.requests held ∧
    Memory.value resolve Hit.db out = some (some (little 8 9)) ∧
    Memory.owed resolve out = some due ∧
    Memory.root engine.program 11 input out.callerMem =
      some (some ⟨page, 999, 2⟩) ∧
    (Memory.root engine.program 11 input out.callerMem).map Memory.size = some n ∧
    n + 1 = 3 ∧
    ((∃ y, Table.Release backend c held due y) ∧
      Table.GuardDrop true c backend held key (some (little 8 9)) resolve out due) ∧
    ∀ y, Table.Release backend c held due y → After out y n

def Both := ∃ previous s, First previous s ∧ Second previous

theorem twice (law : Table.Law) : Both := by
  obtain ⟨previous, s, firstRun⟩ := miss law
  refine ⟨previous, s, firstRun, ?_⟩
  obtain ⟨_, _, version, header, rfl, good⟩ := firstRun
  have query := useTable header version
  obtain ⟨q, plan, _, _, apply⟩ := law.1 Hit.base _ backend
    (Direct.Example.Pages.validBackend true) start supply key none good room
  have eq : q = Hit.schedule := (plan (· = Hit.schedule)).mp
    (Or.inr (Hit.submit _ ⟨⟨Hit.schedule, some (.keep page 2)⟩, rfl, rfl⟩))
  subst q
  obtain ⟨_, facts, _, ⟨out, actual⟩, see⟩ := Hit.exercise
  obtain ⟨invoked, _, _, _, observed, debt, _, destructor⟩ := see out actual
  obtain ⟨trace, old, _⟩ :=
    recorded apply facts (fun _ link _ => Hit.witnessed link) invoked.2.2.1
  have found : lookup key tree.rows ≠ none := by
    intro miss
    cases Hit.fromService.1.symm.trans miss
  obtain ⟨kept, ⟨_, _, root, n, owed, head, count, size, read, someY, next⟩,
    ⟨_, returned⟩, clock, terminal⟩ := Hit.Deferred.invoke apply found
    Hit.Deferred.measured Hit.Deferred.clocked Hit.Deferred.inspected invoked.2.2.1
  cases Option.some.inj (read.symm.trans debt)
  have header : Plan.Trial.headerAt root n = some ⟨page, 999, 2⟩ :=
    Option.some.inj (head.symm.trans observed)
  have here : root = some (page, 999) := by
    cases root with
    | none => cases header
    | some x => cases x; cases header; rfl
  subst root
  rw [show lookup key (Update.rows start.tree) = some (little 8 9) from
    Hit.fromService.1] at old size someY
  obtain ⟨same, rejected⟩ := Hit.Deferred.noExtra clock terminal
  refine ⟨Hit.input, out, n, query, invoked.2.2.1, kept, clock, same, rejected,
    terminal, returned,
    trace, old, read,
    head.trans (congrArg some header), count, size, someY, ?_⟩
  intro y release
  obtain ⟨pending, t, charged, spent, directory, version, atRoot, valid, length, rows, result⟩ :=
    next y release
  rw [show lookup key (Update.rows start.tree) = some (little 8 9) from
    Hit.fromService.1] at charged result
  have real : Direct.Release backend c held Hit.job y := by
    obtain ⟨_, bs, image, store⟩ := release
    cases (show Hit.image = bs from Option.some.inj image)
    exact ⟨_, rfl, store⟩
  refine ⟨(destructor y real).2.1, reloaded observed release someY.2, pending, t,
    charged, spent, directory, version, atRoot, valid, length, rows.trans ?_, result⟩
  redb_kernel_refl

end TableExample

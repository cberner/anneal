-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksPaths
import MissCheck
import VersionedClient

namespace Miss
open WriterPage (page)
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
open Direct.Example (backend)
open Hit (engine c image before body held resolve resume)
open Descent.Client
open Update.Descent

-- Observe the two helper returns in one real descent. In place of
-- abstract charges record only the page service's version counter.
noncomputable def clock :
    Option (List Blocks.Sample × Option Data × List (Nat × Nat)) := do
  let (x, dst) ← locate task method init
  let (y, path) ← task.t.trail (task.t.e.depth x) task.fuel x
  let a := localView task method adapter
  some (Blocks.samples true engine a.abi path, a.abi.reg y dst,
    (Physical.windows true engine a.abi test.visible (test.visible y) 0 path).reverse)

theorem clocked : clock =
    some ([outer, inner], some unchanged, [(0, 0), (0, 0), (0, 0)]) := by
  redb_kernel_refl

private theorem readEach :
    Physical.Reads backend c (Hit.history held)
      (Blocks.rules true c key (.miss leaf)) [outer, inner] [(0, 0), (0, 0)] := by
  obtain ⟨⟨_, first⟩, last⟩ := agrees
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · intro p f active
    obtain ⟨localOk, paid⟩ := first p f active
    exact ⟨localOk, _, paid, Nat.le_refl _, Nat.le_refl _, rfl⟩
  · intro p f active
    obtain ⟨localOk, paid⟩ := last p f active
    exact ⟨localOk, _, paid, Nat.le_refl _, Nat.le_refl _, rfl⟩

private theorem idle (path : List (State × State)) :
    path.all (Payment.ordered test.visible) = true := by
  induction path with
  | nil => rfl
  | cons t rest ih => exact (Bool.and_eq_true _ _).mpr ⟨rfl, ih⟩

private theorem sameGroups (path : List (State × State)) :
    let a := localView task method adapter
    Charges.groups true engine (Physical.report a schedule (Hit.history held)
      test.visible) path = Charges.groups true engine a path := by
  dsimp only
  induction path with
  | nil => rfl
  | cons t rest ih =>
    rw [Charges.groups, Charges.groups, ih]
    rfl

-- Read the actual two frames and the service's versions before
-- applying the abstract rules for charges and returns.
theorem evidence : ∃ x dst y path, locate task method init = some (x, dst) ∧
    task.t.trail (task.t.e.depth x) task.fuel x = some (y, path) ∧
    Physical.Seen true c key (.miss leaf) backend (Hit.history held) test.visible
      engine (localView task method adapter).abi x y path dst := by
  have seen := clocked
  unfold clock at seen
  cases found : locate task method init with
  | none => rw [found] at seen; cases seen
  | some p =>
    obtain ⟨x, dst⟩ := p
    simp only [found, Option.bind_eq_bind, Option.bind_some] at seen
    cases ran : task.t.trail (task.t.e.depth x) task.fuel x with
    | none => rw [ran] at seen; cases seen
    | some result =>
      obtain ⟨y, path⟩ := result
      rw [ran] at seen
      obtain ⟨timing, replies⟩ := Prod.mk.inj (Option.some.inj seen)
      obtain ⟨delivered, readings⟩ := Prod.mk.inj replies
      refine ⟨x, dst, y, path, rfl, ran, ?_⟩
      unfold Physical.Seen
      rw [timing, delivered, readings]
      refine ⟨rfl, rfl, rfl, ?_, _, rfl, readEach⟩
      exact idle path

-- Check the complete contract at the actual segment. The caller
-- recovers the two records, and every step keeps the same store.
theorem segment (law : Physical.Law true c key schedule (.miss leaf)) :
    ∃ x dst y path, locate task method init = some (x, dst) ∧
      task.t.trail (task.t.e.depth x) task.fuel x = some (y, path) ∧
      test.visible y = schedule.subtree.length ∧
      Physical.Matches backend c (Hit.history held) 0 (test.visible y)
        schedule.subtree ∧
      Pays (Physical.report (localView task method adapter) schedule
        (Hit.history held) test.visible) backend c path ∧
      Charges.Observed true c key engine (localView task method adapter)
        (.miss leaf) path dst y := by
  obtain ⟨x, dst, y, path, found, ran, native⟩ := evidence
  have observed := law _ _ _ (localView task method adapter) _ _ _ _ _ _ _
    Site.descendDelete (Driver.Args c page image key true) unchanged
    (.tail _ (.head _)) rfl (EditCheck.Case.crossed ran)
    (fun _ _ _ bad => by cases bad) native
  obtain ⟨count, bytes, paid, ys, bills, names, endAt, groups, each⟩ := observed
  refine ⟨x, dst, y, path, found, ran, count, bytes, paid,
    ys, bills, names, endAt, ?_, each⟩
  exact (congrArg List.reverse (sameGroups path)).symm.trans groups

theorem byHistory (law : Physical.Law true c key schedule (.miss leaf)) :
    Audit key (.miss leaf) engine 11 method body init schedule adapter
      resolve resume input := by
  obtain ⟨x, dst, y, path, found, ran, _, _, _, receipt⟩ := segment law
  exact auditedAt (w := task) rfl rfl rfl found ⟨y, path, ran, receipt⟩

-- Supply only the frame and version observations to the public
-- caller rule. A mistimed recursive segment cannot use this proof.
theorem recorded :
    (Hit.history held).Valid backend ∧
    Descent.Versioned.Aligned key (.miss leaf) engine 11 method body init
      backend (Hit.history held) test.visible held schedule adapter resolve resume input := by
  obtain ⟨z, dst, y, path, found, ran, native⟩ := evidence
  have ok : task.Prepared method backend (Hit.history held) :=
    ⟨rfl, rfl, rfl, rfl, (fun _ _ _ eq => by cases eq), rfl⟩
  exact Versioned.checkedAt (w := task) (m := method) (init := init)
    (k := key) (d := .miss leaf) ok checked found ran native

end Miss

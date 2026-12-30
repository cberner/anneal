-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionHistory

namespace TransactionTimeline
open MVCC MVCC.Isolation MVCC.PublicMap MVCC.MachineHistory
open TransactionInsert (file results row)
open TransactionDirectory (directory)
open TransactionCreate (base initial published delivered prefixOf)
open TransactionReader (snap position table)
open TransactionChange (past cancelled changed after final)
open TransactionHistory (ending)
open RangeLog (blank)

noncomputable def issued (old : ReaderLive.Stack) (commit : DeferredLive.Input) :=
  [LiveSnapshot.entry base initial old] ++ prefixOf commit

theorem prefixFits (old commit) : MachineSupply.FitsAll (issued old commit) := by
  intro v mem
  simp only [issued, List.cons_append, List.nil_append, prefixOf, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · change 0 < 18446744073709551615
    decide
  all_goals trivial

theorem afterFits (stack) : MachineSupply.FitsAll (ending stack) := by
  intro v mem
  simp only [ending, past, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | trivial | exact fun _ => rfl

def Exercises (xs : List LiveDriver.Item) (y : GuardOps.State) (t : ServiceOps.State) :=
  ∃ ops : List Item, ops.map Item.op = xs.map LiveDriver.Item.op ∧
    Replay file base initial ops y t blank blank

theorem exercise {xs y t} (run : LiveDriver.Run file base initial xs y t blank blank)
    (fits : MachineSupply.FitsAll xs) : Exercises xs y t :=
  MachineSupply.Client.history results.machineSupply results.machineSnapshot
    TransactionCreate.start run fits

def read : ReadService.Replies := ⟨false, false, false⟩

-- Both concrete table edits are part of the returning-machine
-- schedule. Compare the table view on either side of the abort.
-- The original owner, which saw no table, is still registered.
def Witness :=
  ∃ old commit stack, ∃ i : OpenImage.Sample, ∃ xs ys zs : List Item,
    xs.map Item.op = (issued old commit).map LiveDriver.Item.op ∧
    ys.map Item.op = past.map LiveDriver.Item.op ∧
    zs.map Item.op = (ending stack).map LiveDriver.Item.op ∧
    MachineSnapshot.Opened file published delivered blank i read ∧
    MachineSnapshot.Keeps file published delivered blank ys changed after position table snap ∧
    MachineSnapshot.Keeps file published delivered blank zs cancelled final position table snap ∧
    Replay file base initial
      (xs ++ [MachineSnapshot.entry published delivered i read] ++ zs)
      cancelled final blank position ∧
    PublicSnapshot.SameReads file published none changed cancelled snap snap ∧
    PhysicalDriver.Protected (api file) cancelled final snap ∧
    cancelled.owns 0 base.db.readers.first base.current.user ∧
    PublicSnapshot.Consult file published cancelled final table position
      (.point row.key) (.point none)

theorem schedule (dir : FirstWrite.Checked directory file)
    (ok : FirstWrite.Checked row file) : Witness := by
  obtain ⟨old, bound⟩ := TransactionCreate.first.1
  have before := TransactionCreate.first.2 old bound
  obtain ⟨commit, publishedRun⟩ := TransactionCreate.publishedRun dir
  have start := LiveSnapshot.chain before.beginRead publishedRun
  obtain ⟨xs, ops, run⟩ := results.machineSupply.2 _ _ _ _ _ _ _ _ start (prefixFits old commit)
  obtain ⟨_, available, opened⟩ := results.machineSnapshot _ _ _ _ _ _ _ TransactionCreate.start run
  obtain ⟨i, started⟩ := available.mpr (by change 0 < 18446744073709551615; decide)
  obtain ⟨acquired, full⟩ := opened _ _ _ i read rfl started
  have first := TransactionChange.before dir ok
  obtain ⟨stack, keep, _, _⟩ := TransactionChange.rollback dir ok
  have ready := afterFits stack
  obtain ⟨ys, one, left⟩ := results.machineSupply.2 _ _ _ _ _ _ _ _ first.1
    (fun v h => ready v (List.mem_append_left _ h))
  obtain ⟨zs, two, right⟩ := results.machineSupply.2 _ _ _ _ _ _ _ _ keep.1 ready
  have a : MachineSnapshot.Keeps file published delivered blank ys changed after position
      table snap := ⟨left, first.2⟩
  have b : MachineSnapshot.Keeps file published delivered blank zs cancelled final position
      table snap := ⟨right, keep.2⟩
  obtain ⟨_, _, _, _, _, _, each, both⟩ := acquired.compare
  have same := both _ _ _ _ _ _ _ _ _ _ _ _ a b
  have seen := (each _ _ _ _ _ _ b).2
  have present : (PublicIsolation.bindingAt file published).isSome = true :=
    congrArg Option.isSome TransactionCreate.resolved
  have live : cancelled.owns 0 base.db.readers.first base.current.user :=
    ⟨⟨base.current.user, [base.db.readers.first]⟩, rfl, .head _, rfl⟩
  exact ⟨old, commit, stack, i, xs, ys, zs, ops, one, two, acquired, a, b,
    full _ _ _ _ right, (same.cleared TransactionCreate.resolved).1 ▸ same,
    seen.held.safe.protectedPages, live,
    (seen.legal _ (by change 3 < 2 ^ 63; decide) _).mpr ⟨.inl rfl, present, rfl⟩⟩

end TransactionTimeline

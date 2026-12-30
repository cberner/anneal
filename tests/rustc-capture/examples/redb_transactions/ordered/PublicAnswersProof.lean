-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicAnswersClient
import PublicDriverProof

namespace MVCC.PublicAnswers
open Isolation PublicMap PublicIsolation QueryCalls OrderedCalls
open GuardOps (State)

theorem allRows (xs : List Entry) :
    consume xs (List.replicate (xs.length + 1) false) = xs.map some ++ [none] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.replicate_succ, consume]
    exact congrArg (List.cons (some x)) ih

def args (r : Root) : Point.ReadArgs :=
  ⟨0, r.elim 0 TreeRoot.checksum⟩

theorem full {f : File} {s r n v xs} (held : TreeStorage.Holds f.format s r n v)
    (calls : Calls f s v xs) (q : Query) (ok : Request q) :
    Returned f s r q (expected xs q) := by
  cases q with
  | point k =>
    obtain ⟨raw, found, only⟩ := calls.point k (args r)
    exact .point held ((only raw).mpr rfl) found
  | scan lo hi rev =>
    let rows := scan xs lo hi rev
    obtain ⟨raw, seen, only⟩ := calls.bounds lo hi ok.1 ok.2 rev
      (List.replicate (rows.length + 1) false)
    rw [allRows] at seen
    exact .scan held ok.1 ok.2 ((only raw).mpr rfl) seen

theorem law (readers : OrderedTrees.Law) : Law := by
  intro f x n dir h tree y t a owner
  have known := QueryCalls.law readers f y.store a.root
  have one : ∀ slot, Lookup f y.store a.root slot ↔ slot = bindingAt f x := by
    intro slot
    refine ⟨fun lookup => (known.1 _ lookup).symm.trans owner.safe.slot, ?_⟩
    intro eq
    obtain ⟨raw, call⟩ := (owner.lookup.2 (args a.root)).1
    exact ⟨n, dir, _, raw, owner.directory, call, (owner.openTable _ raw call).trans eq.symm⟩
  refine ⟨one, ?_⟩
  intro q ok b
  refine ⟨fun run => (owner.safe.reply _ _).mp (known.2.2.1 _ _ run), ?_⟩
  intro result
  obtain ⟨someTable, rfl⟩ := result
  have held := owner.safe.tree
  have calls := (owner.present someTable).calls
  cases eq : bindingAt f x with
  | none => rw [eq] at someTable; cases someTable
  | some r =>
    rw [eq] at held
    exact ⟨r, (one _).mpr eq.symm, full held calls q ok⟩

end MVCC.PublicAnswers

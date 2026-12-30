-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineHistoryClient
import ReturningCallProof
import SaveOwnerProof

namespace MVCC.MachineHistory
open PublicMap ReturningCall
open GuardOps (State)

variable {f : File} {x y z : State} {s t u : ServiceOps.State} {c d r : RangeLog.Ledger}
  {xs ys : List Item}

theorem chain (past : Run f x s xs y t c d) (next : Run f y t ys z u d r) :
    Run f x s (xs ++ ys) z u c r := by
  induction next with
  | nil =>
    rw [List.append_nil]
    exact past
  | snoc _ op tick ih =>
    rw [← List.append_assoc]
    exact .snoc (ih past) op tick

theorem replay (live : LiveDriver.Law) (writes : WriteDirectory.Law)
    (ready : LiveDriver.Ready f x s)
    (run : Run f x s xs y t c d) : Replay f x s xs y t c d := by
  have records := ((live f).2 _ _ ready).2
  induction run with
  | @nil c =>
    have empty := records [] x s c c .nil
    exact ⟨⟨[], .nil, rfl, .nil, empty⟩, .nil, empty.history, ready, SaveOwner.law x ready.publicState.valid.saves⟩
  | @snoc xs y t op z u c d r _ call tick ih =>
    obtain ⟨log, linked, ops, before, _⟩ := ih.records
    obtain ⟨record, eq, link, used, checked⟩ := ReturningCall.law live writes _ _ _ _ _ _
      ih.ready call
    let v := LiveDriver.Item.mk y t record z u
    have same : (log ++ [v]).map LiveDriver.Item.op =
        (xs ++ [Item.mk y t op z u]).map Item.op := by
      rw [List.map_append, List.map_append, ops]
      exact congrArg (fun i => xs.map Item.op ++ [i]) eq
    rw [← eq] at tick
    have run : LiveDriver.Run f x s (log ++ [v]) z u c r := .snoc before used tick
    have all := records _ _ _ _ _ run
    exact ⟨⟨_, .snoc linked link used checked ih.counts, same, run, all⟩,
      same ▸ all.operations, same ▸ all.history, all.ready, SaveOwner.law z all.ready.publicState.valid.saves⟩

theorem law (live : LiveDriver.Law) (writes : WriteDirectory.Law) : Law :=
  ⟨fun _ _ _ _ _ _ _ _ => replay live writes,
    fun f _ _ _ _ _ _ init => replay live writes ((live f).1 _ _ init)⟩

end MVCC.MachineHistory

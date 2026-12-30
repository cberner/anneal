-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuildImageClient
import ReleaseImageProof
import ReaderImageProof

namespace MVCC.BuildImage
open GuardOps ReaderLive

variable {x : State} {ok : Bool} {M N E : Type} {i : Calls M N E}

theorem latest (x : State) : ∃ vs f, TypedPath.Admitted MirEvidenceTxReadMir.body_latestSlot
    (SlotChoice.invocation (flags x) vs f) := by
  obtain ⟨⟨_, used⟩, every⟩ := SlotChoice.law (flags x)
  exact (every _ used).supplied

theorem available (possible : Possible x (.build ok))
    (small : count x + persistent x < 18446744073709551615) :
    ∃ i : Sample, Started x ok i := by
  obtain ⟨_, fetch⟩ := TagImage.available _ (ReaderRun.Client.pair false)
  obtain ⟨_, _, select⟩ := latest x
  obtain ⟨_, pin⟩ := (LockImage.law .acquire _ _ trivial).1.mpr small
  obtain ⟨_, guard⟩ := TagImage.available _ ReaderRun.Client.create
  obtain ⟨_, tree⟩ := TagImage.available _
    (ReaderRun.Client.page x.current.user.root.isSome (!ok))
  obtain ⟨_, directory⟩ := TagImage.available _ (ReaderRun.Client.table (!ok))
  obtain ⟨_, transaction⟩ := TagImage.available _ (ReaderRun.Client.newTransaction (!ok))
  have cleanup : ∃ calls : Option ReleaseImage.Sample, Unwind x ok calls := by
    cases ok
    · obtain ⟨_, release⟩ := ReleaseImage.available small
      exact ⟨some _, release⟩
    · exact ⟨none, trivial⟩
  obtain ⟨_, unwind⟩ := cleanup
  exact ⟨⟨_, _, _, _, _, _, _, _, _⟩, possible, fetch, select, pin, guard, tree, directory,
    transaction, unwind⟩

theorem close {calls : Option (ReleaseImage.Calls M N E)} {stack}
    (run : Unwind x ok calls) (done : Cleanup x ok stack) : Closed x calls stack := by
  cases ok <;> cases calls <;> cases stack <;> solve
    | cases done
    | cases run
    | trivial
    | exact ReleaseImage.bound run (ReleaseLive.fromCalls done)

theorem bound (okRun : Started x ok i) {s} (seen : ReadService.Open x s ok) :
    Bound x ok i s := by
  have links := Links.law.allTxReadMir
  obtain ⟨_, _, _, fetch, page, directory, transaction, guard, _⟩ := ReaderRun.law
  obtain ⟨_, _, call⟩ := seen.pin
  have used : TypedCalls.Uses LockRun.Job.acquire.body (LockRun.Job.acquire.path (count x)) s.pin :=
    ⟨call.checked.used.1, call.checked.used.2.trans call.choices⟩
  have tree := TagImage.bound links.link_btree (page _ _) okRun.tree seen.tree
  have nested := TagImage.bound links.link_tableTree (directory _) okRun.directory seen.directory
  have created := TagImage.bound links.link_transaction (transaction _) okRun.built seen.built
  refine ⟨TagImage.bound links.link_snapshot (fetch _) okRun.fetched seen.fetched,
    seen.latest.every _ _ okRun.latest.run, LockImage.matchCall okRun.pin trivial used,
    TagImage.bound links.link_newRead guard okRun.guard seen.guard,
    tree, nested, created, close okRun.unwind seen.unwind, ?_⟩
  rw [tree.output, nested.output, created.output]
  rcases okRun.possible with root | success
  · rw [root]; exact ⟨rfl, rfl⟩
  · rw [success]; cases x.current.user.root.isSome <;> exact ⟨rfl, rfl⟩

theorem law : Law := by
  intro x ok
  exact ⟨⟨fun ⟨_, h⟩ => ⟨h.possible, LockImage.room h.pin⟩, fun h => available h.1 h.2⟩,
    fun _ _ _ _ start => ⟨LockImage.room start.pin, fun _ => bound start⟩⟩

end MVCC.BuildImage

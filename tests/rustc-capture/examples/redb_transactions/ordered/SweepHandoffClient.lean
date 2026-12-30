-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepHandoff
import SweepLinkProof
import FlushCallsProof
import NativePrepareProof

namespace MVCC.SweepHandoff
open Reclaim Isolation Driver Driver.Loops PublicMap
open GuardOps (State)

variable {M : Type} {x : World M} {m : Durability} {s : ServiceOps.State}
  {rows : SweepImage.Tables} {site : SweepLink.Site} {i : Invocation} {b : Flush}

theorem returned (recent : Unpersisted.Matches x.window.durable x.disk s.pending)
    (start : Started x m s rows site i b) :
    ∃ h p, Returned x m s rows site i b h p := by
  have check := (SweepLink.law M x m s rows start.loaded recent i.data i.system
    start.plan site start.valid).2 _ _ _ _ _ i.inner i.outer start.nested start.caller
  obtain ⟨out, h, p, done⟩ := check.complete
  have released := start.pages out done.trace.calls
  have ids := start.ids.trans done.marks.ids
  have same : NativeSweep.supply b rows.system i.data i.system (i.stop m site) out = b := by
    rw [NativeSweep.supply, Invocation.stop, ← start.table, ← ids, ← released]
  obtain ⟨bound, _⟩ := done.result b
  have eligible := done.trace.eligible b
  change SweepRecords.Bound x m s (i.stop m site)
    (NativeSweep.supply b rows.system i.data i.system (i.stop m site) out) _ at bound
  rw [same] at bound
  exact ⟨h, p, check, ⟨out, done, released⟩, bound,
    SweepRecords.seen bound, start.ids, same ▸ eligible⟩

-- Non-vacuity uses sample machines. No world validity or tracker
-- invariant is needed to materialize the calls from a service log.
theorem sample {d u} (loaded : rows.Loaded x m)
    (plan : SweepPlan.both x.window x.db.clock m rows.data rows.system = some (d, u))
    (valid : SweepLink.Site.Valid m d u site) (out)
    (calls : SweepPlan.perform m s.pending
      (NativeSweep.before m d u (SweepLink.stop m d site)) = some out)
    (same : b = NativeSweep.supply b rows.system d u (SweepLink.stop m d site) out) :
    ∃ i, Started x m s rows site i b ∧ i.data = d ∧ i.system = u := by
  obtain ⟨q, query⟩ := (HorizonImage.law x.window (SweepRecords.phase x m)).1
  obtain ⟨p, process⟩ := SweepImage.data x s m rows
  have mark := WorkImage.law m d u (SweepLink.stop m d site)
  obtain ⟨is, marks⟩ := mark.1
  obtain ⟨r, outer⟩ := (SweepLink.valid x d u site m).available
  let nested : SweepImage.Sample := ⟨q, p, is⟩
  let i : Invocation := ⟨_, _, _, _, _, nested, r, d, u⟩
  refine ⟨i, ⟨loaded, plan, valid, ⟨query, process, ?_⟩, outer, ?_, ?_, ?_⟩, rfl, rfl⟩
  · intro v w found
    cases plan.symm.trans found
    exact marks
  · exact congrArg Flush.present same
  · exact (congrArg Flush.processed same).trans (mark.2 _ is marks).ids.symm
  · intro z eq
    cases calls.symm.trans eq
    exact congrArg Flush.extracted same

theorem pending (writes : WriteDirectory.Law) {f} {x : State}
    {w root binding work alloc tracked} (ready : PublicDriver.Ready f x s)
    (user : WriteDirectory.Call f x w s root binding work alloc tracked) :
    let y := x.flushed w root work
    Unpersisted.Matches y.window.durable y.disk (NativePrepare.shut alloc s).pending := by
  have active := FlushCalls.writer user
  have link := ready.service (ready.valid.writer _ active).issued.2.2.2.2
  have dir := (writes _ _ _ _ _ _ _ _ _ ready.valid ready.service
    (ready.roots.draft _ active) user).2
  exact (dir.flush ready.valid link).2.1.aligned.recent

namespace Client
open Schedule.Post SweepImage.Example

-- The data callback released page zero and the tracker marked id 2.
-- Neither losing the release nor repeating the mark can describe the
-- same invocation, even with an unchanged return and table source.
theorem transaction (raw : Flush) :
    let b := NativeSweep.supply raw [] data empty none released
    ∃ i h p, Returned barrier .deferred ready source .complete i b h p ∧
      ¬Started barrier .deferred ready source .complete i { b with extracted := [] } ∧
      ¬Started barrier .deferred ready source .complete i { b with processed := [2, 2] } := by
  intro b
  obtain ⟨i, start, d, u⟩ := sample (x := barrier) (s := ready) (m := .deferred)
    (rows := source) (site := .complete) (b := b) (d := data) (u := empty)
    loaded rfl trivial released rfl rfl
  obtain ⟨h, p, got⟩ := returned checked start
  refine ⟨i, h, p, got, ?_, ?_⟩
  · intro lost
    have eq := lost.pages released
    rw [Invocation.stop, d, u] at eq
    cases eq rfl
  · intro twice
    cases twice.ids.trans start.ids.symm

end Client

end MVCC.SweepHandoff

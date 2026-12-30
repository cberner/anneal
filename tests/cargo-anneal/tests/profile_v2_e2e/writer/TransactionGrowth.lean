-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionPool

namespace TransactionGrowth
open MVCC MVCC.PublicMap MVCC.TableBytes MVCC.BitmapOps
open GrantFrames.Client (begin init)
open TakePlan.Client (small flat)
open TransactionInsert (file row grew results)
open TransactionPool (one busy hints)

-- Begin with the first page reserved. A 21-byte request on a full
-- bitmap grows the partial region from one base page to three. The
-- retry must select page one and leave the other new page available.
def format : FileGrowth.Format := ⟨64, 4, 1⟩
def two := Pages.page 2
def active := BitmapOps.put (grew 1) two false
def taken := BitmapOps.put active one true
def region : MergePlan.Region := ⟨3, 4, 2⟩
def plan : GrowDispatch.Plan := ⟨format, ⟨0, 1⟩, 21, 0, 1, .policy false, active, hints⟩

theorem listed : BitmapPool.Lists active [two, one] := (busy.clear _).clear _

theorem remaining : BitmapPool.Contents taken [two] := by
  refine ⟨?_, .cons (fun _ h => by cases h) .nil⟩
  intro p
  rcases BitmapPool.comparePage p one with hit | miss
  · subst p
    rw [taken, BitmapOps.same]
    exact ⟨(fun h => by cases h), fun h => by cases List.mem_singleton.mp h⟩
  rw [taken, BitmapOps.different _ _ _ _ miss, listed p, List.mem_cons]
  exact ⟨fun h => h.elim (fun e => List.mem_singleton.mpr e) (fun tail =>
    False.elim (miss (List.mem_singleton.mp tail))), fun h => .inl (List.mem_singleton.mp h)⟩

theorem retry : GrantFrames.Retry active false one taken [two] hints region := by
  have members : ∀ p, used active p = false → p.region = 0 ∧ MergePlan.Fits region p := by
    intro p free
    rcases List.mem_cons.mp ((listed p).mp free) with e | h
    · subst p; exact ⟨rfl, by unfold MergePlan.Fits; decide⟩
    cases List.mem_singleton.mp h
    exact ⟨rfl, by unfold MergePlan.Fits; decide⟩
  have valid : TakePlan.Input region active 0 flat :=
    small (by decide) (by decide) (fun p _ free => (members p free).2)
  refine ⟨?_, .normal (d := 0) (i := 1) valid rfl, remaining⟩
  apply RegionScan.Client.only (by decide)
  intro z diff d _ i
  apply RegionScan.busy
  intro free
  exact diff (members ⟨z, i, d⟩ free).1

theorem ready : GrowDispatch.Input file begin init plan taken [two] := by
  have fits : GrowRun.Fits format ⟨0, 1⟩ 0 :=
    ⟨⟨by decide, ⟨by decide, by decide⟩, by decide, by decide, by decide⟩,
      by decide, by decide, by decide, by decide⟩
  have steps : ExtendGrid.Steps format init.bitmap 1 active 3 :=
    .add (p := two) (.add (p := one) .start (by decide) .clear) (by decide) .clear
  refine ⟨rfl, ?_, (by change LayoutMath.row format 4 < GrowMath.word; decide),
    ⟨_, _, TransactionInsert.empty.1⟩, TransactionInsert.empty.2, (fun h => by cases h),
    (fun _ ⟨_, h⟩ => by cases h), (fun _ h => by cases h), (fun _ _ _ _ => rfl), ?_, ?_⟩
  · exact fits
  · exact steps
  · exact retry

-- Use the very same allocation for the returned buffer, the
-- tracker insert and the public edit. A failed resize or sync cannot
-- explain this return, even if the final bitmap were supplied.
noncomputable def written := FirstGrant.written row file begin [two]
noncomputable def tracked := FirstGrant.tracked row init taken [two]

def Witness :=
  ∃ u, GrowDispatch.Report file begin init plan taken [two] u ∧
    (∃ (t : AllocEntry.Stack (ReplayDevice.Tracked AllocCells.State))
      (s : LayoutStack.Sample) (value : LayoutOps.Built),
      plan.job.stack t ∧ LayoutStack.Entered format ⟨0, 1⟩ plan.order none s value ∧
      AllocEntry.result t.entry = .ok (.writable 1 192 64) ∧
      (s.parent.view.read s.parent.input.after).effects = [.install format ⟨0, 3⟩,
        .allocators format ⟨0, 3⟩, .sync, .resize 320, .calculate 192 format] ∧
      ∀ e, ¬ DeviceCall.Started (plan.grow (some e)) s.parent) ∧
    BitmapPool.Contents tracked.bitmap [two] ∧
    written.ledger.members = [1] ∧ tracked.user = .track [1] ∧
    Shards.contains tracked.privateSet 1 = true ∧
    Tree file written.disk.arena.store (some ⟨1, 999, 1⟩) [(FirstInsert.key false, FirstInsert.value false)] ∧
    ∃ q n out, let e := (row.input file).edit q n out
      FiniteTable.Returned (row.input file) n out ∧
      TableEvents.Installed file begin init none e (FirstWrite.Client.result row file)
        (row.input file).delivered written tracked

theorem checked (ok : FirstWrite.Checked row file) : Witness := by
  obtain ⟨u, report⟩ := results.growDispatch _ _ _ _ _ _ ready
  obtain ⟨t, parent⟩ := report.grant.available
  obtain ⟨s, value, inside⟩ := report.layout.available none
  have paired := (report.nested _ _ _ t s value parent inside).1
  have paid := results.firstGrant file row begin init plan.job taken [two]
    ⟨ok, rfl, rfl, ⟨false, rfl⟩, report.prepared⟩
  have installed := report.grant.apply false rfl (fun _ => none)
    (fun _ _ h => by cases h) (row.image file) (paid.length.trans paid.capacity)
  have sent : FirstWrite.Delivered row file begin init written tracked := .step .nil installed
  obtain ⟨q, n, out, ran, _, linked⟩ :=
    FirstWrite.Client.placed results.firstWrite ok TransactionInsert.empty.1
      TransactionInsert.empty.2 sent
  obtain ⟨level, tree, held, rows, _⟩ := linked.output
  refine ⟨u, report, ⟨t, s, value, parent, inside, paired.returned, paired.child, ?_⟩,
    remaining, rfl, rfl, rfl, ⟨level, tree, held, rows⟩, q, n, out, ran, linked⟩
  intro e bad
  cases paired.unique (some e) bad

end TransactionGrowth

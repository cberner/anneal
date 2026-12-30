-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowDispatchClient
import ClaimGridProof
import LayoutStackProof
import GrantImageProof

namespace MVCC.GrowDispatch
open FileGrowth PublicMap Reclaim DeviceCall ExtendGrid

variable {f : File} {h : Work} {x : MemoryOps.State} {a : Plan}
variable {b : BitmapOps.Grid} {pool : Pool} {u : GrantFrames.Stack}

theorem paired (valid : ∀ e, Valid (a.grow e))
    (grant : GrantImage.Report f h x a.job b pool u)
    {M N} {t : AllocEntry.Stack M} {i : Invocation N GrowOps.State}
    (outer : a.job.stack t) (inner : Started (a.grow none) i) : Paired a t i := by
  have done := grant.checked _ t outer
  have result := done.helper.result
  rw [grant.method, grant.grow] at result
  have response := DeviceCall.Client.outcome (valid none) inner
  refine ⟨result.2.1, response.2.1, response.1, ?_, done.returned⟩
  intro e altered
  have other := DeviceCall.Client.outcome (valid e) altered
  exact GrowOps.Cell.reply.inj (other.1.symm.trans response.1)

theorem law : Law := by
  intro f h x a b pool ok
  have expanded := (GrowMath.law _ _ _ ok.fits.math).expanded
  have valid := GrowRun.law _ _ _ ok.fits
  have growth := ExtendGrid.law _ _ _ _ _ _ ok.live ok.old ok.steps expanded.space
  obtain ⟨log, bound, _⟩ := Candidate.located ok.retry.2.1
  have selected := ClaimGrid.law _ _ _ _ _ _ expanded.proper ok.fits.capacity
    ok.fits.regions growth.bound (Candidate.served bound).2.issued
  have loc := selected.located
  have located : PageWord.Located a.job.layout a.job.bytes a.job.region a.job.index :=
    ⟨ok.fits.math.positive, loc.valid, loc.fits, Nat.lt_of_le_of_lt loc.limit ok.fits.math.file⟩
  have decoded : Pages.page a.job.p = a.page := (PageWord.encode located.valid).indices
  have retry : GrantFrames.Retry a.active (GrantFrames.low a.method)
      (Pages.page a.job.p) b pool a.hints a.selected := by
    rw [decoded]
    exact ok.retry
  have needed : GrantFrames.Needed x.bitmap (Pages.page a.job.p).order true := by
    rw [decoded]
    exact fun _ => ok.full
  have input : GrantImage.Input f h x a.job b pool :=
    ⟨ok.same, located, ok.writer, ok.linked, ok.openSet,
      needed, a.active, a.hints, growth.grow, a.selected, retry⟩
  obtain ⟨u, grant, same⟩ := GrantImage.deliver input growth.grow retry
  have layout := LayoutStack.law _ _ _ ok.fits ok.stride
  refine ⟨u, valid none, layout, expanded, growth, selected, decoded, input, grant, same,
    fun _ _ _ _ => paired valid grant, ?_⟩
  intro M N P t s value outer inner
  have seen := layout.records _ _ _ _ _ inner
  exact ⟨paired valid grant outer seen.used, seen⟩

end MVCC.GrowDispatch

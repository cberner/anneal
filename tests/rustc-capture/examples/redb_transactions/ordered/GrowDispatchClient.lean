-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowDispatch
import GrantImageClient

namespace MVCC.GrowDispatch.Client
open GrantFrames.Client (begin init singleRetry extend)
open GrantImage.Client (file growing)

-- Start with a full region. A request for 65 bytes requires both
-- pages in a second region. The file then contains one file header,
-- two region headers and four data pages.
def format : FileGrowth.Format := ⟨64, 2, 1⟩
def next := 576460752304472064
def available := extend (Pages.page next)
def taken := BitmapOps.put available (Pages.page next) true

def plan (method : PoolFrames.Method) (hints : RegionScan.Plan) : Plan :=
  ⟨format, ⟨1, 0⟩, 65, 1, 0, method, available, hints⟩

theorem order (m h) : (plan m h).order = 1 := by
  change GrantSize.order 64 65 = 1
  decide
theorem number (m h) : (plan m h).job.p = next := by
  change PageWord.word ⟨64, 192, 64⟩ 65 1 0 = next
  decide

theorem decoded : Pages.page next = ⟨1, 0, 1⟩ := by
  rfl

theorem final (m h) : (plan m h).final = ⟨2, 0⟩ := by
  rw [Plan.final, order]
  change FileGrowth.after format ⟨1, 0⟩ 1 = _
  rfl

theorem selection (m h) : (plan m h).selected = ⟨2, 2, 1⟩ := by
  rw [Plan.selected, final]
  have top : Nat.log2 2 = 1 := by decide
  exact congrArg (MergePlan.Region.mk 2 2) top

theorem ready (m : PoolFrames.Method) :
    ∃ hints, Input file begin init (plan m hints) taken [] := by
  obtain ⟨hints, retry⟩ := singleRetry (n := next) (r := ⟨2, 2, 1⟩)
    (GrantFrames.low m) (by decide) (by decide)
    (by unfold MergePlan.Fits; decide) (fun _ => rfl)
  have fits : GrowRun.Fits format ⟨1, 0⟩ 1 :=
    ⟨⟨by decide, ⟨by decide, by decide⟩, by decide, by decide, by decide⟩,
      by decide, by decide, by decide, by decide⟩
  have steps : ExtendGrid.Steps format init.bitmap 2 available 4 :=
    .add (p := ⟨1, 0, 1⟩) .start (by decide) .clear
  have base := growing false
  refine ⟨hints, rfl, ?_, (by change LayoutMath.row format 2 < GrowMath.word; decide),
    base.writer, base.aligned, base.active,
    (fun _ ⟨_, h⟩ => by cases h), (fun _ h => by cases h), (fun _ _ _ _ => rfl),
    ?_, ?_⟩
  · rw [order]
    exact fits
  · rw [final]
    exact steps
  · rw [selection, Plan.page, order]
    change GrantFrames.Retry available _ (Pages.page next) taken _ _ _ at retry
    rw [decoded] at retry
    exact retry

theorem issued (law : Law) (m : PoolFrames.Method) :
    ∃ hints u, Report file begin init (plan m hints) taken [] u ∧
      ∃ (t : AllocEntry.Stack (ReplayDevice.Tracked AllocCells.State))
        (s : LayoutStack.Sample) (value : LayoutOps.Built),
        (plan m hints).job.stack t ∧
        LayoutStack.Entered format ⟨1, 0⟩ (plan m hints).order none s value ∧
        AllocEntry.result t.entry = .ok (.writable next 320 128) ∧
        (s.parent.view.read s.parent.input.after).effects = [.install format ⟨2, 0⟩,
          .allocators format ⟨2, 0⟩, .sync, .resize 448, .calculate 256 format] ∧
        ∀ e, ¬ DeviceCall.Started ((plan m hints).grow (some e)) s.parent := by
  obtain ⟨hints, ok⟩ := ready m
  obtain ⟨u, got⟩ := law _ _ _ _ _ _ ok
  obtain ⟨t, outside⟩ := got.grant.available
  obtain ⟨s, value, inside⟩ := got.layout.available none
  have both := (got.nested _ _ _ t s value outside inside).1
  have returned := both.returned
  rw [number] at returned
  change _ = AllocCells.Cell.ok (AllocCells.value ⟨64, 192, 64⟩ next) at returned
  rw [AllocCells.value, decoded] at returned
  have len : Pages.capacity 64 next = 128 := by decide
  change _ = AllocCells.Cell.ok (.writable next 320 (Pages.capacity 64 next)) at returned
  rw [len] at returned
  have child := both.child
  rw [final, order] at child
  have size : FileGrowth.target format ⟨1, 0⟩ 1 * format.size = 256 := by decide
  change _ = GrowRun.calls format _ (FileGrowth.target format ⟨1, 0⟩ 1 * format.size) _ at child
  rw [size] at child
  refine ⟨hints, u, got, t, s, value, outside, inside, returned, child, ?_⟩
  intro e bad
  cases both.unique (some e) bad

end MVCC.GrowDispatch.Client

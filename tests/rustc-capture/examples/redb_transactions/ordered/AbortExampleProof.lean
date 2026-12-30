-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AbortExampleClient
import SavedAbortProof
import GrowDispatchProof
import OpenImageProof

namespace MVCC.AbortExample
open PublicMap Isolation Pages Writers
open RangeLog (blank)
open Client
open GrantImage.Client (file)
open GrowDispatch.Client (taken)
open UndoLayout.Client (grown)
open BitmapPool.Client (full)
open ImageExample (beginRead write)

theorem serviceCalls (h : RegionScan.Plan) {u}
    (grant : GrowDispatch.Report file active.work service.alloc
      (GrowDispatch.Client.plan (.policy false) h) taken [] u) (io failed) :
    SavedAbort.Services file grown active service job (grown.query io failed) (result io failed) := by
  have bound := grant.grant.grant
  rw [GrowDispatch.Client.number] at bound
  obtain ⟨hit, update, _⟩ := GrantFrames.grant bound
  have call : MemoryOps.Call (api file).config active.work service.alloc job.work job.alloc none :=
    .issue (data := true) p raw hit shape update
  refine ⟨rfl, rfl, .step .nil call, .refl _, ?_⟩
  cases io with
  | true => rfl
  | false =>
    cases failed with
    | true => exact ⟨freed, give, ⟨rfl, rfl⟩, rfl⟩
    | false => exact ⟨freed, give, back, rfl⟩

theorem law (driver : LiveDriver.Law) : Law := by
  have ok : Start file [] full := ⟨by decide, .nil, listed⟩
  have ready := (driver file).1 _ _ ok
  have fits : ReadService.Fits empty (.build true) := by
    change 0 < 18446744073709551615
    decide
  obtain ⟨i, openRead⟩ := ((OpenImage.law driver).1 empty (.build true)).mpr ⟨.inr rfl, fits⟩
  let r : ReadService.Replies := ⟨false, false, false⟩
  obtain ⟨read, acquired⟩ :=
    ((OpenImage.law driver).2 _ _ _ empty i r openRead).2.2 file initialService ready
  have readFirst : LiveDriver.Run file empty initialService [beginRead empty initialService read]
      empty.acquire initialService blank blank :=
    .snoc .nil ⟨(ReadService.law.1 _ _ _).mpr acquired.checked.1, rfl, rfl⟩ (.quiet trivial)
  have openWrite : PublicDriver.Invoke file empty.acquire initialService (.client .start) active service :=
    .start ⟨rfl, rfl, by unfold MVCC.fits; decide, rfl⟩
  have past : LiveDriver.Run file empty initialService [beginRead empty initialService read,
      write empty initialService active service] active service blank blank :=
    readFirst.snoc ⟨trivial, openWrite⟩ (.quiet trivial)
  have started := (((driver file).2 _ _ ready).2 _ _ _ _ _ past).ready
  obtain ⟨h, plan⟩ := GrowDispatch.Client.ready (.policy false)
  obtain ⟨u, grant⟩ := GrowDispatch.law _ _ _ _ _ _ plan
  have number := GrowDispatch.Client.number (.policy false) h
  have final := GrowDispatch.Client.final (.policy false) h
  refine ⟨file, full, read, GrowDispatch.Client.plan (.policy false) h, taken, u, raw,
    ok, grant, ?_, ?_, number, ?_⟩
  · change FileGrowth.Layout.len ⟨1, 0⟩ GrowDispatch.Client.format = 256
    decide
  · rw [final]
    change FileGrowth.Layout.len ⟨2, 0⟩ GrowDispatch.Client.format = 448
    decide
  intro why io failed
  have same : layout (GrowDispatch.Client.plan (.policy false) h) = grown := by
    rw [layout, final]
    rfl
  unfold Run
  rw [same, number]
  obtain ⟨begin, returned⟩ := SavedAbort.law driver _ UndoLayout.Client.valid
  obtain ⟨calls, sizes, enter⟩ := begin active why io failed
  have physical := serviceCalls h grant io failed
  obtain ⟨endAt, z, done, invoked, _⟩ := (returned _ _ _ _ _ _ _ enter).2.2
    file service job (result io failed) started physical
  have closed := past.snoc invoked (.quiet trivial)
  have replay := ((driver file).2 _ _ ready).2 _ _ _ _ _ closed
  refine ⟨calls, sizes, z, result io failed, enter, physical, endAt, done, ?_,
    ?_, ?_, ?_, ?_, replay⟩
  · cases io <;> cases failed <;> rfl
  · cases why <;> cases io <;> cases failed <;> rfl
  · cases why <;> cases io <;> cases failed <;> rfl
  · cases why <;> cases io <;> cases failed <;> rfl
  · exact ⟨⟨empty.current.user, [empty.db.readers.first]⟩, rfl, .head _, rfl⟩

end MVCC.AbortExample

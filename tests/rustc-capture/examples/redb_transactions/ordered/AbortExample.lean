-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SavedAbort
import GrowDispatch
import ImageExample

namespace MVCC.AbortExample
open PublicMap Isolation Writers
open GuardOps (State)
open RangeLog (blank)

noncomputable def afterGrant (f : File) (x : State) (s : ServiceOps.State)
    (b : BitmapOps.Grid) (p : Nat) (raw : Blob) : CancelImage.Job :=
  ⟨Writers.start x.db, x.start.work.issue (api f).config p raw [],
    (PhysicalDriver.newWriter s).alloc.issued p b [] (.track [p]), [p]⟩

def layout (a : GrowDispatch.Plan) : UndoLayout.File :=
  ⟨a.format, a.final, a.initial⟩

-- The same writer obtains a block in a new region. Abort before
-- publishing any user table. A latched error skips the free. An error
-- during resize leaves a reusable block. A successful resize removes
-- the whole new region. The same reader survives all three paths.
def Run (f : File) (x : State) (s : ServiceOps.State) (read : ReaderLive.Stack)
    (a : GrowDispatch.Plan) (b : BitmapOps.Grid) (raw : Blob)
    (why : Cause) (io failed : Bool) :=
  let current := x.acquire.start
  let service := PhysicalDriver.newWriter s
  let p := a.job.p
  let job := afterGrant f x.acquire s b p raw
  let q := (layout a).query io failed
  let r := CancelImage.input why q
  ∃ (i : CancelImage.Calls TagImage.Memory) (reads : Option UndoLayout.Sample)
      (z : CancelCalls.Stack) (t : MemoryOps.State),
    let call := CancelImage.recorded current service job r t z
    SavedAbort.Started (layout a) current why q i reads ∧
    SavedAbort.Services f (layout a) current service job q t ∧
    SavedAbort.Final (layout a) job q t ∧
    CancelImage.Applied i current.db.leak current.db.repair why q [p] z ∧
    t.free = (if io then [] else if failed then [Pages.page p] else []) ∧
    call.after.store p = (if io then some raw else none) ∧
    call.after.db.repair = mustRepair r.expected ∧ call.after.now = 0 ∧
    call.after.owns x.db.readers.next x.db.readers.first x.current.user ∧
    LiveDriver.Replay f x s [ImageExample.beginRead x s read,
      ImageExample.write x s current service, call] call.after call.target blank blank

def Law :=
  ∃ f bits read a b u raw,
    let x := World.empty ([] : Rows) []
    let s := PhysicalDriver.initial bits []
    Start f [] bits ∧
    GrowDispatch.Report f x.acquire.start.work (PhysicalDriver.newWriter s).alloc a b [] u ∧
    a.initial.len a.format = 256 ∧ a.final.len a.format = 448 ∧
    a.job.p = 576460752304472064 ∧
    ∀ why io failed, Run f x s read a b raw why io failed

end MVCC.AbortExample

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OpenImage
import CommitImage
import DurableExample

namespace MVCC.ImageExample
open Isolation PublicMap
open GuardOps (State)
open RangeLog (blank)

-- Use the very same acquisition and prepared flush for all three
-- continuations. Interpret the typed outer calls on the tag device
-- and carry their records through the public history.
def beginRead (x : State) (s : ServiceOps.State) (a : ReaderLive.Stack) : LiveDriver.Item :=
  ⟨x, s, .acquire a (.build true), x.acquire, s⟩

def write (x : State) (s : ServiceOps.State) (y : State) (t : ServiceOps.State) :
    LiveDriver.Item := ⟨x.acquire, s, .service .start, y, t⟩

def Run (f : File) (x : State) (s : ServiceOps.State) (read : ReaderLive.Stack)
    (active : State) (service : ServiceOps.State) (flush : FlushCalls.Input)
    (c : DurableExample.Case) :=
  ∃ worker publish post i stack y t,
    let work := CommitImage.Work.durable flush worker publish post [] c.path
    let call := work.attach stack
    let submit := LiveDriver.Item.mk active service call y t
    CommitImage.Starts (M := TagImage.Memory) active i work ∧
    CommitImage.Returned active i work stack ∧
    CommitImage.Services f active service y t call ∧
    i.outer.output.result = .result c.failed ∧ SubmitCalls.invalidated stack = c.failed ∧
    y.now = c.now ∧ y.db.invalid = c.failed ∧
    y.owns x.db.readers.next x.db.readers.first x.current.user ∧
    LiveDriver.Replay f x s [beginRead x s read, write x s active service, submit] y t blank blank

def Law :=
  ∃ f pool bits i read active service flush,
    let x := World.empty ([] : Rows) pool
    let s := PhysicalDriver.initial bits pool
    Start f pool bits ∧ OpenImage.Started x (i : OpenImage.Sample) (.build true) ∧
    OpenImage.Returned f x s i (.build true) read ∧
    ∀ c, Run f x s read active service flush c

end MVCC.ImageExample

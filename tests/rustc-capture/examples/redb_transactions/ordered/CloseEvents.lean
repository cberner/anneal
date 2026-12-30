-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishHeads

namespace MVCC.CloseEvents
open Reclaim Isolation PublicMap DirectoryHeads
open GuardOps (State)

-- A failed directory flush supplies only the completed prefix of
-- allocator operations. On success, the system phase sees the same
-- directory and ledger, including the closed page tracker.
inductive Commit (f : File) (x : State) (s : ServiceOps.State) :
    Draft Rows → Bool → Outcome.Request → State → ServiceOps.State → Prop where
  | directory {w j t} (quick : Bool) (m : Durability)
      (active : x.active w) (mode : allowed x m) (closed : x.db.leak ≠ .openTable)
      (ops : MemoryOps.Run (api f).config x.work s.alloc j t) :
    Commit f x s w quick (.directory m) (discard x w (.before m) j.disk)
      { s with alloc := t }
  | flush {w root binding j t recorded offered quick req y out}
      (data : WriteDirectory.Call f x w s root binding j t recorded)
      (rest : NativeDispatch.Call (api f) (x.flushed w root j)
        (Writers.finishData w root j.ledger.members) (NativePrepare.shut t s)
        recorded offered quick req y out) :
    Commit f x s offered quick req y out

def Law :=
  ∀ f x s, Valid (api f) x → NativeDispatch.Usable (api f) x s → Head f x →
    (∀ w quick req y t, Commit f x s w quick req y t →
      NativeDispatch.Commit (api f) x s w quick req y t ∧ Head f y ∧
      NativeDispatch.Published x w quick req ∧ Driver.Effects x y w quick req ∧
      Driver.Intermediate (api f) x y w quick req) ∧
    ∀ w r y t, NativeDispatch.Cancel (api f) x s w r y t →
      Head f y ∧ WriterNative.Across x.db w r.expected ∧
      Cancellation.Matches x.db y.db w r.expected r

end MVCC.CloseEvents

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicSnapshot

namespace MVCC.PublicSnapshot.Client
open Isolation PublicMap PublicIsolation PublicAnswers
open GuardOps (State)

variable {f : File} {x y z : State} {s t u : ServiceOps.State}
  {c d r : RangeLog.Ledger} {xs zs : Steps} {g k : Handle} {a b : Snap}

-- A transaction may be gone on one side, with a borrowed
-- range in use, while the other side still has the original table.
theorem scans (acquired : Acquisition f x s c)
    (one : Survives f x s xs y t g a c d) (two : Survives f x s zs z u k b c r)
    (right : k.kind = .table) (lo hi : Bound) (rev : Bool)
    (left : RangeLog.Permits d x.db.readers.next g (.scan lo hi rev))
    (bounds : Request (.scan lo hi rev)) (data : Answer) :
    Consult f x y t g d (.scan lo hi rev) data ↔
      Consult f x z u k r (.scan lo hi rev) data := by
  obtain ⟨_, _, _, _, _, _, reads, _⟩ := acquired.2.2
  rw [(reads _ _ _ _ _ _ one).legal _ bounds, (reads _ _ _ _ _ _ two).legal _ bounds]
  exact ⟨fun p => ⟨.inl right, p.2⟩, fun p => ⟨left, p.2⟩⟩

theorem point (acquired : Acquisition f x s c)
    (one : Survives f x s xs y t g a c d) (two : Survives f x s zs z u k b c r)
    {key : Blob} {old latest : Option Blob}
    (before : QueryCalls.Reply f y.store a.root (.point key) (.point old))
    (after : QueryCalls.Reply f z.store b.root (.point key) (.point latest)) :
    old = latest := by
  obtain ⟨_, _, _, _, _, _, _, pair⟩ := acquired.2.2
  exact Answer.point.inj ((pair _ _ _ _ _ _ _ _ _ _ _ _ one two).unique _ _ _ before after)

theorem sameItems (acquired : Acquisition f x s c)
    (one : Survives f x s xs y t g a c d) (two : Survives f x s zs z u k b c r)
    {m n p q} (first : d x.db.readers.next m = some p)
    (last : r x.db.readers.next n = some q)
    (left : p.kind = .ownedRange) (right : q.kind = .ownedRange)
    (bounds : p.span = q.span) (calls : p.prior = q.prior) : p.items = q.items := by
  obtain ⟨_, _, _, _, _, _, reads, _⟩ := acquired.2.2
  rw [((reads _ _ _ _ _ _ one).walked _ _ first left).2,
    ((reads _ _ _ _ _ _ two).walked _ _ last right).2, bounds, calls]

end MVCC.PublicSnapshot.Client

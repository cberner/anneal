-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveGrants
import MoveRetire

namespace MVCC.MoveStore
open Reclaim PublicMap TableBytes
open MemoryOps (State)

-- Follow the effects visible to Reloc.Memory. The counter increments
-- and page images are those of the captured move, including fetches at
-- an unmapped root and enqueues that leave a page readable. Keep
-- the other trees' pages separate from destinations and releases.
inductive Service (f : File) (h : Work) (x : State) (other : Nat → Prop) :
    Reloc.Memory → Work → State → Prop where
  | nil : Service f h x other (Reloc.initial (store h.disk.arena.store)) h x
  | fetch {m i y} (past : Service f h x other m i y) (p : Spec.Page) :
    Service f h x other (Reloc.fetch m p) i y
  | install {m i y} (past : Service f h x other m i y) (p : Spec.Page) (bs : Spec.Bytes)
      (valid : p.valid) (apart : ¬other (number p)) (dest : Shards.contains y.privateSet (number p) = true)
      (size : Pages.capacity f.size (number p) = (decode bs).length) :
    Service f h x other (Reloc.install m p bs) (i.write (number p) (decode bs)) y
  | release {m i y b pool t} (past : Service f h x other m i y) (p : Spec.Page)
      (valid : p.valid) (apart : ¬other (number p)) (removed : MoveRetire.Removed y (number p) true)
      (record : MoveRetire.Recycled y (number p) b pool t) :
    Service f h x other (Reloc.release m p) (i.free (number p)) (y.freed (number p) b pool t)
  | enqueue {m i y} (past : Service f h x other m i y) (p : Spec.Page)
      (openTable : y.user ≠ .closed) (removed : MoveRetire.Removed y (number p) false) :
    Service f h x other (Reloc.enqueue m p) i (y.queue (number p) .data)

def Law :=
  ∀ f h x other m j y, Service f h x other m j y →
    MemoryOps.Run (api f).config h x j y ∧
    (∀ p, p.valid → store j.disk.arena.store p = Reloc.store m p) ∧
    y.user = x.user

end MVCC.MoveStore

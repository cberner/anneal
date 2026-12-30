-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LockImage
import EntryImage
import TagImage
import LiveDriver

namespace MVCC.ReleaseImage
open ReleaseLive PublicMap GuardOps

structure Calls (M N E : Type) where
  owner : TagImage.Invocation M
  tracker : TagImage.Invocation M
  locks : LockImage.Invocation N
  entry : EntryImage.Invocation E

abbrev Sample := Calls TagImage.Memory LockImage.Memory EntryImage.Memory

variable {M N E : Type}

-- n counts active locks remaining after the guard goes away. k is
-- independent of the locks. A persistent pin can keep the map entry
-- even when the last active lock is removed.
structure Started (i : Calls M N E) (n k : Nat) : Prop where
  owner : TagImage.Accepts i.owner ReaderRun.destructor
  tracker : TagImage.Accepts i.tracker ReaderRun.deallocate
  locks : LockImage.Started i.locks .release n k
  entry : EntryImage.Started i.entry (some (n + k + 1))

structure Bound (i : Calls M N E) (n k : Nat) (t : Stack) : Prop where
  owner : TagImage.Bound i.owner ReaderRun.destructor t.guard
  tracker : TagImage.Bound i.tracker ReaderRun.deallocate t.deallocate
  locks : LockImage.Bound i.locks .release n k t.remove
  entry : EntryImage.Bound i.entry (n + k) t.decrement
  unlocked : (i.locks.view.read i.locks.input.after).unlocked = (n == 0)
  removed : (i.entry.view.read i.entry.input.after).removed = (n + k == 0)
  freed : Freed t n k

def Law :=
  (∀ n k, (∃ i : Sample, Started i n k) ↔ n + k < 18446744073709551615) ∧
  (∀ M N E (i : Calls M N E) n k, Started i n k →
    (∃ t, Bound i n k t) ∧ ∀ t, UsesAll t n k → Bound i n k t) ∧
  ∀ f x s index g h, LiveDriver.Ready f x s →
    x.db.readers.active index = some g → h ∈ g.users →
    let y := released x index g h
    let n := active y g.snap.id
    let k := (others x).persistent g.snap.id
    ((Readers.rest g h).isEmpty = false →
      LiveDriver.Checked f ⟨x, s, .release index g h none, y, s⟩) ∧
    ((Readers.rest g h).isEmpty = true →
      ∀ M N E (i : Calls M N E), Started i n k →
        ∃ t, Bound i n k t ∧ LiveDriver.Checked f ⟨x, s, .release index g h (some t), y, s⟩)

end MVCC.ReleaseImage

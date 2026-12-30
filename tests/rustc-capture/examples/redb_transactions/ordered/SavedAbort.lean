-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CancelImage
import SavedSpace
import UndoLayout

namespace MVCC.SavedAbort
open Writers Reclaim Isolation PublicMap CancelImage
open MemoryOps (State)
open RollbackOps (Free Unwind discard returned)
open ExtendGrid (Below Held)

def disk (j : Job) := (undo j.work j.order).disk

-- These are the physical responses after rollback_all. The saved
-- geometry covers the remaining live pages. The bitmap before
-- rollback_growth may still have extents in the new regions.
def Adjust (a : UndoLayout.File) (j : Job) (z t : State) : Option Bool → Prop
  | some false =>
    Held a.format (disk j).arena.store (a.saved.slots a.format) ∧
    Below a.format z.bitmap (a.current.slots a.format) ∧
    SavedSpace.Cuts a.format a.current a.saved z.bitmap t.bitmap ∧
    BitmapPool.Contents t.bitmap t.free
  | _ => t.bitmap = z.bitmap ∧ t.free = z.free

structure Services (f : File) (a : UndoLayout.File) (x : GuardOps.State)
    (s : ServiceOps.State) (j : Job) (q : UndoImage.Request) (t : State) : Prop where
  pageSize : a.format.size = f.size
  active : x.active j.writer
  work : MemoryOps.Run (api f).config x.work s.alloc j.work j.alloc
  take : j.order.Perm (Shards.take j.alloc.privateSet).1
  storage : if q.io then t = discard j.alloc
    else ∃ z, Free j.work { j.alloc with user := .ignore } j.order z ∧
      Adjust a j z t (a.resize q) ∧ t = discard t

def Final (a : UndoLayout.File) (j : Job) (q : UndoImage.Request) (t : State) :=
  if q.io then t = discard j.alloc
  else match q.change with
    | some false =>
      (∃ z, Free j.work { j.alloc with user := .ignore } j.order z ∧
        SavedSpace.Calls a.format a.current a.saved z.bitmap t.bitmap ∧
        SavedSpace.Retained a.format a.saved (disk j) z t) ∧
      ∀ r i, FileSpace.unused t.free r i ↔
        returned j.alloc j.order r i ∧ SavedSpace.inside a.format a.saved r i
    | _ => ∀ r i, FileSpace.unused t.free r i ↔ returned j.alloc j.order r i

variable {M N : Type}

structure Started (a : UndoLayout.File) (x : GuardOps.State) (why : Cause)
    (q : UndoImage.Request) (i : Calls M) (reads : Option (UndoLayout.Calls N)) : Prop where
  layout : UndoLayout.Entered a q reads
  abort : CancelImage.Started i x.db.leak x.db.repair why q

-- Supply neither a transition nor an expected result. The caller
-- obtains a checked event for the same draft, take order and return.
def Law :=
  ∀ a, UndoLayout.Valid a →
    (∀ x why io failed, ∃ (i : Calls TagImage.Memory) (reads : Option UndoLayout.Sample),
      Started a x why (a.query io failed) i reads) ∧
    ∀ M N x why q (i : Calls M) (reads : Option (UndoLayout.Calls N)),
      Started a x why q i reads → UndoLayout.Checked a q reads ∧ q.change = a.resize q ∧
      ∀ f s j t, LiveDriver.Ready f x s → Services f a x s j q t →
        Final a j q t ∧ ∃ z,
          Applied i x.db.leak x.db.repair why q j.order z ∧
          LiveDriver.Invoke f x s ((j.attach z).endAt x (input why q))
            { s with alloc := t } (.cancel (j.attach z) (input why q)) ∧
          LiveDriver.Checked f (recorded x s j (input why q) t z)

end MVCC.SavedAbort

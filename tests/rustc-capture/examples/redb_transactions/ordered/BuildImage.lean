-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReleaseImage
import ReaderImage

namespace MVCC.BuildImage
open GuardOps ReaderLive

-- The flags and the two header methods are the same ones used to
-- select the snapshot id and root in ReaderLive.pair.
def flags (x : State) : Slots.Flags :=
  ⟨x.db.header.primary, x.db.header.pending, false⟩

structure Calls (M N E : Type) where
  snapshot : TagImage.Invocation M
  blocks : List ControllerPath.Visit
  frame : Slots.Frame
  pin : LockImage.Invocation N
  guard : TagImage.Invocation M
  transaction : TagImage.Invocation M
  directory : TagImage.Invocation M
  tree : TagImage.Invocation M
  cleanup : Option (ReleaseImage.Calls M N E)

abbrev Sample := Calls TagImage.Memory LockImage.Memory EntryImage.Memory

variable {M N E : Type}

def Unwind (x : State) : Bool → Option (ReleaseImage.Calls M N E) → Prop
  | true, none => True
  | false, some i => ReleaseImage.Started i (count x) (persistent x)
  | _, _ => False

structure Started (x : State) (ok : Bool) (i : Calls M N E) : Prop where
  possible : x.current.user.root.isSome = true ∨ ok = true
  fetched : TagImage.Accepts i.snapshot (ReaderRun.snapshot false)
  latest : TypedPath.Admitted MirEvidenceTxReadMir.body_latestSlot
    (SlotChoice.invocation (flags x) i.blocks i.frame)
  pin : LockImage.Started i.pin .acquire (count x) (persistent x)
  guard : TagImage.Accepts i.guard ReaderRun.guard
  tree : TagImage.Accepts i.tree (ReaderRun.tree x.current.user.root.isSome (!ok))
  directory : TagImage.Accepts i.directory (ReaderRun.directory (!ok))
  built : TagImage.Accepts i.transaction (ReaderRun.build (!ok))
  unwind : Unwind x ok i.cleanup

def Closed (x : State) : Option (ReleaseImage.Calls M N E) → Option ReleaseLive.Stack → Prop
  | none, none => True
  | some i, some s => ReleaseImage.Bound i (count x) (persistent x) s
  | _, _ => False

structure Bound (x : State) (ok : Bool) (i : Calls M N E) (s : Build) : Prop where
  fetched : TagImage.Bound i.snapshot (ReaderRun.snapshot false) s.snapshot
  latest : SlotChoice.Answer (flags x) s.latest i.blocks i.frame
  pin : LockImage.Bound i.pin .acquire (count x) (persistent x) s.pin
  guard : TagImage.Bound i.guard ReaderRun.guard s.guard
  tree : TagImage.Bound i.tree (ReaderRun.tree x.current.user.root.isSome (!ok)) s.tree
  directory : TagImage.Bound i.directory (ReaderRun.directory (!ok)) s.directory
  built : TagImage.Bound i.transaction (ReaderRun.build (!ok)) s.transaction
  unwind : Closed x i.cleanup s.cleanup
  transfer : i.tree.output.result = i.directory.output.result ∧
    i.directory.output.result = i.transaction.output.result

def Law :=
  ∀ (x : State) ok,
    ((∃ i : Sample, Started x ok i) ↔ Possible x (.build ok) ∧ ReadService.Fits x (.build ok)) ∧
    ∀ M N E (i : Calls M N E), Started x ok i →
      ReadService.Fits x (.build ok) ∧
      ∀ s, ReadService.Open x s ok → Bound x ok i s

end MVCC.BuildImage

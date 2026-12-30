-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineHistory
import PublicSnapshot

namespace MVCC.MachineSnapshot
open Isolation PublicMap PublicIsolation MachineHistory
open GuardOps (State)

variable {M N E : Type}

def entry (x : State) (s : ServiceOps.State) (i : OpenImage.Calls M N E)
    (r : ReadService.Replies) : Item :=
  ⟨x, s, .acquire i r, x.acquire, s⟩

def Keeps (f : File) (x : State) (s : ServiceOps.State) (c : RangeLog.Ledger)
    (xs : List Item) (y : State) (t : ServiceOps.State) (d : RangeLog.Ledger)
    (g : Handle) (a : Snap) :=
  Run f x.acquire s xs y t c d ∧ y.owns x.db.readers.next g a

-- The two calls can use different surviving owners, writer paths
-- and cursor directions. They must share only the acquired view.
def Agreement (f : File) (x : State) (s : ServiceOps.State) (c : RangeLog.Ledger) :=
  ∃ n dir h v, TreeStorage.Holds f.format x.store x.current.user.root n dir ∧
    ViewAt f x h v ∧
    (∀ xs y t d g a, Keeps f x s c xs y t d g a →
      Replay f x.acquire s xs y t c d ∧
      PublicSnapshot.Surviving f x s n dir h v (xs.map Item.op) y t g a c d) ∧
    ∀ xs y t d g a zs z u r k b,
      Keeps f x s c xs y t d g a → Keeps f x s c zs z u r k b →
      PublicSnapshot.SameReads f x v y z a b

structure Opened (f : File) (x : State) (s : ServiceOps.State) (c : RangeLog.Ledger)
    (i : OpenImage.Calls M N E) (r : ReadService.Replies) : Prop where
  room : ReaderLive.count x + ReaderLive.persistent x < 18446744073709551615
  beginRead : Run f x s [entry x s i r] x.acquire s c c
  returned : ∃ stack, OpenImage.Returned f x s i (.build true) stack
  ready : LiveDriver.Ready f x.acquire s
  compare : Agreement f x s c

-- The prefix starts at an empty store. Every suffix, including
-- those that drop all owners, still gives a complete legal history.
def Law :=
  ∀ f pool bits xs x s c, Start f pool bits →
    Run f (World.empty [] pool) (PhysicalDriver.initial bits pool) xs x s RangeLog.blank c →
    Replay f (World.empty [] pool) (PhysicalDriver.initial bits pool) xs x s RangeLog.blank c ∧
    ((∃ i : OpenImage.Sample, OpenImage.Started x i (.build true)) ↔
      ReaderLive.count x + ReaderLive.persistent x < 18446744073709551615) ∧
    ∀ M N E (i : OpenImage.Calls M N E) (r : ReadService.Replies), r.attempt x = .build true →
      OpenImage.Started x i (r.attempt x) →
      Opened f x s c i r ∧
      ∀ ys y t d, Run f x.acquire s ys y t c d →
        Replay f (World.empty [] pool) (PhysicalDriver.initial bits pool)
          (xs ++ [entry x s i r] ++ ys) y t RangeLog.blank d

end MVCC.MachineSnapshot

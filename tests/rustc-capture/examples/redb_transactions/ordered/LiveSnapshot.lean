-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveDriver

namespace MVCC.LiveSnapshot
open Isolation PublicMap PublicIsolation PublicAnswers LiveDriver
open GuardOps (State)

def entry (x : State) (s : ServiceOps.State) (stack : ReaderLive.Stack) : Item :=
  ⟨x, s, .acquire stack (.build true), x.acquire, s⟩

def Keeps (f : File) (x : State) (s : ServiceOps.State) (c : RangeLog.Ledger)
    (xs : List Item) (y : State) (t : ServiceOps.State) (d : RangeLog.Ledger)
    (owner : Handle) (a : Snap) :=
  Run f x.acquire s xs y t c d ∧ y.owns x.db.readers.next owner a

def Ask (f : File) (x y : State) (t : ServiceOps.State) (owner : Handle)
    (c : RangeLog.Ledger) (q : Query) (b : Answer) :=
  let e := Event.read (M := Rows) (.answer x.db.readers.next owner q b)
  Invoke f y t y t (.service e) ∧ ∃ d, RangeLog.Tick c e d

-- Compare calls on the same reader. Only the common acquisition
-- must have succeeded. Later database errors, closed transactions,
-- owner transfers and independent cursor advances are all permitted.
def Agreement (f : File) (x : State) (s : ServiceOps.State) (c : RangeLog.Ledger) :=
  ∃ n dir h v, TreeStorage.Holds f.format x.store x.current.user.root n dir ∧
    ViewAt f x h v ∧
    (∀ xs y t d g a, Keeps f x s c xs y t d g a →
      Replay f x.acquire s xs y t c d ∧
      PublicSnapshot.Surviving f x s n dir h v (xs.map Item.op) y t g a c d ∧
      ∀ q, Request q → ∀ b, Ask f x y t g d q b ↔
        RangeLog.Permits d x.db.readers.next g q ∧ (bindingAt f x).isSome = true ∧
          b = expected x.current.user.data q) ∧
    ∀ xs y t d g a zs z u r k b,
      Keeps f x s c xs y t d g a → Keeps f x s c zs z u r k b →
      PublicSnapshot.SameReads f x v y z a b

structure Opened (f : File) (x : State) (s : ServiceOps.State)
    (c : RangeLog.Ledger) (stack : ReaderLive.Stack) : Prop where
  beginRead : Run f x s [entry x s stack] x.acquire s c c
  checked : ReaderLive.Derived f x s stack (.build true)
  calls : ReadService.Completed x stack (.build true)
  returns : ReadService.Returns x stack (.build true) ↔
    ReaderLive.count x + ReaderLive.persistent x < 18446744073709551615
  ready : Ready f x.acquire s
  result : Agreement f x s c

def CanRead (f : File) (x : State) (s : ServiceOps.State) (c : RangeLog.Ledger) :=
  (∃ stack, ReaderLive.Bound x stack (.build true)) ∧
  ∀ stack, ReaderLive.Bound x stack (.build true) → Opened f x s c stack

-- Give both the cut after a private prefix and the replay of the
-- entire recorded history from the empty file.
def Law :=
  (∀ f x s c, Ready f x s → RangeLog.Vacant c x.db.readers.next → CanRead f x s c) ∧
  ∀ f pool bits xs x s c, Start f pool bits →
    Run f (World.empty [] pool) (PhysicalDriver.initial bits pool) xs x s RangeLog.blank c →
    Replay f (World.empty [] pool) (PhysicalDriver.initial bits pool) xs x s RangeLog.blank c ∧
    CanRead f x s c ∧
    ∀ stack, ReaderLive.Bound x stack (.build true) → ∀ ys y t d,
      Run f x.acquire s ys y t c d →
      Replay f (World.empty [] pool) (PhysicalDriver.initial bits pool)
        (xs ++ [entry x s stack] ++ ys) y t RangeLog.blank d

end MVCC.LiveSnapshot

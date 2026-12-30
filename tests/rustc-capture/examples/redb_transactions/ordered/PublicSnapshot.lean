-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicAnswers

namespace MVCC.PublicSnapshot
open Isolation PublicMap PublicIsolation PublicAnswers
open GuardOps (State)

abbrev Input := Driver.Input Rows

def beginRead (x : State) : Input := .client (.read (.begin x.db.readers.next))

def Survives (f : File) (x : State) (s : ServiceOps.State)
    (xs : Steps) (y : State) (t : ServiceOps.State) (owner : Handle) (a : Snap)
    (c d : RangeLog.Ledger) :=
  PublicDriver.Run f x.acquire s xs y t c d ∧ y.owns x.db.readers.next owner a

def Consult (f : File) (x y : State) (t : ServiceOps.State) (owner : Handle)
    (c : RangeLog.Ledger) (q : Query) (b : Answer) :=
  let e := Event.read (M := Rows) (.answer x.db.readers.next owner q b)
  PublicDriver.Invoke f y t (.client e) y t ∧ ∃ d, RangeLog.Tick c e d

structure Surviving (f : File) (x : State) (s : ServiceOps.State)
    (n : Nat) (dir : Option Spec.View) (h : Nat) (v : Option Spec.View)
    (xs : Steps) (y : State) (t : ServiceOps.State) (owner : Handle) (a : Snap)
    (c d : RangeLog.Ledger) : Prop where
  replayed : PublicDriver.Replay f x.acquire s xs y t c d
  walked : ∀ m p, d x.db.readers.next m = some p → p.kind = .ownedRange →
    RangeLog.Followed f x.acquire x.db.readers.next y m p ∧
      p.items = consume (scan x.current.user.data p.span.lo p.span.hi p.span.reverse) p.prior
  held : SharedView.ReaderAt f x n dir h v y t a
  answers : Answers f x y.store a.root
  legal : ∀ q, Request q → ∀ b, Consult f x y t owner d q b ↔
    RangeLog.Permits d x.db.readers.next owner q ∧ (bindingAt f x).isSome = true ∧
      b = expected x.current.user.data q

-- Compare every complete point or range result, and arbitrary
-- interleavings of the two ends of a range. A retained registration
-- protects the same pages whether or not this owner serves a query.
structure SameReads (f : File) (x : State) (v : Option Spec.View)
    (y z : State) (a b : Snap) : Prop where
  original : a = x.current.user ∧ b = x.current.user
  equal : ∀ q, Request q → ∀ value,
    QueryCalls.Reply f y.store a.root q value ↔ QueryCalls.Reply f z.store b.root q value
  unique : ∀ q left right, QueryCalls.Reply f y.store a.root q left →
    QueryCalls.Reply f z.store b.root q right → left = right
  absent : bindingAt f x = none → ∀ q data, ¬QueryCalls.Reply f y.store a.root q data
  cleared : bindingAt f x = some none → v = none ∧ x.current.user.data = [] ∧
    ∀ q, Request q → QueryCalls.Reply f y.store a.root q (expected [] q) ∧
      QueryCalls.Reply f z.store b.root q (expected [] q)
  calls : (bindingAt f x).isSome = true →
    SharedView.EqualCalls f v x.current.user.data y.store z.store

def Compare (f : File) (x : State) (s : ServiceOps.State) (c : RangeLog.Ledger) :=
  ∃ n dir h v, TreeStorage.Holds f.format x.store x.current.user.root n dir ∧
    ViewAt f x h v ∧
    (∀ xs y t g a d, Survives f x s xs y t g a c d →
      Surviving f x s n dir h v xs y t g a c d) ∧
    ∀ xs y t g a d zs z u k b r,
      Survives f x s xs y t g a c d → Survives f x s zs z u k b c r →
      SameReads f x v y z a b

def Acquisition (f : File) (x : State) (s : ServiceOps.State) (c : RangeLog.Ledger) :=
  GuardOps.execute x (.build true) = some (some x.current.user, GuardOps.references x.acquire) ∧
  PublicDriver.Invoke f x s (beginRead x) x.acquire s ∧ Compare f x s c

-- No acquisition invariant or well-formed directory is supplied by
-- the client. Both follow from the legal prefix from the empty store.
def Law :=
  ∀ f pool bits xs x s c, Start f pool bits →
    PublicDriver.Run f (World.empty [] pool) (PhysicalDriver.initial bits pool)
      xs x s RangeLog.blank c →
    PublicDriver.Replay f (World.empty [] pool) (PhysicalDriver.initial bits pool)
      xs x s RangeLog.blank c ∧ Acquisition f x s c

end MVCC.PublicSnapshot

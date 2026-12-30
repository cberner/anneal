-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyLive
import SweepHandoff

namespace MVCC.SweepStop
open Reclaim Isolation Driver Driver.Loops PublicMap
open GuardOps (State)

structure Scan where
  tables : SweepImage.Tables
  site : SweepLink.Site
  calls : SweepHandoff.Invocation

def Fits (e : ReturnCode.Early) (a : Scan) :=
  match stage e with
  | .skipped => False
  | .failed => a.calls.stop e.mode a.site ≠ none
  | .finished => a.calls.stop e.mode a.site = none

def Started (scan : Option Scan) (x : State) (s : ServiceOps.State) (e : ReturnCode.Early)
    (b : Flush) (n : Nat) : Prop :=
  match scan with
  | none => stage e = Stage.skipped ∧
    b.extracted = [] ∧ b.processed = [] ∧ EarlyLive.skipped x e n
  | some a => Fits e a ∧ SweepHandoff.Started x e.mode s a.tables a.site a.calls b ∧
    (e.mode = Durability.immediate → DurableRows.Bound x a.tables.input a.tables.data ∧
      n = a.tables.input.memory.length)

-- Early errors have three distinct call histories. Before the
-- first table, no cutoff is issued. At a table error the worker
-- returned after a prefix. On all later failures it processed both
-- tables completely, even if publication never happens.
def Seen (scan : Option Scan) (x : State) (s : ServiceOps.State) (e : ReturnCode.Early)
    (b : Flush) (n : Nat) :=
  EarlyLive.Progress x s e b n ∧
  match scan with
  | none => stage e = .skipped
  | some a => Fits e a ∧ ∃ h p,
    SweepHandoff.Returned x e.mode s a.tables a.site a.calls b h p ∧
    EarlyLive.stores x e n (a.tables.stack h p)

def AtWorker (i : Option Scan) : EarlyCalls.Stage → Prop
  | .prepare _ => True
  | _ => i = none

def Service (i : Option Scan) (f : File) (x : State) (s : ServiceOps.State)
    (n : Nat) (w : Draft Rows) (m : Durability) (st : EarlyCalls.Stage)
    (y : State) (t : ServiceOps.State) :=
  AtWorker i st ∧ EarlyLive.WithScan (Started i) f x s n w m st y t

def Law :=
  ∀ f x s n w m st y t,
    (EarlyLive.Service f x s n w m st y t → ∃ i, Service i f x s n w m st y t) ∧
    ∀ i, PublicDriver.Ready f x s → Service i f x s n w m st y t →
      EarlyLive.Service f x s n w m st y t ∧
      EarlyLive.WithScan (Seen i) f x s n w m st y t

end MVCC.SweepStop

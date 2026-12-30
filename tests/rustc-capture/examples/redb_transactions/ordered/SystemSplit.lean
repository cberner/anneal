-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativePrepare

namespace MVCC.SystemSplit
open Reclaim Isolation ServiceOps

-- The nondurable sweep finishes before the first system root flush.
-- Later writes to system tables can append retirements, but they can
-- neither release a sweep page nor change the unpersisted set.
inductive Tail (c : Config) (g : Stage) (i : Work) (u : State) :
    Work → State → Prop where
  | nil : Tail c g i u i u
  | system {j v k w target} (past : Tail c g i u j v)
      (op : MemoryOps.Call c j v.alloc k w target)
      (borrow : ∀ n, target = some n → ¬g.frozen n) :
    Tail c g i u k { v with alloc := w }

-- Record the service state at extract_if, between the first flush
-- and store_system_freed_pages. Metadata here records every enqueue
-- in order, including pages subsequently diverted to the direct drain.
def Cut (c : Config) (g : Stage) (h : Work) (s : State) (j : Work) (t : State)
    (xs initial : List Nat) :=
  ∃ i u, Run c g h s i u xs ∧ u.alloc.metadata = initial ∧ Tail c g i u j t

def Turns (c : Config) (g : Stage) (h : Work) (s : State) (j : Work) (t : State)
    (xs initial : List Nat) (n : Nat) :=
  Cut c g h s j t xs initial ∧ n = (initial.filter t.pending.pages).length

variable {M : Type}

def Operations (a : Api M) (x : World M) (w : Draft M) (m : Durability)
    (b : Flush) (s t : State) :=
  match m with
  | .immediate => NativePrepare.Operations a x w (.normal .immediate) b s t
  | .deferred => Cut a.config (prepare x w a (.normal .deferred) b.present)
      x.work s b.finalWork t b.extracted b.deferred.initial

def Early (a : Api M) (x : World M) (w : Draft M) (e : ReturnCode.Early)
    (b : Flush) (s t : State) (n : Nat) :=
  match e with
  | .store | .secondFlush | .finalize =>
    Turns a.config (prepare x w a (.normal .deferred) b.present)
      x.work s b.finalWork t b.extracted b.deferred.initial n
  | .pending | .firstFlush =>
    NativePrepare.Operations a x w (.normal .deferred) b s t ∧ n = 0
  | _ => NativePrepare.Operations a x w (.normal e.mode) b s t

structure Seen (c : Config) (g : Stage) (h : Work) (s : State) (j : Work) (t : State)
    (xs initial : List Nat) : Prop where
  run : Run c g h s j t xs
  point : ∃ i u, Run c g h s i u xs ∧ u.alloc.metadata = initial ∧
    u.pending = t.pending ∧ Tail c g i u j t
  before : ∃ added, initial = s.alloc.metadata ++ added
  after : ∃ added, t.alloc.metadata = initial ++ added
  same : t.alloc.metadata = s.alloc.metadata → initial = s.alloc.metadata

def Law :=
  (∀ c g h s j t xs initial, Cut c g h s j t xs initial →
    Seen c g h s j t xs initial) ∧
  (∀ c g h s j t xs initial n, Turns c g h s j t xs initial n →
    (s.alloc.metadata.filter t.pending.pages).length ≤ n ∧
      (t.alloc.metadata = s.alloc.metadata →
        n = (s.alloc.metadata.filter t.pending.pages).length)) ∧
  ∀ M (a : Api M) x w b s t,
    (∀ m, Operations a x w m b s t → NativePrepare.Operations a x w (.normal m) b s t) ∧
    (∀ e n, Early a x w e b s t n → NativePrepare.Operations a x w (.normal e.mode) b s t)

end MVCC.SystemSplit

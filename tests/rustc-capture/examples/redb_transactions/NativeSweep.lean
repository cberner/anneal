-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SweepPlan

namespace MVCC.NativeSweep
open Reclaim Isolation Isolation.Driver SweepPlan
open Isolation.Driver.Loops (Batch)

variable {M : Type}

-- The tracker marks nothing after a failed scan. The failure offset
-- counts completed page lists, within the system pass for a deferred
-- sweep. Both the freed vector and every replacement are computed by
-- the callbacks, including on a path ending in an error.
def before (m : Durability) (d s : Batch) : Option Nat → Jobs
  | none => jobs d s
  | some n => prefixJobs m d s n

def marked (d s : Batch) : Option Nat → List Nat
  | none => d.ids ++ s.ids
  | some _ => []

structure Trace (x : World M) (m : Durability) (stop : Option Nat)
    (raw : QueueIndex.Input) (mem : Unpersisted.State) (data system : List Row)
    (d s : Batch) (out : Output) : Prop where
  loaded : QueueIndex.Loaded x m raw data system
  aligned : Unpersisted.Matches x.window.durable x.disk mem
  schedule : both x.window x.db.clock m data system = some (d, s)
  calls : perform m mem (before m d s stop) = some out

def supply (b : Flush) (system : List Row) (d s : Batch) (stop : Option Nat)
    (out : Output) : Flush :=
  { b with present := QueueIndex.present system, processed := marked d s stop,
           extracted := out.released }

def Supplied (x : World M) (m : Durability) (stop : Option Nat) (b : Flush) :=
  ∃ raw mem data system d s out,
    Trace x m stop raw mem data system d s out ∧ b = supply b system d s stop out

def Abort (x : World M) (e : ReturnCode.Early) (b : Flush) :=
  match Loops.stage e with
  | .skipped => b.extracted = [] ∧ b.processed = []
  | .failed => ∃ n, Supplied x e.mode (some n) b
  | .finished => Supplied x e.mode none b

def Eligible (x : World M) (m : Durability) (b : Flush) :=
  b.extracted.Nodup ∧ ∀ p, p ∈ b.extracted → Prior x m b p

-- This call takes place after settlement, with the savepoint bound
-- saved by the first writer. Its callback neither tests nor mutates
-- pending membership. On error scan just the completed input prefix.
def later (w : Window) (purge : Nat) (rows : List Row) :=
  (Cutoff.query w (.after purge)).bind fun hi =>
    (plan w .immediate .data rows hi none rows).bind fun d =>
      (perform .immediate Unpersisted.clear (tag .data d)).map fun out =>
        (out.released, d.ids)

def Law :=
  ∀ M (x : World M),
    (∀ m stop raw mem data system,
      QueueIndex.Loaded x m raw data system →
      Unpersisted.Matches x.window.durable x.disk mem →
      ∃ d s out, Trace x m stop raw mem data system d s out ∧
        Applied x m (before m d s stop) out) ∧
    (∀ m b, Supplied x m none b → Loops.Executed x m b ∧ Eligible x m b) ∧
    (∀ e b, Abort x e b → Loops.Stopped x e b ∧ Eligible x e.mode b) ∧
    ∀ purge file rows, QueueIndex.Published x file rows →
      Decoded x.disk rows ∧
      ∀ n, let rs := rows.take n
        let ps := pages x.window purge rs
        later x.window purge rs = some (ps, transactions x.window purge rs) ∧
        ps.Nodup ∧ ∀ p, p ∈ ps → Due x.window purge x.disk p

end MVCC.NativeSweep

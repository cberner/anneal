-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativePrepare

namespace MVCC.DirectDrain
open Reclaim Isolation ServiceOps

-- The direct drains take a vector, not another table iterator.
-- Deferred entries require an actual successful claim on each page.
-- After the durable memory call no unpersisted entries remain.
def stage (w : Window) (m : Durability) : Stage :=
  ⟨w, w.latest, .direct m, none, fun _ => False⟩

inductive Calls (w : Window) (m : Durability) :
    Disk → State → List Nat → State → Prop where
  | done {d s} : Calls w m d s [] s
  | step {d s t p ps bits free}
      (give : BitmapPool.Release ⟨d.arena.store, s.alloc.free⟩
        s.alloc.bitmap p bits free)
      (tail : Calls w m (release d p) (s.returned (stage w m) p bits free) ps t) :
      Calls w m d s (p :: ps) t

-- Keep a checkable reply for each call, in the original order,
-- including the pending and private sets *at that call*.
inductive Checked (w : Window) (m : Durability) :
    Disk → State → List Nat → State → Prop where
  | done {d s} : Checked w m d s [] s
  | step {d s t p ps bits free}
      (answer : Reply (stage w m) s p)
      (give : BitmapPool.Release ⟨d.arena.store, s.alloc.free⟩
        s.alloc.bitmap p bits free)
      (tail : Checked w m (release d p) (s.returned (stage w m) p bits free) ps t) :
      Checked w m d s (p :: ps) t

variable {M : Type}

def hand (s : State) (id : Nat) (pass : Pass) (recorded : List Nat) : State :=
  let taken := Shards.take s.alloc.privateSet
  let pending := match pass.mode with
    | .immediate => Unpersisted.clear
    | .deferred => Unpersisted.extend s.pending id pass.post taken.1 recorded
  ⟨{ s.alloc with
    privateSet := taken.2, user := .closed,
    restored := [], deferred := [], metadata := [] }, pending⟩

def vector (x : World M) (pass : Pass) (b : Flush) (failed : Bool) : List Nat :=
  match pass with
  | .normal .immediate => b.queues.direct
  | .normal .deferred => if failed then [] else b.deferred.direct
      (DeferredQueue.test x.window.durable (b.plan x pass) b.finalWork.disk)
  | .epilogue _ => []

-- The M3 table service identifies the user pages in PageTracker's
-- close result. The system phase cannot retire any of those pages.
def Recorded (b : Flush) (tracked : List Nat) :=
  tracked.Nodup ∧ ∀ p, p ∈ tracked →
    p ∈ b.finalWork.ledger.members ∧ b.owner p = .data

def Return (x : World M) (w : Draft M) (pass : Pass) (b : Flush)
    (failed : Bool) (s : State) (tracked : List Nat) (t : State) :=
  let y := install x w pass b failed
  Calls y.window pass.mode y.disk (hand s x.db.clock pass tracked)
    (vector x pass b failed) t

def Finished (a : Api M) (x : World M) (w : Draft M) (pass : Pass) (b : Flush)
    (failed : Bool) (s : State) (tracked : List Nat) (t : State) :=
  let y := install x w pass b failed
  let z := complete x pass b failed y
  let u := hand s x.db.clock pass tracked
  let xs := vector x pass b failed
  Aligned a.config y.window.durable y.work u ∧
    Checked y.window pass.mode y.disk u xs t ∧
    Aligned a.config z.window.durable z.work t ∧
    (failed = false → NativePrepare.Linked a z t)

def Law :=
  ∀ M (a : Api M) x w pass b failed s tracked t, Laws a → Valid a x → x.active w →
    Prepared a x w pass b → Aligned a.config x.window.durable b.finalWork s →
    Current b.finalWork s →
    (pass.mode = .deferred → Recorded b tracked ∧ ∀ p, b.finalWork.adopted p = none) →
    (pass.post = true → x.now = x.window.durable) →
    Return x w pass b failed s tracked t → Finished a x w pass b failed s tracked t

end MVCC.DirectDrain

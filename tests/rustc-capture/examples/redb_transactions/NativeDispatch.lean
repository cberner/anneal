-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativePost
import RollbackOps
import WriterNative
import Driver

namespace MVCC.NativeDispatch
open Reclaim Isolation ServiceOps NativePrepare

variable {M : Type}

-- Only a usable database can enter another writer. After an early
-- storage error the physical service can have abandoned private pages.
-- Readers still observe the header given by the driver.
def Usable (a : Api M) (x : World M) (s : State) :=
  x.db.invalid = false → Linked a x s

-- The close result is from the user phase. The service labels those
-- pages as user pages in the final ledger. A failed registration has
-- no direct calls, even though the new version is already visible.
structure Full (a : Api M) (x : World M) (w : Draft M) (s : State)
    (m : Durability) (b : Flush) (t : State) : Prop where
  scan : Scanned x m s none b
  finish : Finish a x w (.normal m) b s t

structure Register (x : World M) (w : Draft M) (b : Flush) (t : State)
    (tracked : List Nat) (failed : Bool) (out : State) : Prop where
  owner : ∀ p, p ∈ tracked → p ∈ b.finalWork.ledger.members ∧ b.owner p = .data
  returned : DirectDrain.Return x w (.normal .deferred) b failed t tracked out

inductive Call (a : Api M) (x : World M) (w : Draft M) (s : State)
    (tracked : List Nat) :
    Draft M → Bool → Outcome.Request → World M → State → Prop where
  | record {j t} (quick : Bool)
      (ops : Run a.config (prepare x w a (.normal .immediate) (fun _ _ => False))
        x.work s j t []) :
      Call a x w s tracked w quick .record (discard x w (.before .immediate) j.disk) t
  | interrupted {t} (b : Flush) (quick : Bool) (e : ReturnCode.Early)
      (possible : e.possible (ReturnCode.policy quick x.db.repair) = true)
      (mode : allowed x e.mode) (stop : Interrupted x s e b)
      (ops : NativePrepare.Operations a x w (.normal e.mode) b s t) :
      Call a x w s tracked w quick (.preparation e)
        (discardAfter x w (.before e.mode) b.finalWork.disk b.processed) t
  | disk {t} (b : Flush) (failure : MVCC.Publication.Error)
      (ok : Full a x w s .immediate b t) :
      Call a x w s tracked (b.close w) b.quick (.disk failure)
        (discardAfter x (b.close w) (.before .immediate) b.finalWork.disk b.processed) t
  | io {t} (b : Flush) (quick : Bool) (mode : allowed x .deferred)
      (ok : Full a x w s .deferred b t) :
      Call a x w s tracked (b.close w) quick (.barrier b.stored .io)
        (discardAfter x (b.close w) (.before .deferred) b.finalWork.disk b.processed) t
  | lookup {t out} (b : Flush) (quick : Bool) (mode : allowed x .deferred)
      (ok : Full a x w s .deferred b t)
      (handoff : Register x w b t tracked true out) :
      Call a x w s tracked (b.close w) quick (.barrier b.stored .lookup)
        (install x w (.normal .deferred) b true) out
  | register {t out} (b : Flush) (quick : Bool) (pin : ReturnCode.Pin)
      (mode : allowed x .deferred) (ok : Full a x w s .deferred b t)
      (handoff : Register x w b t tracked pin.failed out) :
      Call a x w s tracked (b.close w) quick (.barrier b.stored (.register pin))
        (complete x (.normal .deferred) b pin.failed
          (install x w (.normal .deferred) b pin.failed)) out
  | durable {t mid out sweep z} (b : Flush) (policy : Outcome.Policy)
      (ok : Full a x w s .immediate b t)
      (calls : DirectDrain.Return x w (.normal .immediate) b false t tracked mid)
      (room : fits (fresh (Driver.primary x w b).db))
      (post : NativePost.RunPost a (Driver.primary x w b) mid
        (Cutoff.purge x.tracker.saves) sweep z out) :
      Call a x w s tracked (b.close w) b.quick (.write policy sweep) z out

inductive Commit (a : Api M) (x : World M) (s : State) :
    Draft M → Bool → Outcome.Request → World M → State → Prop where
  | directory {w j t} (quick : Bool) (m : Durability)
      (active : x.active w) (mode : allowed x m) (closed : x.db.leak ≠ .openTable)
      (ops : MemoryOps.Run a.config x.work s.alloc j t) :
      Commit a x s w quick (.directory m) (discard x w (.before m) j.disk)
        { s with alloc := t }
  | flush {w root binding j t recorded offered quick req y out}
      (data : NativePrepare.Directory a x w s root binding j t recorded)
      (rest : Call a (x.flushed w root j) (Writers.finishData w root j.ledger.members)
        (shut t s) recorded offered quick req y out) :
      Commit a x s offered quick req y out

inductive Cancel (a : Api M) (x : World M) (s : State) :
    Draft M → Cancellation.Input → World M → State → Prop where
  | stop {w j alloc order t} (r : Cancellation.Input) (live : x.active w)
      (ops : MemoryOps.Run a.config x.work s.alloc j alloc)
      (calls : RollbackOps.Unwind j alloc r order t) :
      Cancel a x s { w with allocated := j.ledger.members } r (Driver.rolled x w j r)
        { s with alloc := t }

def Published (x : World M) (w : Draft M) (quick : Bool) (req : Outcome.Request) :=
  ∀ created restore,
    WriterNative.commit x.db w created quick restore x.changed req =
      some (WriterNative.report x.db w created req.expected) ∧
    WriterNative.Across x.db w req.expected

def Law :=
  ∀ M (a : Api M) x s, Laws a → Valid a x → Usable a x s →
    (∀ w quick req y out, Commit a x s w quick req y out →
      Driver.Commit a x w quick req y ∧ Published x w quick req ∧ Usable a y out) ∧
    ∀ w r y out, Cancel a x s w r y out →
      Driver.Cancel a x w r y ∧ WriterNative.Across x.db w r.expected ∧ Linked a y out

end MVCC.NativeDispatch

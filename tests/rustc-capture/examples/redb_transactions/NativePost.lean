-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectDrain

namespace MVCC.NativePost
open Reclaim Isolation NativePrepare ServiceOps

variable {M : Type}

-- The writer lock has not changed hands. The first memory call has
-- already installed a durable root and settled the old tracker pins.
structure Primary (a : Api M) (x : World M) (s : State) : Prop where
  valid : Valid a x
  available : Writers.continuable x.db
  closed : x.db.leak ≠ .openTable
  source : x.source.id = x.now
  settled : x.now = x.window.durable
  empty : x.work = Work.start x.disk x.db.clock
  physical : Linked a x s

-- A callback in the epilogue uses the same allocator as the durable
-- commit. No second writer is started by a failed extraction. The
-- unconsumed suffix contributes no releases or processed ids.
def PrefixWork (a : Api M) (x : World M) (s : State) (purge : Nat)
    (j : Work) (t : State) (ps : List Nat) :=
  Run a.config (prepare x (Writers.start x.db) a (.epilogue purge)
    (fun _ _ => False)) x.work s j t ps

-- Select a job only for a nonempty callback list. Both successful
-- and failed registration follow a second memory publication.
inductive Next (a : Api M) (x : World M) (s : State) (purge : Nat) :
    List Nat → List Nat → Outcome.Job → World M → State → Prop where
  | idle (ids job) : Next a x s purge [] ids job x s
  | failure {p ps ids job j t} (failed : Driver.Failure job)
      (ops : PrefixWork a x s purge j t (p :: ps)) :
      Next a x s purge (p :: ps) ids job (Driver.interrupted x j) t
  | save {b mid t} (pin : ReturnCode.Pin) (fired : b.extracted ≠ [])
      (ok : Finish a x.start (Writers.start x.db) (.epilogue purge) b s mid)
      (calls : DirectDrain.Return x.start (Writers.start x.db)
        (.epilogue purge) b pin.failed mid [] t) :
      Next a x s purge b.extracted b.processed
        (.save b.system false b.stored.system pin)
        (install x.start (Writers.start x.db) (.epilogue purge) b pin.failed) t

inductive RunPost (a : Api M) (x : World M) (s : State) (purge : Nat) :
    Outcome.Sweep → World M → State → Prop where
  | interrupted {file rows j t ps ids} (n : Nat)
      (table : QueueIndex.Published x file rows)
      (read : NativeSweep.later x.window purge (rows.take n) = some (ps, ids))
      (calls : PrefixWork a x s purge j t ps) :
      RunPost a x s purge (.extract (Driver.bounded purge)) (Driver.interrupted x j) t
  | scanned {file rows ps ids job y t}
      (table : QueueIndex.Published x file rows)
      (read : NativeSweep.later x.window purge rows = some (ps, ids))
      (next : Next a x s purge ps ids job y t) :
      RunPost a x s purge (Driver.select purge job ps) y t

def success : Outcome.Sweep → Bool
  | .empty _ => true
  | .freed _ _ _ (.save _ false _ pin) => !pin.failed
  | _ => false

def Law :=
  ∀ M (a : Api M) x s purge sweep y t, Laws a → Primary a x s →
    RunPost a x s purge sweep y t → Driver.Post a x purge sweep y ∧
      (success sweep = true → Linked a y t)

end MVCC.NativePost

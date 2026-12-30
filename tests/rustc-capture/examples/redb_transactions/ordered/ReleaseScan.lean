-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostCalls
import NativePost

namespace MVCC.ReleaseScan
open Reclaim Isolation ServiceOps

variable {M : Type}

-- Keep the release list visible across the boundary to the caller.
-- In particular, the failed extraction branch returns no page list,
-- even though its successful prefix may have freed several pages.
inductive Service (a : Api M) (x : World M) (s : State) (purge : Nat) :
    List Nat → Outcome.Sweep → World M → State → Prop where
  | interrupted {file rows j t ps ids} (n : Nat)
      (table : QueueIndex.Published x file rows)
      (read : NativeSweep.later x.window purge (rows.take n) = some (ps, ids))
      (calls : NativePost.PrefixWork a x s purge j t ps) :
      Service a x s purge ps (.extract (Driver.bounded purge)) (Driver.interrupted x j) t
  | scanned {file rows ps ids job y t}
      (table : QueueIndex.Published x file rows)
      (read : NativeSweep.later x.window purge rows = some (ps, ids))
      (next : NativePost.Next a x s purge ps ids job y t) :
      Service a x s purge ps (Driver.select purge job ps) y t

def releases (stack : Option PostCalls.Stack) :=
  match stack with
  | none => []
  | some s => s.worker.calls.map PostFrames.Visit.page

def Law :=
  ∀ M (a : Api M) x s purge sweep y t,
    (NativePost.RunPost a x s purge sweep y t ↔
      ∃ ps, Service a x s purge ps sweep y t) ∧
    ∀ ps, Service a x s purge ps sweep y t →
      (∃ stack, PostCalls.Bound ps sweep stack) ∧
      ∀ stack, PostCalls.Bound ps sweep stack →
        releases stack = ps ∧ PostCalls.Seen ps sweep stack

end MVCC.ReleaseScan

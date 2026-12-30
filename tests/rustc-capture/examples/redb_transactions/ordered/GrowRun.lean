-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowOps

namespace MVCC.GrowRun
open FileGrowth GrowOps DeviceCall

def branches : Route → List Nat
  | .first => [0]
  | .whole => [1, 0]
  | .fill => [1, 1, 1]
  | .extra => [1, 1, 0]

def file : Reply → List Nat
  | some .resize => [1]
  | some .sync => [0, 1]
  | none => [0, 0]

-- The effects are in reverse order. On success resize_to receives
-- the same layout as set_layout. Neither executes on either error.
def calls (f : Format) (y : Layout) (n : Nat) : Reply → List Effect
  | some .resize => [.resize (y.len f), .calculate n f]
  | some .sync => [.sync, .resize (y.len f), .calculate n f]
  | none => [.install f y, .allocators f y, .sync, .resize (y.len f), .calculate n f]

def query (f : Format) (x : Layout) (k : Nat) (r : Route) (y : Layout)
    (n : Nat) (e : Reply) : Request State :=
  ⟨MirEvidenceExtendMir.body_grow, ExtendMir.grow, device r y e, start f x k,
    branches r ++ 1 :: file e,
    fun s => s.locals 0 = .reply e ∧ s.effects = calls f y n e ∧ s.due⟩

def request (f : Format) (x : Layout) (k : Nat) (e : Reply) :=
  query f x k (route f x k) (after f x k) (target f x k * f.size) e

-- The page number devotes 20 bits each to region and base-page
-- index. Check the new count, including any trailing region, before
-- admitting an execution with a representable layout.
structure Fits (f : Format) (x : Layout) (k : Nat) : Prop where
  math : GrowMath.Input f x k
  size : f.size < 4294967296
  capacity : f.capacity ≤ 1048576
  header : f.header < 4294967296
  regions : (after f x k).count ≤ 1048576

def Law :=
  ∀ f x k, Fits f x k → ∀ e, Valid (request f x k e)

end MVCC.GrowRun

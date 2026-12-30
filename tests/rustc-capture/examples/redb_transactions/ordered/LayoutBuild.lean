-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionBuild

namespace MVCC.LayoutBuild
open FileGrowth GrowMath LayoutOps MirEvidenceExtendMir DeviceCall

inductive Branch where
  | small
  | exactFit
  | partialFit

def branch (x : Layout) : Branch :=
  if x.full = 0 then .small else if x.tail = 0 then .exactFit else .partialFit

def mode : Branch → Mode
  | .small => .small
  | .exactFit => .exactFit
  | .partialFit => .partialFit

def decisions : Branch → List Nat
  | .small => [1]
  | .exactFit => [0, 1, 0, 0]
  | .partialFit => [0, 1, 1, 1, 1]

-- Calculate the trailing region only for a positive remainder.
-- Both constructors receive the original header size.
def nested (f : Format) (x : Layout) : Branch → List Event
  | .exactFit => [.create (full f)]
  | _ => [.calculate (portion f x) f, .create (full f)]

def query (f : Format) (x : Layout) (n : Nat) (r : Branch) : Request State :=
  request body_calculate ExtendMir.calculate (mode r)
    (start (.number n) (.number f.capacity) (.number f.header) (.number f.size))
    (decisions r) (.built (build f x)) (nested f x r)

def Constructed (f : Format) (x : Layout) (n : Nat) :=
  Valid (query f x n (branch x)) ∧ RegionBuild.Ready f ∧
    (0 < x.tail → RegionBuild.Checked f x.tail)

def Law :=
  (∀ f x, LayoutMath.Input f x → Constructed f x (current f x)) ∧
  ∀ f x k, GrowRun.Fits f x k → LayoutMath.row f f.capacity < word →
    Constructed f (after f x k) (target f x k * f.size)

end MVCC.LayoutBuild

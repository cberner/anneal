-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrowRun

namespace MVCC.LayoutMath
open FileGrowth GrowMath

def row (f : Format) (n : Nat) := f.header * f.size + n * f.size
def base (f : Format) (i : Nat) := f.size + i * row f f.capacity
def index (x : Layout) := x.count - 1
def width (f : Format) (x : Layout) := if x.tail = 0 then f.capacity else x.tail
def quotient (f : Format) (x : Layout) := current f x / region f
def remainder (f : Format) (x : Layout) := current f x - quotient f x * region f

-- Even when the whole file fits in one partial region, computing
-- its base evaluates the stride of a full region first.
structure Input (f : Format) (x : Layout) : Prop where
  positive : 0 < f.size
  size : f.size < 4294967296
  capacity : f.capacity ≤ 1048576
  header : f.header < 4294967296
  stride : row f f.capacity < word
  proper : x.proper f
  count : x.count ≤ 1048576
  file : x.len f < word

structure Checked (f : Format) (x : Layout) : Prop where
  input : Input f x
  capacity : 0 < f.capacity
  regions : 0 < x.count
  last : index x < x.count
  position : (x.tail = 0 → index x < x.full) ∧ (0 < x.tail → index x = x.full)
  extent : 0 < width f x ∧ width f x ≤ f.capacity
  bytes : x.full * region f + portion f x = current f x
  usable : current f x < word
  regionBytes : 0 < region f ∧ region f < word
  parts : quotient f x = x.full ∧ remainder f x = portion f x
  lower : x.full * region f ≤ current f x
  upper : current f x < (x.full + 1) * region f
  length : base f (index x) + row f (width f x) = x.len f

def Law :=
  (∀ f x, Input f x → Checked f x) ∧
  ∀ f x k, GrowRun.Fits f x k → row f f.capacity < word →
    Input f x ∧ Input f (after f x k)

end MVCC.LayoutMath

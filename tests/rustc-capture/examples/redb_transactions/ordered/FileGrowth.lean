-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Pages
import Init.Data.Nat.Lemmas

namespace MVCC.FileGrowth

-- The header page precedes the regions. Their individual header
-- sizes are measured in base pages. A multiple of the capacity has
-- no trailing region, even for exactly one region's worth of data.
structure Format where
  size : Nat
  capacity : Nat
  header : Nat

structure Layout where
  full : Nat
  tail : Nat

def Layout.slots (x : Layout) (f : Format) := x.full * f.capacity + x.tail

def Layout.count (x : Layout) :=
  if x.tail = 0 then x.full else x.full + 1

def Layout.len (x : Layout) (f : Format) :=
  (1 + x.count * f.header + x.slots f) * f.size

def Layout.proper (x : Layout) (f : Format) :=
  0 < x.slots f ∧ x.tail < f.capacity

def calculate (f : Format) (n : Nat) : Layout :=
  ⟨n / f.capacity, n % f.capacity⟩

inductive Route where
  | first
  | whole
  | fill
  | extra

-- The strict comparison is significant. At equality the allocator
-- asks for another full region beyond the partially filled one.
def route (f : Format) (x : Layout) (k : Nat) :=
  if x.full = 0 then Route.first
  else if x.tail = 0 then .whole
  else if 2 * 2 ^ k < f.capacity - x.tail then .fill else .extra

def demand (f : Format) (x : Layout) (k : Nat) : Route → Nat
  | .first => max (x.slots f * 2) (x.slots f + 2 ^ k * 2)
  | .whole | .fill => (x.full + 1) * f.capacity
  | .extra => (x.full + 2) * f.capacity

def target (f : Format) (x : Layout) (k : Nat) :=
  demand f x k (route f x k)

def after (f : Format) (x : Layout) (k : Nat) :=
  calculate f (target f x k)

-- Positions use base-page units. A new block must start at an
-- order-aligned index and lie wholly in a single region.
def Extension (f : Format) (x y : Layout) (p : M1.Page) :=
  let base := p.region * f.capacity
  p.stop ≤ f.capacity ∧ x.slots f ≤ base + p.start ∧ base + p.stop ≤ y.slots f

structure Expanded (f : Format) (x : Layout) (k : Nat) : Prop where
  proper : (after f x k).proper f
  slots : (after f x k).slots f = target f x k
  count : x.count ≤ (after f x k).count
  space : x.slots f < (after f x k).slots f
  length : x.len f < (after f x k).len f
  aligned : 2 ^ k ∣ f.capacity →
    ∃ p, p.order = k ∧ Extension f x (after f x k) p

def Law :=
  (∀ f n, 0 < f.capacity →
    (calculate f n).slots f = n ∧ (calculate f n).tail < f.capacity) ∧
  ∀ f x k, 0 < f.size → x.proper f → 2 ^ k ≤ f.capacity → Expanded f x k

end MVCC.FileGrowth

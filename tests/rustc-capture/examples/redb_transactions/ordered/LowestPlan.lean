-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TakePlan

namespace MVCC.LowestPlan
open BitmapOps
open MergePlan (Region)
open TakePlan (Levels Input take)
open RegionLimits (Valid)

inductive Decision where
  | first
  | miss
  | improve
  | retain

structure Turn where
  before : Grid
  order : Nat
  levels : Levels
  decision : Decision
  loser : Option M1.Page

-- The first success is mandatory. Each subsequent order through
-- max_order gets one alloc_inner call, even after a miss. The
-- losing grant goes through free_inner before the next order.
inductive Race (r : Region) (a : Grid) (z d : Nat) :
    Nat → M1.Page → Grid → List Turn → Prop where
  | first {l i} (ok : Input r a z l) (found : (take r a z d l).index = some i) :
    Race r a z d d ⟨z, i, d⟩ (take r a z d l).grid [⟨a, d, l, .first, none⟩]
  | miss {n p b past l} (prior : Race r a z d n p b past) (next : n < r.top)
      (ok : Input r b z l) (full : (take r b z (n+1) l).index = none) :
    Race r a z d (n+1) p b (past ++ [⟨b, n+1, l, .miss, none⟩])
  | improve {n p b past l j} (prior : Race r a z d n p b past) (next : n < r.top)
      (ok : Input r b z l) (found : (take r b z (n+1) l).index = some j)
      (wins : (M1.Page.mk z j (n+1)).start < p.start) :
    Race r a z d (n+1) ⟨z, j, n+1⟩ (MergePlan.free r (take r b z (n+1) l).grid p).grid
      (past ++ [⟨b, n+1, l, .improve, some p⟩])
  | retain {n p b past l j} (prior : Race r a z d n p b past) (next : n < r.top)
      (ok : Input r b z l) (found : (take r b z (n+1) l).index = some j)
      (loses : p.start ≤ (M1.Page.mk z j (n+1)).start) :
    Race r a z d (n+1) p (MergePlan.free r (take r b z (n+1) l).grid ⟨z, j, n+1⟩).grid
      (past ++ [⟨b, n+1, l, .retain, some ⟨z, j, n+1⟩⟩])

-- Converting both indices to base pages preserves exactly the same
-- comparison as converting them to pages at the requested order.
def index (d : Nat) (p : M1.Page) := p.index * 2 ^ (p.order - d)

structure Ranked (r : Region) (a : Grid) (z d n : Nat) (p : M1.Page)
    (b : Grid) (ts : List Turn) : Prop where
  region : p.region = z
  low : d ≤ p.order
  high : p.order ≤ n
  valid : Valid r b p
  scale : index d p * 2 ^ d = p.start
  count : ts.length = n - d + 1
  rank : ∃ k, k ≤ n ∧ Reservation.Rank a z d k p b

def Law :=
  (∀ d (p q : M1.Page), d ≤ p.order → d ≤ q.order →
    (index d p < index d q ↔ p.start < q.start)) ∧
  (∀ r a z d n p b ts, Race r a z d n p b ts → Ranked r a z d n p b ts) ∧
  ∀ r a z d p b ts, Race r a z d r.top p b ts →
    (∃ c, Reservation.Split b p c ⟨z, index d p, d⟩) ∧
    ∀ c i, Reservation.Split b p c ⟨z, i, d⟩ →
      i = index d p ∧ Valid r c ⟨z, i, d⟩ ∧ Reservation.Pick a true ⟨z, i, d⟩ c

end MVCC.LowestPlan

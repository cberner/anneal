-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapPool

namespace MVCC.Reservation
open Buddy BitmapOps BitmapPool Pages

-- A successful alloc_inner follows a bitmap hit and zero or more
-- returns from recursion. It keeps the left child of every split.
-- Hints and the upper bound of each order are service inputs.
inductive Take (a : Grid) : M1.Page → Grid → Prop where
  | hit {p hints} (found : locate a p hints) :
    Take a p (BitmapOps.put a p true)
  | split {r i d b} (parent : Take a (whole r i d) b) :
    Take a (left r i d) (BitmapOps.put b (right r i d) false)

-- The failed initial attempt can change the region hints but leaves
-- the per-order free sets untouched. A growth call installs at least
-- one new extent before the second attempt.
inductive Grow (s : Store) (a : Grid) : Bool → Grid → Prop where
  | same : Grow s a false a
  | more {g b p c} (prior : Grow s a g b) (new : Extends s b [] p)
      (install : Give b p c) : Grow s a true c

-- alloc_lowest starts with the requested order, probes higher orders
-- in sequence and gives back exactly the loser of each comparison.
-- Unsuccessful probes have no leaf-bit effect. The rank is the index
-- scaled to a common unit, with ties going to the previous best.
inductive Rank (a : Grid) (r d : Nat) : Nat → M1.Page → Grid → Prop where
  | initial {i b} (first : Take a ⟨r, i, d⟩ b) : Rank a r d d ⟨r, i, d⟩ b
  | improve {n p b j k c z} (prior : Rank a r d n p b) (higher : n < k)
      (candidate : Take b ⟨r, j, k⟩ c) (wins : (M1.Page.mk r j k).start < p.start)
      (release : Give c p z) : Rank a r d k ⟨r, j, k⟩ z
  | retain {n p b j k c z} (prior : Rank a r d n p b) (higher : n < k)
      (candidate : Take b ⟨r, j, k⟩ c) (loses : p.start ≤ (M1.Page.mk r j k).start)
      (release : Give c ⟨r, j, k⟩ z) : Rank a r d k p z

inductive Split : Grid → M1.Page → Grid → M1.Page → Prop where
  | done {a p} : Split a p a p
  | divide {a r i d b q} (next : Split (BitmapOps.put a (right r i d) false) (left r i d) b q) :
    Split a (whole r i d) b q

inductive Pick (a : Grid) : Bool → M1.Page → Grid → Prop where
  | normal {p b} (hit : Take a p b) : Pick a false p b
  | lowest {p n q b c} (best : Rank a p.region p.order n q b) (split : Split b q c p) :
    Pick a true p c

def Issue (s : Store) (a : Grid) (grow low : Bool) (n : Nat) (after : Grid) (free : Pool) :=
  ∃ b, Grow s a grow b ∧ Pick b low (page n) after ∧ Contents after free

def Law :=
  (∀ arena a grow low p b free, Issue arena.store a grow low p b free →
      BitmapPool.Issue arena a p b free) ∧
  ∀ s a low p b free, Issue s a false low p b free → ∃ q, used a q = false

end MVCC.Reservation

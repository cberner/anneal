-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FileGrowth
import Reservation
import RollbackOps

namespace MVCC.ExtendGrid
open BitmapOps BitmapPool FileGrowth Pages

def address (f : Format) (r i : Nat) := r * f.capacity + i
def first (f : Format) (p : M1.Page) := address f p.region p.start
def last (f : Format) (p : M1.Page) := address f p.region p.stop

def available (a : Grid) (r i : Nat) :=
  ∃ p, used a p = false ∧ RollbackOps.contains p r i

def Held (f : Format) (s : Store) (n : Nat) :=
  ∀ p, Live s p → last f (page p) ≤ n

def Below (f : Format) (a : Grid) (n : Nat) :=
  ∀ p, used a p = false → p.stop ≤ f.capacity ∧ last f p ≤ n

-- Record each free_inner call in the order of the region loop.
-- A newly created region starts with no free bits. Splits of the
-- new space can vary, but neither gaps nor overlap are allowed.
inductive Steps (f : Format) (a : Grid) (n : Nat) : Grid → Nat → Prop where
  | start : Steps f a n a n
  | add {b c p} (past : Steps f a n b (first f p)) (bound : p.stop ≤ f.capacity)
      (put : Give b p c) : Steps f a n c (last f p)

structure Grown (f : Format) (s : Store) (a : Grid) (n : Nat)
    (b : Grid) (m : Nat) : Prop where
  grow : Reservation.Grow s a true b
  bound : Below f b m
  free : ∀ r i, i < f.capacity → (available b r i ↔ available a r i ∨
    (n ≤ address f r i ∧ address f r i < m))

def Law :=
  ∀ f s a n b m, Held f s n → Below f a n → Steps f a n b m → n < m →
    Grown f s a n b m

end MVCC.ExtendGrid

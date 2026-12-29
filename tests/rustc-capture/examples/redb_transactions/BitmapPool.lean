-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BitmapOps

namespace MVCC.BitmapPool
open Buddy BitmapOps Pages

-- List the unset leaf bits exactly once, independently of the hint
-- levels. A reserved candidate (held) has already been marked used,
-- but has not been issued to the caller. In alloc_lowest two such
-- candidates can coexist until free_inner returns one of them.
def Lists (a : Grid) (free : Pool) :=
  ∀ p, used a p = false ↔ p ∈ free

def Contents (a : Grid) (free : Pool) :=
  Lists a free ∧ free.Nodup

-- The length before extending the file bounds old allocations, including
-- any unused or reserved extents. New space starts beyond this bound.
def Extends (s : Store) (a : Grid) (held : Pool) (p : M1.Page) :=
  ∃ old, old ≤ p.start ∧
    (∀ n, Live s n → (page n).region = p.region → (page n).stop ≤ old) ∧
    ∀ q, used a q = false ∨ q ∈ held → q.region = p.region → q.stop ≤ old

-- Follow the stores in alloc_inner, alloc_lowest and free_inner. Let
-- a caller choose the region, order, hints and losing candidate freely.
-- None of these policy decisions may authorize issuing a busy extent.
inductive Step (s : Store) : Grid → Pool → Grid → Pool → Prop where
  | take {a p held hints} (hit : locate a p hints) :
      Step s a held (BitmapOps.put a p true) (p :: held)
  | give {a p held} :
      Step s a (p :: held) (BitmapOps.put a p false) held
  | split {a r i d held} :
      Step s a (whole r i d :: held)
        (BitmapOps.put a (right r i d) false) (left r i d :: held)
  | merge {a p held} (free : used a (buddy p) = false) :
      Step s a (p :: held) (BitmapOps.put a (buddy p) true) (parent p :: held)
  | choose {a p q held} : Step s a (p :: q :: held) a (q :: p :: held)
  | grow {a p held} (extra : Extends s a held p) :
      Step s a held a (p :: held)
  | shrink {a p held} : Step s a (p :: held) a held

inductive Walk (s : Store) : Grid → Pool → Grid → Pool → Prop where
  | nil {a held} : Walk s a held a held
  | next {a b c us vs ws} (first : Walk s a us b vs) (last : Step s b vs c ws) :
      Walk s a us c ws

-- free_inner can clear a bit or coalesce with a free buddy first.
-- Use the same operation for file growth, a losing candidate,
-- a savepoint reset and each page in rollback_all.
inductive Give : Grid → M1.Page → Grid → Prop where
  | clear {a p} : Give a p (BitmapOps.put a p false)
  | merge {a p b} (free : used a (buddy p) = false)
      (up : Give (BitmapOps.put a (buddy p) true) (parent p) b) : Give a p b

def Issue (a : Arena) (bits : Grid) (n : Nat) (after : Grid) (free : Pool) :=
  Walk a.store bits [] after [page n] ∧ Contents after free

def Release (a : Arena) (bits : Grid) (n : Nat) (after : Grid) (free : Pool) :=
  Walk (Buddy.release a n).store bits [page n] after [] ∧ Contents after free

def Law :=
  (∀ s a us b vs free, Walk s a us b vs → Lists a free →
    Available s (us ++ free) →
    ∃ rest, Contents b rest ∧ Prepare s (us ++ free) (vs ++ rest)) ∧
  ∀ size a bits, Valid size a → Lists bits a.pool → ∀ n after free,
    (Issue a bits n after free →
      Grant a n free ∧ Fresh a.store n ∧
      ∀ l q, Fits l (page n) → Fits l (page q) → Live a.store q →
        Apart l (page n) (page q)) ∧
    (Live a.store n → Release a bits n after free →
      Prepare (Buddy.release a n).store (Buddy.release a n).pool free)

end MVCC.BitmapPool

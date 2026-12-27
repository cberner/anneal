-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Pages
import BuddyCode

namespace MVCC

-- A decomposition of unused space. Free bitmap blocks can be represented
-- by their parts before coalescing, including candidates taken but not
-- exposed by alloc_lowest. Region hints confer no ownership.
abbrev Pool := List M1.Page

structure Arena where
  store : Store
  pool : Pool

namespace Buddy
open Pages

def Vacant (s : Store) (b : M1.Page) :=
  ∀ p, Live s p → M1.separate b (page p)

def Available (s : Store) (pool : Pool) :=
  pool.Pairwise M1.separate ∧ ∀ b, b ∈ pool → Vacant s b

def Valid (size : Nat) (a : Arena) :=
  Physical size a.store ∧ Available a.store a.pool

def whole (r i d : Nat) : M1.Page := ⟨r, i, d + 1⟩
def left (r i d : Nat) : M1.Page := ⟨r, i * 2, d⟩
def right (r i d : Nat) : M1.Page := ⟨r, i * 2 + 1, d⟩

def buddy (p : M1.Page) : M1.Page :=
  ⟨p.region, p.index ^^^ 1, p.order⟩

def parent (p : M1.Page) : M1.Page :=
  whole p.region (p.index / 2) p.order

-- A bitmap test can fold only the other free buddy, including when
-- releasing a losing candidate. The checked split returns the left child.
-- For freshness we allow selection of either child after a split.
-- Unset-bit selection, order bounds and successful
-- region growth/shrink are allocator service contracts. Growth can add
-- only unused space, shrinking can withdraw only free space.
inductive Prepare (s : Store) : Pool → Pool → Prop where
  | reorder {a b} (same : a.Perm b) : Prepare s a b
  | split {r i d xs} : Prepare s (whole r i d :: xs)
      (left r i d :: right r i d :: xs)
  | merge {p xs} : Prepare s (p :: buddy p :: xs) (parent p :: xs)
  | grow {b xs} (unused : Vacant s b)
      (apart : ∀ q, q ∈ xs → M1.separate b q) : Prepare s xs (b :: xs)
  | shrink {p xs} : Prepare s (p :: xs) xs
  | trans {a b c} (first : Prepare s a b) (next : Prepare s b c) : Prepare s a c

def Grant (a : Arena) (p : Nat) (rest : Pool) :=
  Prepare a.store a.pool (page p :: rest)

def issue (a : Arena) (p : Nat) (bs : Blob) (rest : Pool) : Arena :=
  ⟨put a.store p (some bs), rest⟩

def write (a : Arena) (p : Nat) (bs : Blob) : Arena :=
  ⟨put a.store p (some bs), a.pool⟩

def release (a : Arena) (p : Nat) : Arena :=
  ⟨put a.store p none, page p :: a.pool⟩

-- Express address_range without wrap. Successful Rust checks and a
-- region layout that contains every extent discharge the size premises.
structure Layout where
  offset : Nat
  stride : Nat
  padding : Nat
  size : Nat

def base (l : Layout) (r : Nat) := l.offset + r * l.stride
def address (l : Layout) (b : M1.Page) :=
  base l b.region + (l.padding + b.index * (2 ^ b.order * l.size))
def stop (l : Layout) (b : M1.Page) :=
  address l b + (2 ^ b.order * l.size)

def Fits (l : Layout) (b : M1.Page) :=
  l.padding + b.stop * l.size ≤ l.stride

def Apart (l : Layout) (a b : M1.Page) :=
  stop l a ≤ address l b ∨ stop l b ≤ address l a

def Geometry :=
  (∀ p, let u := parent p
        let a := left p.region u.index p.order
        let b := right p.region u.index p.order
        (p = a ∧ buddy p = b) ∨ (p = b ∧ buddy p = a)) ∧
  ∀ l a b, Fits l a → Fits l b → M1.separate a b → Apart l a b

def Law :=
  Geometry ∧ (∀ s xs ys, Available s xs → Prepare s xs ys → Available s ys) ∧
  ∀ size a, Valid size a →
    (∀ p rest, Grant a p rest →
      Fresh a.store p ∧ (∀ d, Backed a.store d → M1.Fresh d (page p)) ∧
      ∀ bs, Shape size p bs → Valid size (issue a p bs rest)) ∧
    ∀ p, Live a.store p → Valid size (release a p) ∧
      Grant (release a p) p a.pool ∧
      ∀ bs, capacity size p = bs.length → Valid size (write a p bs)

end Buddy
end MVCC

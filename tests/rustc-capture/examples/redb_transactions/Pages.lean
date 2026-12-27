-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Writers
import OwnershipCode
import Routing

namespace MVCC

-- The store includes *every* live allocation, including other trees,
-- retired pages not yet freed, holes reserved for a move, and overflow
-- extents. Its identity is independent of the cache buffer. A successful
-- storage call implements a whole-extent read, write or release, with
-- checked offsets and disjoint, sufficiently large file regions. The
-- caller must supply normalized numbers (reserved bits stripped).
abbrev Store := Nat → Option Blob
abbrev Roots := Nat → Prop
-- Role zero is the entry decoder. A directory can switch to a
-- table's schema at a leaf. Subsequent links carry that schema.
-- The same page number and bytes can have a different interpretation
-- after reuse in another position, with no change to the old version.
abbrev Role := Nat
abbrev Links := Role → Nat → Blob → Role → Nat → Prop

def seed (root : Root) : Roots :=
  fun p => ∃ tree, root = some tree ∧ tree.page = p

-- Include every edge available to this traversal. Decoding uses the
-- incoming role and these bytes, independently of the current header.
inductive Visit (links : Links) (s : Store) (roots : Roots) : Role → Nat → Prop where
  | root {p} (entry : roots p) : Visit links s roots 0 p
  | child {role p raw next q} (parent : Visit links s roots role p)
      (read : s p = some raw) (edge : links role p raw next q) :
      Visit links s roots next q

def Reach (links : Links) (s : Store) (roots : Roots) (p : Nat) :=
  ∃ role, Visit links s roots role p

def Live (s : Store) (p : Nat) := ∃ raw, s p = some raw

def Covered (links : Links) (s : Store) (roots : Roots) :=
  ∀ p, Reach links s roots p → Live s p

def Frame (links : Links) (roots : Roots) (s t : Store) :=
  ∀ p, Reach links s roots p → t p = s p

def Edges (links : Links) (s : Store) (role p next q : Nat) :=
  ∃ raw, s p = some raw ∧ links role p raw next q

def Preserves (links : Links) (roots : Roots) (s t : Store) :=
  Frame links roots s t ∧ Covered links t roots ∧
    (∀ p, Reach links t roots p ↔ Reach links s roots p) ∧
    (∀ role p, Visit links t roots role p ↔ Visit links s roots role p) ∧
    ∀ p, Reach links s roots p → ∀ role next q,
      Edges links t role p next q ↔ Edges links s role p next q

namespace Pages

def page (p : Nat) : M1.Page :=
  ⟨Nat.mod (Nat.div p 1048576) 1048576, Nat.mod p 1048576,
   Nat.div p 576460752303423488⟩

def canonical (p : Nat) :=
  let a := page p
  let i := Nat.mod p (Nat.div 1048575 (Nat.pow 2 a.order) + 1)
  a.order * 576460752303423488 + a.region * 1048576 + i

def capacity (size p : Nat) := size * 2 ^ (page p).order

def Shape (size p : Nat) (raw : Blob) :=
  canonical p = p ∧ (page p).valid ∧ capacity size p = raw.length

def Separate (p q : Nat) := M1.separate (page p) (page q)

def Fresh (s : Store) (p : Nat) := ∀ q, Live s q → Separate p q

def Physical (size : Nat) (s : Store) :=
  0 < size ∧ (∀ p raw, s p = some raw → Shape size p raw) ∧
    ∀ p q, Live s p → Live s q → p ≠ q → Separate p q

-- The M1 directory may describe just one tree in the store. Retirement
-- in that directory may precede release in this one by many commits.
def Backed (s : Store) (d : M1.Directory) :=
  ∀ a node, d a = some node → ∃ p, Live s p ∧ page p = a

def put (s : Store) (p : Nat) (v : Option Blob) : Store :=
  fun q => if q = p then v else s q

def Clear (links : Links) (roots : Roots) (s : Store) (p : Nat) :=
  ∀ q, Reach links s roots q → Separate p q

def Grants (s : Store) :=
  (∀ d, Backed s d → M1.Disjoint d) ∧
  (∀ p, Fresh s p → s p = none ∧
    ∀ d, Backed s d → M1.Fresh d (page p)) ∧
  ∀ p q, Live s p → Live s q → (page p).region = (page q).region →
    (page p).start = (page q).start → p = q

end Pages
end MVCC

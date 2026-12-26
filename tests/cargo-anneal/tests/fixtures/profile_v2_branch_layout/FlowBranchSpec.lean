-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeEffectSpec

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def stale : BitVec 128 := 999

def equal (p q : Page) :=
  decide (p.region = q.region ∧ p.index = q.index ∧ p.order = q.order)

def answer (ok : Prop) : Data → Prop
  | .word 0 => ¬ok
  | .test test => test ↔ ok
  | _ => False

def Equality (p q : Page) :=
  Path body_67 (answer (p = q)) (fun _ _ => False) 0 (init [num p, num q]) []

structure Branch where
  c : Config
  p : Page
  page : Bytes
  ps : List Page
  ks : List Bytes

namespace Branch

def old (a : Branch) := immutable a.p a.page
def rd (a : Branch) :=
  Data.fields [.page a.page, .word a.ks.length, width a.c.keyWidth]

def sum (a : Branch) (i : Nat) :=
  BitVec.ofNat 128 (readNat 16 (a.page.drop (Fields.checksumPos i)))

def count (a : Branch) := Event.call Site.childCount [a.rd] (.word a.ps.length)

def child (a : Branch) (i : Nat) (v : Page) :=
  Event.call Site.child [a.rd, .word i] (present (num v))

def checksum (a : Branch) (i : Nat) :=
  Event.call Site.checksum [a.rd, .word i] (present (.word (a.sum i).toNat))

def openPage (a : Branch) :=
  Event.call Site.branchView [a.old, width a.c.keyWidth] a.rd

def readNumber (a : Branch) := Event.call Site.number [a.old] (num a.p)

def redirect (a : Branch) (i : Nat) (p : Page) :=
  Op.redirect a.ps a.ks i p stale

def update (page : Bytes) (i : Nat) (p : Page) : List Event :=
  let mutator := Data.fields [.page page]
  [.call Site.branchMut [.page page] mutator,
   .call Site.writeChild [mutator, .word i, num p, .word 999] unit]

def borrow (a : Branch) (i : Nat) (p : Page) : List Event :=
  .call Site.memoryMut [writable a.p] (.page a.page) :: update a.page i p

def permission (a : Branch) (own : Bool) :=
  Event.call Site.uncommitted [allocator a.c, num a.p] (boolean own)

def acquire (a : Branch) :=
  Event.call Site.getMutable [allocator a.c, num a.p] (success (writable a.p))

def create (c : Config) (n : Nat) :=
  Event.call Site.newBranch [allocator c, tracking, .word n, width c.keyWidth] branchBuilder

def replace (i : Nat) (p : Page) :=
  Event.call Site.replaceChild [branchBuilder, .word i, num p, .word 999] unit

def build (q : Page) : List Event :=
  [.call Site.buildBranch [branchBuilder] (success (writable q)),
   .call Site.builtNumber [writable q] (num q)]

end Branch

def Branch.Access (a : Branch) :=
  ∃ used ws bs, BranchReader.Reads a.c a.page used a.ps a.ks ws bs ∧
    ∀ i, i < a.ps.length → a.sum i = BitVec.ofNat 128
      (readNat 16 ((Fields.checksums used a.ks.length).drop (16 * i)))

end TreeFlow

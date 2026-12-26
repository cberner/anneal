-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SingleFlowSpec
import FlowBranchSpec

namespace TreeFlow.InPlace
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

def start (c : Config) (p : Page) (page : Bytes) : List Event :=
  [.call Site.builtNumber [writable p] (num p),
   .call Site.uncommitted [allocator c, num p] (boolean true),
   .call Site.writtenMemory [writable p] (.page page)]

def args (c : Config) (p : Page) (key value : Bytes) :=
  [helper c, writable p, .bytes key, .bytes value]

def replace (c : Config) (p : Page) (page : Bytes) (i : Nat) (value : Bytes) :
    List Event :=
  let m := Data.fields [.page page, width c.keyWidth, width c.valueWidth]
  [.call Site.memoryMut [writable p] (.page page), .call Site.keyWidth [] (width c.keyWidth),
   .call Site.valueWidth [] (width c.valueWidth),
   .call Site.leafMut [.page page, width c.keyWidth, width c.valueWidth] m,
   .call Site.replace [m, .word i, .bytes value] unit]

def Hit (c : Config) (p : Page) (page key value : Bytes) (i : Nat)
    (k prev : Bytes) :=
  let rd := view c page
  let e := entryPair (k, prev)
  Trace body_10 (args c p key value)
    (start c p page ++
     [.call Site.writtenMemory [writable p] (.page page), .call Site.keyWidth [] (width c.keyWidth),
      .call Site.valueWidth [] (width c.valueWidth),
      .call Site.newLeafView [.page page, width c.keyWidth, width c.valueWidth] rd,
      .call Site.position [rd, .bytes key] (.fields [.word i, boolean true]),
      .call Site.entry [rd, .word i] (present e), .call Site.value [e] (.bytes prev)] ++
      replace c p page i value) (success unit)

def Follow (a : Branch) (key value : Bytes) (i : Nat) (child : Page) :=
  Trace body_10 (args a.c a.p key value)
    (start a.c a.p a.page ++
     [.call Site.keyWidth [] (width a.c.keyWidth),
      .call Site.branchWriteView [writable a.p, width a.c.keyWidth] a.rd,
      .call Site.childForKey [a.rd, .bytes key] (.fields [.word i, num child]),
      .call Site.getMutable [allocator a.c, num child] (success (writable child)),
      .call Site.inPlaceHelper (args a.c child key value) (success unit)] ++
     a.borrow i child) (success unit)

-- The descent records search answers, including the existing key.
-- Its only positional hypotheses are membership in the original page
-- and selection of an actual child. The store must grant each write.
inductive Path where
  | hit (p : Page) (page : Bytes) (l r : List Entry) (k prev : Bytes)
  | child (p : Page) (page : Bytes) (ps : List Page) (ks : List Bytes)
      (i : Nat) (next : Path)

namespace Path

def root : Path → Page
  | .hit p _ _ _ _ _ | .child p _ _ _ _ _ => p

def Open (d : Directory) (s : Store) (owned : Page → Prop) (v : Bytes) :
    Path → Prop
  | .hit p page l r k prev =>
    owned p ∧ s p = some page ∧ d p = some (.leaf (l ++ (k, prev) :: r)) ∧
      v.length ≤ prev.length
  | .child p page ps ks i t =>
    owned p ∧ s p = some page ∧ d p = some (.branch ps ks) ∧
      ps[i]? = some t.root ∧ Open d s owned v t

-- The equal-length case also covers a fixed value column that ends
-- beyond the largest u32. There is no end offset to rewrite there.
def requests (v : Bytes) : Path → List Request
  | .hit p _ l r k prev =>
    if v.length = prev.length then [⟨p, .patch p l r k prev v⟩]
    else [⟨p, .replace l r k prev v⟩]
  | .child p _ ps ks i t =>
    requests v t ++ [⟨p, .redirect ps ks i t.root stale⟩]

def Returned (c : Config) (key v : Bytes) : Path → Prop
  | .hit p page l _ k prev =>
    entryAt c page l.length = (k, prev) ∧ Hit c p page key v l.length k prev
  | .child p page ps ks i t =>
    let a : Branch := ⟨c, p, page, ps, ks⟩
    a.Access ∧ Follow a key v i t.root ∧ Returned c key v t

end Path

def Law : Prop :=
  ∀ c d s owned key v t, Supported c → Disjoint d → Present c s d →
    LeafEdit.accepts c.valueWidth v → Path.Open d s owned v t →
    Path.Returned c key v t ∧ Verified c d s (t.requests v) ∧
    ∀ p ps ks, d p = some (.branch ps ks) →
      final d (t.requests v) p = some (.branch ps ks)

end TreeFlow.InPlace

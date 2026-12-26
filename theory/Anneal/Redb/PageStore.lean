-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Data.UInt.BasicAux
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.Framework

@[expose] public section

namespace Anneal.Redb

open Trusted.Framework

/-!
The store here is a logical snapshot at the tree boundary. A page number
denotes one whole live allocation, including any overflow pages. A caller
must separately establish that distinct live numbers have disjoint extents.
The contracts describe successful operations. An I/O error cannot establish
the successful continuation. No assumption about the contents of an
uninitialized allocation is needed.
-/

abbrev Bytes := List UInt8
abbrev PageNo := Nat
abbrev Store := PageNo → Option Bytes

/-- The strongest frame a single-page write can promise. -/
def Frame (before after : Store) (page : PageNo) : Prop :=
  ∀ other, other ≠ page → after other = before other

def Allocated (before after : Store) (page : PageNo) (size : Nat) : Prop :=
  before page = none ∧ Frame before after page ∧
    ∃ bytes, after page = some bytes ∧ size ≤ bytes.length

def Written (before after : Store) (page : PageNo) (bytes : Bytes) : Prop :=
  (∃ old, before page = some old ∧ old.length = bytes.length) ∧
    Frame before after page ∧ after page = some bytes

def Freed (before after : Store) (page : PageNo) : Prop :=
  (∃ old, before page = some old) ∧ Frame before after page ∧ after page = none

theorem fresh_preserves_read {s t : Store} {p q : PageNo} {size : Nat} {bs : Bytes}
    (alloc : Allocated s t p size) (live : s q = some bs) : t q = some bs := by
  have different : q ≠ p := by
    intro eq
    subst q
    rw [alloc.1] at live
    cases live
  exact Eq.trans (alloc.2.1 q different) live

def ExtendsStore (s t : Store) : Prop :=
  ∀ p bs, s p = some bs → t p = some bs

theorem allocation_write {s t u p n bs} (alloc : Allocated s t p n)
    (write : Written t u p bs) : ExtendsStore s u ∧ n ≤ bs.length := by
  constructor
  · intro q raw live
    have ne : q ≠ p := by
      intro eq
      subst q
      rw [alloc.1] at live
      cases live
    exact Eq.trans (write.2.1 q ne) (fresh_preserves_read alloc live)
  · cases alloc.2.2 with
    | intro old sized =>
      cases write.1 with
      | intro old' same =>
        have eq := Option.some.inj (Eq.trans (Eq.symm sized.1) same.1)
        subst old'
        rw [← same.2]
        exact sized.2

/-- A total, returning call to an assumed stub. Check the precondition and
effect mask, require an inhabited outcome relation, and quantify over every
permitted return and final memory. This rule is for the abstract contract
layer. It does not discharge an external callee gap in a MIR receipt. -/
def callWp {S Q R M : Type} (stub : AssumedStub S Q R M) (unsafeFn : Bool)
    (input : Q) (next : R → M → Prop) : Prop :=
  stub.framed.effectiveBehaviorPre unsafeFn input ∧
  stub.framed.effects = ⟨true, true, true⟩ ∧
  (∃ r m, stub.framed.postReturn input r m) ∧
  ∀ r m, stub.framed.postReturn input r m → next r m

/-- `get_page` followed by `memory` on the successful path. The returned
bytes equal the latest write, with an empty write footprint. -/
def getPage : AssumedStub Unit (Store × PageNo) Bytes Store where
  identity := "PageAllocator::get_page"
  sig := ()
  footprint := some (fun q t => t = q.1)
  contract := {
    behaviorPre := fun q => ∃ bytes, q.1 q.2 = some bytes
    postReturn := fun q bytes _ => q.1 q.2 = some bytes
    effects := ⟨true, true, true⟩
  }

theorem read_after_write {s t : Store} {p : PageNo} {bs : Bytes}
    (write : Written s t p bs) :
    callWp getPage false (t, p) (fun out u => out = bs ∧ u = t) := by
  have live := write.2.2
  refine ⟨⟨fun _ => True.intro, bs, live⟩, rfl, ⟨bs, t, rfl, live⟩, ?_⟩
  intro out u post
  exact ⟨Option.some.inj (Eq.trans (Eq.symm post.2) live), post.1⟩

/-- The same frame without the content guarantee permits the empty reply.
This refutes the caller's postcondition even for a live one-byte page. -/
theorem frame_alone_insufficient (t : Store) (p : PageNo) (b : UInt8) :
    ¬callWp { getPage with contract := { getPage.contract with
        postReturn := fun _ _ _ => True } } false (t, p)
      (fun out u => out = [b] ∧ u = t) := by
  intro wp
  have impossible : ([] : Bytes) = [b] := (wp.2.2.2 [] t ⟨rfl, True.intro⟩).1
  cases impossible

end Anneal.Redb

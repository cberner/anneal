-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlowBranchSpec

namespace TreeFlow
open Spec Dispatch LeafErase PageLog PlanDelete FlowMir

structure Redirect where
  a : Branch
  i : Nat
  before : Page
  child : Page
  q : Page

namespace Redirect

def same (r : Redirect) :=
  equal r.child r.before && decide ((r.a.sum r.i).toNat = 999)

def checked (r : Redirect) : List Event :=
  let a := r.a
  [.call Site.keyWidth [] (width a.c.keyWidth), a.openPage, a.readNumber,
   a.child r.i r.before, a.checksum r.i,
   .call Site.equal [num r.child, num r.before] (.test (r.child = r.before))]

def changing (r : Redirect) (own : Bool) : List Event :=
  let a := r.a
  a.permission own ::
    if own then a.acquire :: a.borrow r.i r.child
    else [a.count, .call Site.keyWidth [] (width a.c.keyWidth), Branch.create a.c a.ps.length,
      .call Site.pushAll [branchBuilder, a.rd] unit, Branch.replace r.i r.child] ++
      Branch.build r.q

def copied (r : Redirect) (own : Bool) := !r.same && !own

def returned (r : Redirect) (own : Bool) :=
  if r.copied own then r.q else r.a.p

def answer (r : Redirect) (own : Bool) :=
  Data.fields [num (r.returned own), boolean (r.copied own)]

def args (r : Redirect) :=
  [helper r.a.c, r.a.old, .word r.i, num r.child]

def events (r : Redirect) (own : Bool) :=
  r.checked ++ if r.same then [] else r.changing own

def Call (r : Redirect) (own : Bool) :=
  Trace body_66 r.args (r.events own) (success (r.answer own))

def sums (r : Redirect) (j : Nat) := if j = r.i then stale else r.a.sum j

def requests (r : Redirect) (own : Bool) (old : Bytes) : List Request :=
  if r.same then []
  else if own then [⟨r.a.p, r.a.redirect r.i r.child⟩]
  else [⟨r.q, .buildBranch old (r.a.ps.set r.i r.child) r.a.ks r.sums⟩]

-- The caller releases the old page only when the bool in the return
-- value says it was copied. Preserve the old page up to that point.
def Law : Prop :=
  ∀ r : Redirect, ∀ d s, Supported r.a.c → Disjoint d → Present r.a.c s d →
    d r.a.p = some (.branch r.a.ps r.a.ks) → s r.a.p = some r.a.page →
    r.a.ps[r.i]? = some r.before → r.child.valid →
    r.a.Access ∧ Equality r.child r.before ∧
    (r.same = true ↔ r.child = r.before ∧ (r.a.sum r.i).toNat = 999) ∧
    (∀ own, r.Call own) ∧
    ∀ own old, (r.copied own = true →
      Storage r.a.c d r.q old (BranchBuild.size r.a.c.keyWidth r.a.ks)) →
      Verified r.a.c d s (r.requests own old) ∧
      final d (r.requests own old) (r.returned own) =
        some (.branch (r.a.ps.set r.i r.child) r.a.ks) ∧
      (r.copied own = true →
        Verified r.a.c d s (r.requests own old ++ [⟨r.a.p, .retire⟩]))

end Redirect

end TreeFlow

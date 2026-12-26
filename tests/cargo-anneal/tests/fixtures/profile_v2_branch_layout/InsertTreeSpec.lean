-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TreeEditSpec

namespace TreeEdit
open Spec TreeFlow PageLog TreeFlow.Grow TreeFlow.Cascade

-- For an oversized singleton and the right-edge fast path, the old
-- leaf stays whole. Only the new singleton is allocated. The ordinary
-- two-way split instead uses the cut selected by the builder.
def TipKeys (pick : Separator) (t : Tip) (r : Result) (rs : List Request) :=
  (t.found = true → t.kv.1 = t.a.k) ∧
  ∀ k y, r.sibling = some (k, y) →
    let item := [(t.a.k, t.a.v)]
    (rs.length = 1 →
      if t.l.length = 0 then Boundary pick item t.old k
      else Boundary pick t.old item k) ∧
    (rs.length = 3 → Boundary pick t.left t.rightRows k)

-- Refine the controller's plan at its search and separator callbacks.
-- Each layer uses the same key and value as the recursive call.
inductive Put (pick : Separator) (d : Directory) (s : Store) :
    Source → Bool → Result → List Request → List Page → Prop where
  | tip (t : Tip) {r rs} (base : t.Open d s) (choice : t.Choice d r rs)
      (keys : TipKeys pick t r rs) :
    Put pick d s t.a t.right r rs [t.a.p]
  | step (l : Lift.Layer) {r rs ids u ts}
      (openPage : Parent l d s)
      (slot : ∃ hit, Spec.Located l.c l.a.ks l.key l.i hit)
      (lower : Put pick d s l.childSource l.rightmost r rs ids)
      (outside : l.p ∉ ids)
      (action : Return l r (final d rs) u ts) :
    Put pick d s l.parent l.right u (rs ++ ts) (l.p :: ids)

-- Replacement retains the position and updates the value. Insertion
-- adds exactly one row. Neither operation can lose unrelated entries.
def Edited (k v : Bytes) (r : Result) (xs ys : List Entry) :=
  ∃ l old tail, xs = l ++ old ++ tail ∧ ys = l ++ (k, v) :: tail ∧
    ((r.old = none ∧ old = []) ∨
      (r.old ≠ none ∧ ∃ w, old = [(k, w)]))

def Insert (c : Config) (pick : Separator) : Prop :=
  ∀ d s h t (a : Source) (r : Result) rs ids x ts,
    Starts c d s h t → a.c = c → a.p = t.root →
    Put pick d s a true r rs ids → Root c r (final d rs) x ts →
    let writes := rs ++ ts
    let height := if r.sibling.isSome then h + 1 else h
    Traversed d s a true r rs ids ∧ Installed d s a t.rows.length r x writes ids ∧
    (∀ p, p ∈ ids → p ∈ t.pages) ∧
    Commit c d s writes ids fun db =>
      ∃ ys, Edited a.k a.v r t.rows ys ∧ ys.length = r.length t.rows.length ∧
        Stored c (final d writes) db height x.1 ys

def First (c : Config) : Prop :=
  ∀ d s q buf k v, RemovePath.Inputs c d s → Grow.Input c k v →
    Storage c d q buf (leafSize c [(k, v)]) →
    let rs := [singleton q buf k v]
    Grow.first c q k v (Grow.written c buf k v) ∧
    Driver.Insert c k v absent (guard 0) ∧
    Commit c d s rs [] fun db =>
      Stored c (final d rs) db 0 q [(k, v)]

end TreeEdit

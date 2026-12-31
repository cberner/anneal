-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiCursorSpec

namespace TableApi
open Spec Dispatch Point

-- Use one query for the wrapper, constructor, selection and every call
-- on the returned handle. The value, never the guard address, determines
-- membership. Equating the two scans also covers clashing bounds.
def Scanned (f : Bool) (w : Scan.World) (t : Option View) (h : Handles)
    (root : Data) (tree : Nat → Data) (a b : Endpoint (Key f)) :=
  let lo := encoded f a
  let hi := encoded f b
  let xs := Scan.selectedRows w.cmp lo hi t
  PairOpen h root tree f a b ∧ ordered w.cfg xs ∧
    (∀ k v, (k, v) ∈ xs ↔ lookup k (Update.rows t) = some v ∧
      matchesLower w.cfg k lo ∧ matchesUpper w.cfg k hi) ∧
    ∀ ds, ∃ u rs, Scan.Starts w t lo hi u ∧ PublicSteps f w u (.live []) ds rs ∧
      Scan.Answers xs ds rs ∧ (Scan.Reliable w → rs = Scan.normal xs ds)

-- A hit goes on exactly the side selected by the comparison. On a miss
-- the two gaps are identical, including when a whole subtree is skipped.
structure Partition (cmp : Compare) (g : Gap Bytes) (xs l r : List Entry) : Prop where
  rows : xs = l ++ r
  cut : Scan.Cut cmp g l r
  hit : ∀ k v q, (k, v) ∈ xs → cmp k q = .equal →
    (g = .before q → (k, v) ∈ r ∧ (k, v) ∉ l) ∧
    (g = .afterKey q → (k, v) ∈ l ∧ (k, v) ∉ r)
  miss : ∀ q, lookup q xs = none → (g = .before q ∨ g = .afterKey q) →
    Scan.Cut cmp (.before q) l r ∧ Scan.Cut cmp (.afterKey q) l r

-- A cursor can change direction at any gap, including after None. Chain
-- each outer call to the inner cursor and log left by the previous call.
inductive Continue (f : Bool) (w : Scan.World) (d : Nat) (t : View) :
    Position → List Action → List Scan.Reply → Position → Prop where
  | stop {p} : Position.valid w d t p → Continue f w d t p [] [] p
  | call {p q z a r as rs} : CursorStep f w t a p q r →
      Continue f w d t q as rs z → Continue f w d t p (a :: as) (r :: rs) z

def Enter (f : Bool) (w : Scan.World) (d : Nat) (t : View) (h : Handles)
    (root : Data) (tree : Nat → Data) (arg : Data) (hi : Bool) (g : Gap Bytes) :=
  let args := [Scan.Data.mutable (Scan.fresh t.root), Scan.gap g]
  let es := positioning t.root g
  Scan.Trace w .newCursor [.number t.root, .resolver, .hint] (.live []) (.live [])
    (Scan.fresh t.root) [] ∧
  ((∃ x l r done, Partition w.cmp g t.rows l r ∧ Scan.Down w g t.root x ∧
    Scan.Trace w .seek args (.live []) (.live done) (Scan.ok Scan.unit) [Scan.cursor t.root x] ∧
    bounds hi h root tree arg (es (ok unit)) (present inner) ∧
    ∀ as, ∃ rs z, Continue f w d t (.ready x l r done) as rs z ∧ rs.length = as.length) ∨
   ∃ done p path, w.allow done p = false ∧
    Scan.Trace w .seek args (.live []) (.failed done p) (Scan.err (.failure p))
      [Scan.cursorValue t.root path Scan.absent true] ∧
    ∀ e, refused hi h root tree arg (es (err e)) e)

def SessionLaw := ∀ f c cmp, Types f c → KeyOrder c cmp → ∀ s allow d t,
  Update.Valid c s d t → (Update.rows t).length < 2 ^ 64 → ∀ h sum,
  let w : Scan.World := ⟨c, s, cmp, Scan.probes f c cmp, allow⟩
  ∃ root tree, Source f s sum t root tree ∧
    (∀ a b, Scan.Legal c (encoded f a) → Scan.Legal c (encoded f b) →
      Scanned f w t h root tree a b) ∧
    ∀ hi a, Scan.Legal c (encoded f a) →
    match t with
    | none => EmptyBound hi f h a ∧
        ∀ act : Action, Run act.outer [publicCursor absent] [] (ok absent)
    | some v => Enter f w d v h root tree (input f a) hi (target hi (encoded f a))

end TableApi

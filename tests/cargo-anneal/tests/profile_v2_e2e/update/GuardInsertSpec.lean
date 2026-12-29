-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardExitSpec

namespace Update.Guard
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog

-- The fast path saves bytes, the equal-length copy retains the old
-- leaf, and rebuilds snapshot an owned page before retiring it.
-- Identify the path by the actual leaf requests, before contributing
-- any branch writes. A hit excludes the two oversized-insert paths.
def which (own : Bool) : List Request → Kind
  | [_] => .copy
  | ⟨_, .patch ..⟩ :: _ => .retained
  | _ => if own then .shared else .retained

def fill (r : Result) (g : Data) : Result := { r with old := some g }

-- Tie the constructor to the leaf, the recursive result and its
-- complete request prefix. Every parent continuation receives and
-- returns the same five-field guard, including after a split.
inductive Carries (fixed : Bool) (d : Directory) (s : Store)
    (v : Bytes) (g : Data) :
    Source → Bool → Result → List Request → List Page → Prop where
  | tip (t : Tip) {r rs}
      (op : t.Open d s) (choice : t.Choice d r rs)
      (called : Direct.AtLeaf.EditsWith g (!fixed) t s r rs)
      (hit : t.found = true) (previous : t.kv.2 = v)
      (marker : r.old = some (guard 11))
      (concrete : g = payload t.a.c t.a.p t.a.page t.x.i v (which t.own rs))
      (read : Returned fixed t.a.c t.a.p t.a.page t.x.i v) :
    Carries fixed d s v g t.a t.right r rs [t.a.p]
  | step (l : Lift.Layer) {r rs ids u ts}
      (op : Parent l d s)
      (lower : Carries fixed d s v g l.childSource l.rightmost r rs ids)
      (outside : l.p ∉ ids) (choice : Return l r (final d rs) u ts)
      (same : u.old = r.old)
      (branch : Direct.Path.BranchPath (!fixed) l (fill r g))
      (ran : Direct.Rise.Joined (!fixed) l (fill r g) (fill u g) ts) :
    Carries fixed d s v g l.parent l.right u (rs ++ ts) (l.p :: ids)

def Inserted (fixed : Bool) (b : Direct.Instance) (d : Directory) (s : Store)
    (a : Source) (r : Result) (rs : List Request) (ids : List Page)
    (x : Child) (n : Nat) (old : Option Bytes) :=
  let start := present (header a.p a.sum.toNat n)
  let finish := present (header x.1 x.2.toNat (r.length n))
  match old with
  | none => r.old = none ∧ Public.Insert fixed a.c b start finish a.k a.v absent
  | some v =>
    ∃ g, Carries fixed d s v g a true r rs ids ∧
      Direct.promote b { a with n := n } (fill r g) x ∧
      Public.Insert fixed a.c b start finish a.k a.v (present g) ∧
      Reads fixed g v ∧ Quiet fixed g ∧ ∀ db, value db g = some v

end Update.Guard

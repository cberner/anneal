-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedBounds
import PublicIsolation

namespace MVCC.SharedView
open Isolation PublicMap TreeStorage PublicIsolation OrderedCalls OrderedTrees
open GuardOps (State)

-- Reopening the name runs a fresh directory query under the saved
-- root. The ordinary table caller needs a successful typed open.
structure ReaderAt (f : File) (x : State) (n : Nat) (dir : Option Spec.View)
    (h : Nat) (tree : Option Spec.View) (y : State) (t : ServiceOps.State)
    (a : Snap) : Prop where
  safe : Safe f x h tree y t a
  directory : Holds f.format y.store a.root n dir
  lookup : Resolves f y.store a.root dir
  present : (bindingAt f x).isSome = true →
    Available f y.store h tree x.current.user.data
  openTable : ∀ req raw, PointCall f y.store dir req f.name raw →
    openResult raw = bindingAt f x

-- Compare actual observations. The two calls may use different
-- checksums, hints and guard representations. Both directions of a
-- range can be interleaved arbitrarily, including calls after exhaustion.
structure EqualCalls (f : File) (v : Option Spec.View)
    (xs : Rows) (s t : Store) : Prop where
  typed : TypedBounds.Both f v s t
  get : ∀ k a b,
    (∃ out, PointCall f s v a k out) ∧ (∃ out, PointCall f t v b k out) ∧
    ∀ left right, PointCall f s v a k left → PointCall f t v b k right →
      value left = value right ∧ value left = some (PublicMap.get xs k)
  range : ∀ lo hi, BoundOK lo → BoundOK hi → ∀ rev ds,
    (∃ out, RangeCall f s v lo hi rev ds out) ∧
    (∃ out, RangeCall f t v lo hi rev ds out) ∧
    ∀ left right, RangeCall f s v lo hi rev ds left →
      RangeCall f t v lo hi rev ds right →
      left.map (observe f s) = right.map (observe f t) ∧
      left.map (observe f s) = (consume (scan xs lo hi rev) ds).map some

def Comparisons (f : File) (x : State) (s : ServiceOps.State) :=
  ∃ n dir h tree, Holds f.format x.store x.current.user.root n dir ∧
    ViewAt f x h tree ∧
    (∀ xs y t g a, Retained f x s xs y t g a → ReaderAt f x n dir h tree y t a) ∧
    ∀ xs y t g a zs z u i b, Retained f x s xs y t g a → Retained f x s zs z u i b →
      Agreement f x y z a b ∧
      ((bindingAt f x).isSome = true →
        EqualCalls f tree x.current.user.data y.store z.store) ∧
      (bindingAt f x = some none → tree = none ∧ x.current.user.data = [])

def Law := ∀ f x s, Valid (api f) x → NativeDispatch.Usable (api f) x s →
  Directory f x.store x.current.user.root → Comparisons f x s

end MVCC.SharedView

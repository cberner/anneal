-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardOps

namespace MVCC.PublicIsolation
open Isolation PublicMap TreeStorage
open GuardOps (State)

abbrev Steps := List (Driver.Input Rows)
abbrev Snap := Snapshot Rows

noncomputable def bindingAt (f : File) (x : State) :=
  (api f).resolve x.store x.current.user.root

-- Existence and identity of this view are independent of all future
-- choices, including which handle will still own the registration.
def ViewAt (f : File) (x : State) (h : Nat) (v : Option Spec.View) :=
  Holds f.format x.store ((bindingAt f x).getD none) h v ∧
  DirectoryMap.rows v = x.current.user.data

def Retained (f : File) (x : State) (s : ServiceOps.State)
    (xs : Steps) (y : State) (t : ServiceOps.State) (owner : Handle) (snap : Snap) :=
  PhysicalDriver.Run (api f) x.acquire s xs y t ∧
  y.owns x.db.readers.next owner snap

structure Safe (f : File) (x : State) (h : Nat) (v : Option Spec.View)
    (y : State) (t : ServiceOps.State) (snap : Snap) : Prop where
  original : snap = x.current.user
  slot : (api f).resolve y.store snap.root = bindingAt f x
  tree : Holds f.format y.store ((bindingAt f x).getD none) h v
  pages : ∀ u, v = some u → ∀ p, p ∈ u.pages →
    Reach (api f).config.links y.store (seed snap.root) (TableBytes.number p) ∧
    Live y.store (TableBytes.number p) ∧
    TableBytes.store y.store p = TableBytes.store x.store p
  frame : Preserves (api f).config.links (seed snap.root) x.store y.store
  protectedPages : PhysicalDriver.Protected (api f) y t snap
  tracked : GuardOps.references y snap.id ≠ none
  reply : ∀ q answer, (api f).read y.store snap.root q answer ↔
    (bindingAt f x).isSome = true ∧ answer = expected x.current.user.data q

-- Keep the directory result separate from the old point value.
-- A present empty table answers every query. No typed query succeeds
-- on an absent binding.
def Agreement (f : File) (x y z : State) (a b : Snap) :=
  (∀ q answer, (api f).read y.store a.root q answer ↔
    (api f).read z.store b.root q answer) ∧
  (∀ q left right, (api f).read y.store a.root q left →
    (api f).read z.store b.root q right → left = right) ∧
  (bindingAt f x = none → ∀ q answer, ¬(api f).read y.store a.root q answer) ∧
  (bindingAt f x = some none → ∀ q, (api f).read y.store a.root q (expected [] q) ∧
    (api f).read z.store b.root q (expected [] q))

def Law :=
  ∀ f x s, Valid (api f) x → NativeDispatch.Usable (api f) x s →
    ∃ h v, ViewAt f x h v ∧
      (∀ xs y t owner a, Retained f x s xs y t owner a → Safe f x h v y t a) ∧
      ∀ xs y t left a zs z u right b,
        Retained f x s xs y t left a → Retained f x s zs z u right b →
        Agreement f x y z a b

end MVCC.PublicIsolation

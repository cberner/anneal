-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopSpec
import FeedProgressSpec

namespace TableApi.Pop
open Spec Dispatch Point

open TreeFlow TreeEdit PageLog

-- Require only space for the edits reached by removing the extreme key.
-- In particular the caller supplies no search, cursor, slot, return value,
-- repair plan, or completed path. Missing service demand is not success:
-- the theorem below must construct a complete execution.
def Reserve (c : Config) (cmp : Compare) (pick : Separator) (d : Directory)
    (s : Store) (h : Nat) (t : View) (last : Bool) (supply : Update.Feed.Supply) :=
  ∀ e kept, End last t.rows e kept →
    Update.Feed.reserveDelete supply pick d s c cmp h t.root e.1

-- The outer cursor always merges its pending frees, even if a page read,
-- erase, repair, or final installation failed. This is not a rollback law.
def Stops (c : Config) (t : View) (last : Bool) (sum : BitVec 128) :=
  let root := Point.present (TreeFlow.header t.root sum.toNat t.rows.length)
  ∀ e, Delivers c root last (Point.err e) ∧
    ∀ name, Run (pop last) [writeTable name c root]
      [⟨.newMut, Update.loans c root, handle⟩, ⟨.seek, [handle, toward last], Point.err e⟩,
       merge] (Point.err e)

-- Keep the returned job, path and root grant tied to this supply. The
-- same job decides ownership and feeds both the native and public pop.
def FromStore (f : Bool) (c : Config) (cmp : Compare) (pick : Separator) :=
  ∀ (σ : Type) (a : Direct.Backend σ) start d, a.Contract c → a.Tracks start d →
  ∀ h t, TreeEdit.Starts c d (a.read start) h t → Update.Reach.Limits d t →
  ∀ last sum, Stops c t last sum ∧
    ∃ x e kept, Located f c cmp (a.read start) last h t x e kept ∧
      ∀ supply, Reserve c cmp pick d (a.read start) h t last supply →
      ∃ j w g, Grants c pick d (a.read start) t last x j w g ∧
        (w.up j).hs.length = h ∧
        Direct.Primitive.Returns (Direct.Primitive.delete (supply.input c cmp) pick d
          (a.read start) c h t.root e.1 true) (j, w, g) ∧
        j.own = supply.owns j.a.p ∧
        Direct.Primitive.Sought (supply.input c cmp) e.1 true (w.up j).t ∧
        Popped a f c cmp start h t last x e kept j w g sum

def Progress :=
  (∀ c last, Empty c last ∧ Delivers c Point.absent last (Point.ok Point.absent)) ∧
  (∀ c, FromStore true (Direct.words c) compareWords (fun a _ => a)) ∧
  ∀ c, FromStore false (Direct.slices c) compareBytes (byteSeparator none)

end TableApi.Pop

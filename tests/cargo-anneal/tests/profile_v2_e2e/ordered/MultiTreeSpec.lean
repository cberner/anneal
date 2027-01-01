-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiStorageSpec
import UpdateSpec

namespace TableProgress.Multi.Map
open Spec Dispatch Point TableApi

variable {f : Bool} {w : Option Nat}

-- The storage service supplies a search path and a valid published
-- view of the rows it rebuilt. Neither the result of edit nor the
-- old value, count, frame or readback is a premise.
def TreeStep (a b : Image f w) (k : Bytes) (v : Option Bytes) :=
  a.cfg = b.cfg ∧
  Update.Valid a.cfg a.store a.height a.source ∧
  Update.Valid a.cfg b.store b.height b.source ∧
  ∃ prior, Update.Search a.cfg a.cmp a.store a.height k v prior
    (Update.rows b.source) a.source

def Changed (a b : Image f w) (k : Bytes) (v : Option Bytes) :=
  Update.Change a.cfg a.cmp a.store a.height a.source k v
    (Spec.lookup k (Update.rows a.source)) b.store b.height b.source ∧
  b.rows .unbounded .unbounded = edit a.cmp k v (Update.rows a.source)

def Installed (a b : Image f none) (k old new : Bytes) :=
  Changed a b k (some new) ∧
  (∀ l r : List Entry, Update.rows a.source = l ++ (k, old) :: r →
    (∀ e, e ∈ l → a.cfg.lt e.1 k) → (∀ e, e ∈ r → a.cfg.lt k e.1) →
    b.rows .unbounded .unbounded = l ++ (k, new) :: r) ∧
  ∀ decode plan ds, Walk b .unbounded .unbounded (groups (f := f) decode plan) ds

noncomputable def rootValue (t : View) (sum : BitVec 128) :=
  [3] ++ t.root.encode ++ little 16 sum.toNat ++ little 8 t.rows.length

-- Use the actual new member root for the outer write. The reverse
-- operation starts at that same tree and header. A leaf at height
-- zero supplies the bytes of the replacement, including its own pad.
def NestedChanges :=
  (∀ f w (a b : Image f w) k v, TreeStep a b k v → Changed a b k v) ∧
  ∀ f (a i : Image f (some 0)) (k v : Key f) l r,
    let key := bytes f k
    let member := bytes f v
    let xs := l ++ r
    let ys := l ++ member :: r
    Split a.cfg l r member → Update.rows a.source = entries xs →
    TreeStep a i member (some []) →
    i.rows .unbounded .unbounded = entries ys ∧
    ∀ t sum (src : i.source = some t), t.rows.length < 2 ^ 64 →
    let raw := rootValue t sum
    t.rows = entries ys ∧
    raw = [3] ++ t.root.encode ++ little 16 sum.toNat ++ little 8 ys.length ∧
    (∀ ds, Walk i .unbounded .unbounded (members pool) ds) ∧
    ∀ (x y : Image f none) pad, TreeStep x y key (some raw) →
      Installed x y key (1 :: Spec.image a.cfg pad (entries xs)) raw ∧
      (∃ fits, ∀ (other : Point.Guard → Bytes → Group f) plan ds,
        let read := fun g bs => if bs = raw then Group.branch i t sum.toNat src fits
                                else other g bs
        Walk y .unbounded .unbounded (groups read plan) ds) ∧
      ∀ (j : Image f (some 0)) u, TreeStep i j member none →
        j.source = some u → j.height = 0 →
        j.rows .unbounded .unbounded = entries xs ∧
        ∃ after extra, let leaf := Spec.image j.cfg after (entries xs)
          j.store u.root = some (leaf ++ extra) ∧
          let saved := usedBytes (leaf ++ extra) leaf.length
          saved = leaf ∧ ∀ z, TreeStep y z key (some (1 :: saved)) →
            Installed y z key raw (1 :: saved)

end TableProgress.Multi.Map

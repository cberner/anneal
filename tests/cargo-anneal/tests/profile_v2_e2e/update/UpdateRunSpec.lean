-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntrySuccessSpec
import UpdateLawSpec
import UpdateProbeSpec
import FrameDeleteSpec

namespace Update
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open TreeFlow.Rebuild (Grant)

namespace Guard

-- Select the bytes, slot and constructor from the actual descent,
-- even if the caller of the leaf subsequently split the root.
noncomputable def fromTip (t : Cascade.Tip) (base : List Request) (v : Bytes) :=
  payload t.a.c t.a.p t.a.page t.x.i v (which t.own base)

noncomputable def returned (w : Direct.Reads.Path) :=
  fromTip w.tip w.base.2

def ReceivedAt (fixed : Bool) (b : Direct.Instance) (d : Directory) (s : Store)
    (u : Direct.Reads.Up) (t : Cascade.Tip) (base : List Request)
    (x : Child) (n : Nat) (old : Option Bytes) :=
  let a := u.a
  let before := present (header a.p a.sum.toNat n)
  let after := present (header x.1 x.2.toNat (u.r.length n))
  match old with
  | none =>
    u.r.old = none ∧
      Frame.Insertion fixed d s t base a true u.ids u.rs (guard 11) u.r ∧
      Direct.Raised (!fixed) b { a with n := n } u.r x ∧
      Public.Insert fixed a.c b before after a.k a.v absent
  | some v =>
    let g := fromTip t base v
    Carries fixed d s v g a true u.r u.rs u.ids ∧
      Frame.Insertion fixed d s t base a true u.ids u.rs g (fill u.r g) ∧
      Direct.Raised (!fixed) b { a with n := n } (fill u.r g) x ∧
      Public.Insert fixed a.c b before after a.k a.v (present g) ∧
      Reads fixed g v ∧ Quiet fixed g ∧ ∀ db, value db g = some v

def Received (fixed : Bool) (b : Direct.Instance) (d : Directory) (s : Store)
    (w : Direct.Reads.Path) (x : Child) (n : Nat) (old : Option Bytes) :=
  ReceivedAt fixed b d s w.up w.tip w.base.2 x n old

def ReturnedFrom (fixed : Bool) (b : Direct.Instance) (c : Config)
    (t : Driver.Search) (k : Bytes) (sum n : Nat) (res after g : Data) :=
  let start := present (header t.p sum n)
  Direct.Observed (!fixed) c b (Driver.initial c k true start) (some after)
    [Driver.loaded c t.p t.image,
      .call Site.descendDelete (Driver.Args c t.p t.image k true) (reply res g),
      Driver.finish c res (n - 1)] [] (success (present g)) after

-- Use the same guard while reading the old value and at the call
-- to the destructor. Each successful release finishes the same edit.
def Held {σ : Type} (a : Direct.Backend σ) (fixed : Bool) (b : Direct.Instance)
    (c : Config) (t : Driver.Search) (k : Bytes) (sum n : Nat) (res after : Data)
    (j : RemovePath.Job) (old : Option Bytes) (z : σ) :=
  ∃ i v, j.a.ids = [i] ∧ j.xs[i]? = some (k, v) ∧ old = some v ∧
    let g := payload c j.a.p j.a.page i v (source j)
    Direct.CutPath.HitWith g (!fixed) ⟨c, j.a.p, j.a.page, i, j.a.q⟩
      true j.own ∧
    Bubble (!fixed) c k g t ∧
    Frame.Deletion (!fixed) true c k g t res ∧
    ReturnedFrom fixed b c t k sum n res after g ∧
    Public.Remove fixed c b (present (header t.p sum n)) after k (present g) ∧
    Reads fixed g v ∧ value (a.read z) g = some v ∧ Drops fixed c g j i

end Guard

abbrev Post :=
  Store → Nat → Option View → Bytes → Option Bytes → Option Bytes →
    Store → Option Child → Nat → Prop

-- Only the initial store, the successful local reads, grants and
-- their service contracts are premises. In particular the recursive
-- edit, installed root, prior value and published store are outputs.
def RunsInsert (fixed : Bool) (c : Config) (cmp : Compare)
    (pick : Separator) (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    (∀ q buf k v, RemovePath.Inputs c d (a.read x) → Input c k v →
      Storage c d q buf (leafSize c [(k, v)]) →
      Direct.Observed (!fixed) c b (initial c (.bytes k) (.bytes v) absent) none
        (Direct.spawn c q k v (written c buf k v)) [] (success (.fields [absent, guard 0]))
        (present (header q 999 1)) ∧
      Public.Insert fixed c b absent (present (header q 999 1)) k v absent ∧
      Direct.Written a c x d [Grow.singleton q buf k v] fun db =>
        post (a.read x) 0 none k (some v) none db
          (some (q, BitVec.ofNat 128 999)) 1) ∧
    ∀ h t (w : Direct.Reads.Path) (g : Grant),
      let u := w.up
      Starts c d (a.read x) h t → u.a.c = c → u.a.p = t.root → u.right = true →
      w.Allowed pick d (a.read x) → u.Space c g d →
      let root := u.install g
      let old := lookup u.a.k t.rows
      let n := t.rows.length
      Path fixed c cmp d (a.read x) u.a.k old (Replacement c u.a.k u.a.v)
        u.a.p u.ids ∧
      Direct.AtLeaf.Edits (!fixed) w.tip (a.read x) w.base.1 w.base.2 ∧
      Guard.Received fixed b d (a.read x) w root.1 n old ∧
      Direct.Written a c x d (u.rs ++ root.2) fun db =>
        post (a.read x) h (some t) u.a.k (some u.a.v) old db (some root.1)
          (u.r.length n)

-- All successful releases start at the very state in which the
-- caller observed the guard. Non-delayed releases leave it alone.
def Finished {σ : Type} (a : Direct.Backend σ) (fixed : Bool) (c : Config)
    (b : Direct.Instance) (post : Post) (x : σ) (d : Directory) (h : Nat)
    (v : View) (k : Bytes) (sum : BitVec 128) (j : RemovePath.Job)
    (u : Direct.Cuts.Up) (root : Option Child) (rs : List Request) :=
  let before := u.rs ++ rs
  let old := lookup k v.rows
  let n := v.rows.length
  let cell := RemovePath.endRoot (n - 1) root
  (∃ z, Direct.Run a c x before z) ∧
  ∀ z, Direct.Run a c x before z →
    Guard.Held a fixed b c u.t k sum.toNat n u.r.arg cell j old z ∧
    (∃ y, Direct.Release a c z j y) ∧
    ∀ y, Direct.Release a c z j y →
      Direct.Run a c z j.pending y ∧
      a.Tracks y (final d (before ++ j.pending)) ∧
      (j.delayed = false → y = z) ∧
      (j.delayed = true → Guard.Pending c j (a.read z) (a.read y)) ∧
      post (a.read x) h (some v) k none old (a.read y) root (n - 1)

def RunsDelete (fixed : Bool) (c : Config) (cmp : Compare)
    (pick : Separator) (b : Direct.Instance) (post : Post) :=
  (∀ k, Point.typed fixed k →
    Direct.Observed (!fixed) c b (Driver.initial c k true absent) none [] []
      (success absent) absent ∧
    Public.Remove fixed c b absent absent k absent ∧
    ∀ s, post s 0 none k none none s none 0) ∧
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    (∀ h v (t : Driver.Search) k (sum : BitVec 128),
      Starts c d (a.read x) h v → Point.typed fixed k → t.p = v.root →
      t.Open d (a.read x) false → Sampled c cmp k false t →
      let n := v.rows.length
      let old := present (header t.p sum.toNat n)
      Direct.Observed (!fixed) c b (Driver.initial c k true old) none
        [Driver.loaded c t.p t.image,
         Driver.descend c t.p t.image k true false (subtree t.p)]
        [] (success absent) old ∧
      Public.Remove fixed c b old old k absent ∧
      Frame.Deletion (!fixed) false c k absent t (subtree t.p) ∧
      Direct.Written a c x d [] fun db =>
        post (a.read x) h (some v) k none none db (some (t.p, sum)) n) ∧
    ∀ h v (j : RemovePath.Job) (w : Direct.Cuts.Path) (g : Grant)
      (sum : BitVec 128) k,
      let u := w.up j
      Starts c d (a.read x) h v → Point.typed fixed k → j.a.c = c →
      u.t.p = v.root → j.single = true → j.allow = true →
      Sampled c cmp k true u.t →
      w.Allowed pick j d (a.read x) → Direct.Cuts.Space c (final d u.rs) g u.r →
      let root := Direct.Cuts.install g u.r
      Finished a fixed c b post x d h v k sum j u root.1 root.2

end Update

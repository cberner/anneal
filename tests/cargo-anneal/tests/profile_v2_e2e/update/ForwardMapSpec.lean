-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardClientSpec

namespace Update.Machine
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open Direct.Primitive (Success Returns)

-- Relate the returned guard to the exact old slot of this key. Its
-- destructor and the backend release use the same removal job.
def Removed (fixed : Bool) (c : Config) (j : RemovePath.Job)
    (k : Bytes) (old : Option Bytes) (r : Result) :=
  ∃ i v, j.a.ids = [i] ∧ j.xs[i]? = some (k, v) ∧ old = some v ∧
    let g := Guard.payload c j.a.p j.a.page i v (Guard.source j)
    r.Delivers g ∧ Guard.Drops fixed c g j i

-- Replacing a value may return a copy, an immutable page or a
-- snapshot. None can delete a row while releasing the guard.
def Replaced (fixed : Bool) (w : Direct.Reads.Path)
    (old : Option Bytes) (r : Result) :=
  ∀ v, old = some v →
    let g := Guard.returned w v
    r.Delivers g ∧ Guard.Quiet fixed g ∧
      Guard.which w.tip.own w.base.2 ≠ .pending

-- No proposed worker return or transaction suffix is required. The
-- schedule is an output of the primitive search and allocation feed.
def Insert (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) (post : Post) :=
  ∀ (τ : Type) (db : Direct.Backend τ) x d, db.Contract c → db.Tracks x d →
    ∀ h t (f : Feed.Supply) sum k v, Starts c d (db.read x) h t →
    let op := Direct.Primitive.insert (f.input c cmp) pick d (db.read x)
      c h t.root sum k v
    Success op → ∃ w g q, Returns op (w, g) ∧
      let u := w.up
      let n := t.rows.length
      let root := u.install g
      let before := present (header t.root sum.toNat n)
      u.a.k = k ∧ u.a.v = v ∧ Call.slotValue w = lookup k t.rows ∧
      q.subtree = u.rs ∧ q.root = root.2 ∧
      let calls := Direct.topCalls { u.a with n := n }
        (Call.response w (lookup k t.rows)) root.1
      q.Straight calls.1 calls.2 ∧
      Launch (insertId fixed) (Call.put fixed c before k v) b
        (initial c (.bytes k) (.bytes v) before) db x q
        (fun y r =>
          let count := u.r.length n
          r.Reads fixed (db.read y) (lookup k t.rows) ∧
          r.header = some (Call.headerOf root.1 count) ∧
          Replaced fixed w (lookup k t.rows) r ∧
          post (db.read x) h (some t) k (some v) (lookup k t.rows)
            (db.read y) (some root.1) count)

-- The finisher sees the response of this descent and the new count.
-- Its scheduled store to the root cell agrees with the caller's cell.
def Schedule.Cut (q : Schedule) (c : Config) (t : Driver.Search) (k : Bytes)
    (j : RemovePath.Job) (res cell : Data) (n : Nat) :=
  ∃ i v, j.a.ids = [i] ∧ j.xs[i]? = some (k, v) ∧
    let g := Guard.payload c j.a.p j.a.page i v (Guard.source j)
    q.events = [Driver.loaded c t.p t.image,
      .call Site.descendDelete (Driver.Args c t.p t.image k true) (Guard.reply res g),
      Driver.finish c res n] ∧ q.drops = [] ∧ q.effect = some cell

-- Inspect the old value in the machine's held image. A delayed erase
-- is the release service on exactly that state. It has a successor,
-- and every successor has the claimed contents.
def Delete (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) (post : Post) :=
  ∀ (τ : Type) (db : Direct.Backend τ) x d, db.Contract c → db.Tracks x d →
    ∀ h t (f : Feed.Supply) k (sum : BitVec 128),
    Starts c d (db.read x) h t → Point.typed fixed k →
    let op := Direct.Primitive.delete (f.input c cmp) pick d (db.read x)
      c h t.root k true
    Success op → ∃ j w g q, Returns op (j, w, g) ∧
      let u := w.up j
      let n := t.rows.length
      let root := Direct.Cuts.install g u.r
      let before := present (header t.root sum.toNat n)
      q.subtree = u.rs ∧ q.root = root.2 ∧
      q.finish = Direct.Replay.services (!fixed) c (n - 1) u.r g.p ∧
      q.Cut c u.t k j u.r.arg (RemovePath.endRoot (n - 1) root.1) (n - 1) ∧
      Launch (removeId fixed) (Call.cut fixed c before k) b
        (Driver.initial c k true before) db x q
        (fun held r =>
          r.Reads fixed (db.read held) (lookup k t.rows) ∧
          r.header = some (RemovePath.endRoot (n - 1) root.1) ∧
          Removed fixed c j k (lookup k t.rows) r ∧
          (∃ y, Direct.Release db c held j y) ∧
          ∀ y, Direct.Release db c held j y →
            Direct.Run db c held j.pending y ∧
            (j.delayed = false → y = held) ∧
            (j.delayed = true → Guard.Pending c j (db.read held) (db.read y)) ∧
            post (db.read x) h (some t) k none (lookup k t.rows)
              (db.read y) root.1 (n - 1))

def Forward (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (post : Post) :=
  RemoveEmpty fixed c del post ∧ Create fixed c ins post ∧
    Miss fixed c cmp del post ∧ Insert fixed c cmp pick ins post ∧
    Delete fixed c cmp pick del post

end Update.Machine

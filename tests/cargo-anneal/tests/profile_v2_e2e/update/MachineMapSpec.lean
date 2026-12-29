-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineResultSpec

namespace Update.Machine
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open Direct.Primitive (Success Returns)

-- Derive the path, local grants and stack from the page images. No
-- recursive reply is prescribed. Each returning frame must receive
-- the tuple of the child actually run by this invocation.
def Inserts (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h t (f : Feed.Supply) sum k v, Starts c d (a.read x) h t →
    let op := Direct.Primitive.insert (f.input c cmp) pick d (a.read x)
      c h t.root sum k v
    Success op → ∃ w g, Returns op (w, g) ∧
      let u := w.up
      let n := t.rows.length
      let m := Call.insertMethod fixed u.a n
      let root := u.install g
      u.a.c = c ∧ u.a.p = t.root ∧ u.a.sum = sum ∧ u.a.k = k ∧ u.a.v = v ∧
      ∃ ps es,
        Frame.Issued (!fixed) (Call.fromPage w) d (a.read x) w.tip w.base.2
          u.a true u.ids u.rs ps ∧
        Frame.Entered (!fixed) w.tip u.a true ps es ∧
        Clients (insertId fixed) m b (initial c (.bytes k) (.bytes v) m.before)
          (some (Frame.Nested es)) (Call.contacts { u.a with n := n } g.p) none
          (fun visit r _ =>
            let log := u.rs ++ root.2
            let count := u.r.length n
            Call.publications (Publish.context w) ps g.buf visit = some log ∧
            ∀ after, Direct.Run a c x log after →
              r.Reads fixed (a.read after) (lookup k t.rows) ∧
              r.header = some (Call.headerOf root.1 count) ∧
              post (a.read x) h (some t) k (some v) (lookup k t.rows)
                (a.read after) (some root.1) count)

-- Recovery of the old bytes precedes the destructor. The map in the
-- postcondition uses the image after releasing that very guard.
def Deletes (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) (post : Post) :=
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    ∀ h t (f : Feed.Supply) k (sum : BitVec 128),
    Starts c d (a.read x) h t → Point.typed fixed k →
    let op := Direct.Primitive.delete (f.input c cmp) pick d (a.read x)
      c h t.root k true
    Success op → ∃ j w g, Returns op (j, w, g) ∧
      let u := w.up j
      let n := t.rows.length
      let root := Direct.Cuts.install g u.r
      ∃ i v route, j.a.ids = [i] ∧ j.xs[i]? = some (k, v) ∧
        let guard := Guard.payload c j.a.p j.a.page i v (Guard.source j)
        route.search.p = t.root ∧
        Publish.Accounts (!fixed) c k guard u.t u.rs j w route ∧
        let m := Call.deleteMethod fixed c route.search k sum.toNat n
        ∀ changes cell, Clients (removeId fixed) m b (Driver.initial c k true m.before)
          (some fun ys => Publish.charged (!fixed) c k guard route ys changes)
          (Call.deleteCalls c route.search k n) (some cell)
          (fun visit r events => ∀ suffix held after,
            Publish.Closed (!fixed) c (n - 1) j g m.before visit.reply
              events cell suffix →
            Direct.Run a c x (changes ++ suffix) held → Direct.Release a c held j after →
            changes = u.rs ∧ suffix = root.2 ∧ lookup k t.rows = some v ∧
            events = Direct.Replay.services (!fixed) c (n - 1) u.r g.p ∧
            r.Reads fixed (a.read held) (lookup k t.rows) ∧
            Guard.Drops fixed c guard j i ∧ Direct.Run a c held j.pending after ∧
            r.header = some (RemovePath.endRoot (n - 1) root.1) ∧
            post (a.read x) h (some t) k none (lookup k t.rows)
              (a.read after) root.1 (n - 1))

def Maps (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (post : Post) :=
  Empty fixed c del post ∧ Creates fixed c ins post ∧ Misses fixed c cmp del post ∧
    Inserts fixed c cmp pick ins post ∧ Deletes fixed c cmp pick del post

end Update.Machine

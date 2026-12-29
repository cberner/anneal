-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ObservedEditSpec

namespace Update.Call
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open TreeFlow.Rebuild (Grant)

def Created {σ : Type} (a : Direct.Backend σ) (fixed : Bool)
    (b : Direct.Instance) (c : Config) (post : Post) (x : σ)
    (q : Page) (buf k v : Bytes) :=
  let m := put fixed c absent k v
  let init := initial c (.bytes k) (.bytes v) absent
  let calls := Direct.spawn c q k v (written c buf k v)
  let cell := present (header q 999 1)
  Enabled (fun z : Visit × σ =>
    m.run b init none (fun _ => calls) none z.1 ∧
    Direct.Run a c x [Grow.singleton q buf k v] z.2)
  (fun z => m.returns z.1 unit (success (.fields [absent, guard 0])) absent cell ∧
    post (a.read x) 0 none k (some v) none (a.read z.2)
      (some (q, BitVec.ofNat 128 999)) 1)

def Empty (fixed : Bool) (c : Config) (b : Direct.Instance) (post : Post)
    (s : Store) (k : Bytes) :=
  let m := cut fixed c absent k
  Enabled (m.run b (Driver.initial c k true absent) none (fun _ => []) none)
    (fun x => m.returns x unit (success absent) absent absent ∧
      post s 0 none k none none s none 0)

def Missed {σ : Type} (a : Direct.Backend σ) (fixed : Bool)
    (b : Direct.Instance) (c : Config) (post : Post) (x : σ) (h : Nat)
    (t : View) (k : Bytes) (sum : BitVec 128) (search : Driver.Search) :=
  let n := t.rows.length
  let m := deleteMethod fixed c search k sum.toNat n
  let calls := fun y => [Driver.loaded c search.p search.image,
    Event.call Site.descendDelete (Driver.Args c search.p search.image k true) y]
  ∃ ps, Frame.CutCalls (!fixed) false c k absent search ps ∧
    Enabled (fun z : Visit × σ =>
      m.run b (Driver.initial c k true m.before)
        (some (Frame.forwarded (!fixed) false c k absent search))
        calls none z.1 ∧
        Direct.Run a c x [] z.2)
    (fun z =>
      m.returns z.1 (Driver.answer (subtree search.p) false) (success absent)
        absent m.before ∧
      post (a.read x) h (some t) k none none (a.read z.2) (some (search.p, sum)) n)

-- Quantify over the local grants without taking an expected
-- recursive reply, installed cell, page log or guard as a premise.
def Coverage (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) (post : Post) :=
  (∀ s k, Point.typed fixed k → Empty fixed c del post s k) ∧
  ∀ (σ : Type) (a : Direct.Backend σ) x d, a.Contract c → a.Tracks x d →
    (∀ q buf k v, RemovePath.Inputs c d (a.read x) → Input c k v →
      Storage c d q buf (leafSize c [(k, v)]) →
      Created a fixed ins c post x q buf k v) ∧
    (∀ h t (w : Direct.Reads.Path) (g : Grant),
      let u := w.up
      Starts c d (a.read x) h t → u.a.c = c → u.a.p = t.root → u.right = true →
      w.Allowed pick d (a.read x) → u.Space c g d →
      Inserted a fixed ins c post x d h t w g) ∧
    (∀ h v (t : Driver.Search) k (sum : BitVec 128),
      Starts c d (a.read x) h v → Point.typed fixed k → t.p = v.root →
      t.Open d (a.read x) false → Sampled c cmp k false t →
      Missed a fixed del c post x h v k sum t) ∧
    ∀ h v (j : RemovePath.Job) (w : Direct.Cuts.Path) (g : Grant)
      (sum : BitVec 128) k,
      let u := w.up j
      Starts c d (a.read x) h v → Point.typed fixed k → j.a.c = c →
      u.t.p = v.root → j.single = true → j.allow = true →
      Sampled c cmp k true u.t → w.Allowed pick j d (a.read x) →
      Direct.Cuts.Space c (final d u.rs) g u.r →
      Deleted a fixed del c pick post x d h v k sum j w g

end Update.Call

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnWorkerSpec

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog

variable {σ τ : Type}

-- These are local obligations for an interpreter of the page calls,
-- frame layouts and individual blocks. The schedule may specify the
-- effect of a finish callback. The caller supplies no visit, final
-- image, public return or recursive frame run.
def Ready (e : Engine σ) (a : Adapter σ τ) (id : Nat) (m : Call.Method)
    (b : Direct.Instance) (init : Regs) (db : Direct.Backend τ) (before : τ)
    (q : Schedule) (input : Query) (s : σ) :=
  e.initial input s ∧ e.depth s = 1 ∧ a.state s = before ∧
    Here e id 0 0 s ∧ Opened a.abi s m.outer m ∧
    Determinate e a.service ∧ Complete e a id ∧
    Started m init b q e a id db s

-- Use an ordinary successful return for this query. The local ABI
-- rules are parametric in block entry states and checked against the
-- derived schedule. The caller need not provide a trace.
def Drives (e : Engine σ) (id : Nat) (m : Call.Method) (b : Direct.Instance)
    (init : Regs) (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (post : τ → Result → Prop) :=
  Installed e id m b ∧
  ∀ a input s, Ready e a id m b init db before q input s →
    (∃ out, Run e a.service (.done (.returned out)) s) ∧
    ∀ out, Run e a.service (.done (.returned out)) s →
      let held := a.held out.callerMem
      Direct.Run db m.config before q.requests held ∧
      post held (a.result out)

-- Preserve the projected execution for proofs that carry a property
-- of the worker state through the two public return edges.
def Projected (m : Call.Method) (b : Direct.Instance) (init : Regs) (q : Schedule) :=
  ∃ stack calls v, m.run b init stack calls q.effect v ∧
    q.events = v.controller.events ∧ q.drops = v.controller.drops

-- Keep both directions. The local simulation constructs a run. A
-- successful caller can instead check the ABI facts on prefixes and
-- recover the simulation. Both decode the caller's own memory.
def Launch (id : Nat) (m : Call.Method) (b : Direct.Instance) (init : Regs)
    (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (post : τ → Result → Prop) :=
  (((Drives (sequential id) id m b init db before q post ∧ Projected m b init q) ∧
    Drives (borrows id) id m b init db before q post ∧
    Caller.FromReturn (sequential id) id m b init db before q post ∧
    Caller.FromReturn (borrows id) id m b init db before q post) ∧
   Caller.Certified (sequential id) id m b init db before q post ∧
   Caller.Certified (borrows id) id m b init db before q post) ∧
  Memory.Serves (sequential id) id m b init db before q post ∧
  Memory.Serves (borrows id) id m b init db before q post ∧
  Caller.ByService (sequential id) id m b init db before q post ∧
  Caller.ByService (borrows id) id m b init db before q post

-- These controllers do not invoke the deletion finisher. Only a finish
-- consumes the effect field, so it is immaterial in this case.
def Schedule.Straight (q : Schedule) (events : List Event) (drops : List Data) :=
  q.events = events ∧ q.drops = drops ∧ q.finish = [] ∧ q.effect = none

-- An empty delete needs no controller callbacks. A miss still checks
-- the search of the original image and the two controller calls.
def RemoveEmpty (fixed : Bool) (c : Config) (b : Direct.Instance) (post : Post) :=
  ∀ (τ : Type) (db : Direct.Backend τ) x k, Point.typed fixed k →
    ∃ q, q.requests = [] ∧ q.Straight [] [] ∧
      Launch (removeId fixed) (Call.cut fixed c absent k) b
        (Driver.initial c k true absent) db x q
        (fun y r => y = x ∧ r.Reads fixed (db.read y) none ∧
          r.header = some absent ∧ post (db.read x) 0 none k none none (db.read y) none 0)

def Create (fixed : Bool) (c : Config) (b : Direct.Instance) (post : Post) :=
  ∀ (τ : Type) (db : Direct.Backend τ) x d, db.Contract c → db.Tracks x d →
    ∀ p buf k v, RemovePath.Inputs c d (db.read x) → Grow.Input c k v →
    Storage c d p buf (leafSize c [(k, v)]) →
    ∃ q, q.subtree = [] ∧ q.root = [Grow.singleton p buf k v] ∧
      q.Straight (Direct.spawn c p k v (Grow.written c buf k v)) [] ∧
      Launch (insertId fixed) (Call.put fixed c absent k v) b
        (Grow.initial c (.bytes k) (.bytes v) absent) db x q
        (fun y r => r.Reads fixed (db.read y) none ∧
          r.header = some (present (header p 999 1)) ∧
          post (db.read x) 0 none k (some v) none (db.read y)
            (some (p, BitVec.ofNat 128 999)) 1)

def Miss (fixed : Bool) (c : Config) (cmp : Compare)
    (b : Direct.Instance) (post : Post) :=
  ∀ (τ : Type) (db : Direct.Backend τ) x d, db.Contract c → db.Tracks x d →
    ∀ h t (f : Feed.Supply) k (sum : BitVec 128),
    Starts c d (db.read x) h t → Point.typed fixed k → lookup k t.rows = none →
    let n := t.rows.length
    let before := present (header t.root sum.toNat n)
    ∃ search q, Direct.Primitive.Returns
      (Direct.Primitive.miss (f.input c cmp) d (db.read x) c h t.root k) search ∧
      search.p = t.root ∧ q.requests = [] ∧
      q.Straight [Driver.loaded c search.p search.image,
        Driver.descend c search.p search.image k true false (subtree search.p)] [] ∧
      Launch (removeId fixed) (Call.cut fixed c before k) b
        (Driver.initial c k true before) db x q
        (fun y r => y = x ∧ r.Reads fixed (db.read y) none ∧
          r.header = some before ∧
          post (db.read x) h (some t) k none none (db.read y) (some (t.root, sum)) n)

end Update.Machine

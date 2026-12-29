-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanDeleteSpec
import FeedObservedSpec
import ReachNextSpec

namespace Update.Table
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Action Returns)

variable {σ τ : Type}

-- Check the directory against the actual transaction, even for an
-- empty table. The checksum has no meaning without a root.
structure Snapshot (τ : Type) where
  version : τ
  directory : Directory
  height : Nat
  tree : Option View
  sum : BitVec 128

def Snapshot.root (s : Snapshot τ) : Option Child :=
  s.tree.map fun t => (t.root, s.sum)

noncomputable def Snapshot.header (s : Snapshot τ) :=
  Memory.encode (Plan.Trial.headerAt s.root (rows s.tree).length)

structure Ready (db : Direct.Backend τ) (c : Config) (s : Snapshot τ) : Prop where
  live : db.Tracks s.version s.directory
  pages : RemovePath.Inputs c s.directory (db.read s.version)
  valid : Valid c (db.read s.version) s.height s.tree
  count : (rows s.tree).length < 2 ^ 64
  budget : ∀ t, s.tree = some t → Tracked s.directory t ∧ Reach.Limits s.directory t

-- A miss does not consume a reservation. The lookup here limits
-- the allocator obligation. The service below probes the page bytes
-- to decide whether a key is present, independently of this lookup.
noncomputable def Space (fixed : Bool) (c : Config) (cmp : Compare)
    (pick : Separator) (db : Direct.Backend τ) (s : Snapshot τ)
    (f : Feed.Supply) (k : Bytes) (value : Option Bytes) : Prop :=
  match s.tree, value with
  | none, none => Point.typed fixed k
  | none, some v =>
    let size := leafSize c [(k, v)]
    let g := f.reserve 0 size
    Grow.Input c k v ∧ Storage c s.directory g.p g.buf size
  | some t, none =>
    Point.typed fixed k ∧ (lookup k t.rows ≠ none →
      Feed.reserveDelete f pick s.directory (db.read s.version) c cmp s.height t.root k)
  | some t, some v =>
    Grow.Input c k v ∧ Feed.reserveInsert f pick s.directory
      (db.read s.version) c cmp s.height t.root s.sum k v

-- The operation takes no proposed path or caller trace. Both
-- alternatives of a removal use the same search on the same store.
-- Returns quantifies over every continuation, so it fixes the exact
-- schedule and rules out success of the operation with a different one.
noncomputable def issue (fixed : Bool) (c : Config) (cmp : Compare)
    (pick : Separator) (db : Direct.Backend τ) (s : Snapshot τ)
    (f : Feed.Supply) (k : Bytes) (value : Option Bytes) : Action Plan.Work :=
  let a := f.input c cmp
  let image := db.read s.version
  match s.tree, value with
  | none, none => Direct.Primitive.give Plan.idle
  | none, some v =>
    let g := f.reserve 0 (leafSize c [(k, v)])
    Direct.Primitive.give (Plan.spawn c g.p g.buf k v)
  | some t, some v => fun post =>
    Direct.Primitive.insert a pick s.directory image c s.height t.root s.sum k v
      fun z => post (Plan.insert t.rows.length z.1 z.2)
  | some t, none => fun post =>
    Direct.Primitive.miss a s.directory image c s.height t.root k
      (fun path => post (Plan.missed c k path)) ∨
    Direct.Primitive.delete a pick s.directory image c s.height t.root k true
      (fun z => ∃ work, Plan.delete fixed c k t.rows.length z.1 z.2.1 z.2.2 =
        some work ∧ post work)

-- The event schedule is a projection. The finite checker takes
-- the same operation including the reservation for a new root.
noncomputable def respond (fixed : Bool) (c : Config) (cmp : Compare)
    (pick : Separator) (db : Direct.Backend τ) (s : Snapshot τ)
    (f : Feed.Supply) (k : Bytes) (value : Option Bytes) : Action Schedule :=
  fun post => issue fixed c cmp pick db s f k value (fun w => post w.q)

-- The caller supplies only the obligation decoded from the old guard.
-- There is no removal job, candidate page image or chosen post-state.
noncomputable def Release (db : Direct.Backend τ) (c : Config) (held : τ) :
    Option Memory.Removal → τ → Prop
  | none, y => y = held
  | some r, y => r.width = c.keyWidth ∧ ∃ page,
    db.read held r.page = some page ∧
      db.publish held r.page (some (Guard.erased c page r.slot)) y

end Update.Table

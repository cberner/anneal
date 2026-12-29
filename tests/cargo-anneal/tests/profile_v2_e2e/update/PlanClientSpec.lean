-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanRouteSpec
import UpdateLawSpec

namespace Update.Plan
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

-- A new tree takes just the reservation and input bytes. No controller
-- path, saved value or register witness is an argument of these laws.
def Create (fixed : Bool) (c : Config) (cmp : Compare) (b : Direct.Instance) :=
  ∀ (σ τ : Type) (a : Trial σ τ) d p buf k v,
    a.Valid fixed c (insertId fixed) → a.db.Contract c → a.db.Tracks a.before d →
    RemovePath.Inputs c d a.initial → Grow.Input c k v →
    Storage c d p buf (leafSize c [(k, v)]) →
    a.adding fixed c b absent k v (spawn c p buf k v) = true →
    let root := some (p, BitVec.ofNat 128 999)
    a.Ran c (spawn c p buf k v) fun out =>
      a.Seen none root 1 none out ∧
      Output fixed c cmp a.initial 0 none k (some v) none (a.db.read a.held) root 1

def Empty (fixed : Bool) (c : Config) (cmp : Compare) (b : Direct.Instance) :=
  ∀ (σ τ : Type) (a : Trial σ τ) k, a.Valid fixed c (removeId fixed) →
    Point.typed fixed k → a.cutting fixed c b absent k idle = true →
    a.Ran c idle fun out =>
      a.held = a.before ∧ a.Seen none none 0 none out ∧
      Output fixed c cmp a.initial 0 none k none none (a.db.read a.held) none 0

def cell (t : View) (sum : BitVec 128) :=
  present (header t.root sum.toNat t.rows.length)

-- Bind the plan inside the primitive operation. The proof of absence
-- is a conclusion even when the search traverses several branches.
def Miss (fixed : Bool) (c : Config) (cmp : Compare) (b : Direct.Instance) :=
  ∀ (σ τ : Type) (a : Trial σ τ) d h t (f : Feed.Supply) k sum,
    a.Valid fixed c (removeId fixed) → a.db.Contract c → a.db.Tracks a.before d →
    Starts c d a.initial h t → Point.typed fixed k →
    let op := Direct.Primitive.miss (f.input c cmp) d a.initial c h t.root k
    op (fun path =>
      a.cutting fixed c b (cell t sum) k (missed c k path) = true) →
    ∃ path, Returns op path ∧ lookup k t.rows = none ∧
      a.Ran c (missed c k path) fun out =>
        a.held = a.before ∧ a.Seen none (some (t.root, sum)) t.rows.length none out ∧
        Output fixed c cmp a.initial h (some t) k none none
          (a.db.read a.held) (some (t.root, sum)) t.rows.length

def Insert (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) :=
  ∀ (σ τ : Type) (a : Trial σ τ) d h t (f : Feed.Supply) sum k v,
    a.Valid fixed c (insertId fixed) → a.db.Contract c → a.db.Tracks a.before d →
    Starts c d a.initial h t →
    let op := Direct.Primitive.insert (f.input c cmp) pick d a.initial c h t.root sum k v
    op (fun z =>
      a.adding fixed c b (cell t sum) k v (insert t.rows.length z.1 z.2) = true) →
    ∃ w g, Returns op (w, g) ∧ Call.slotValue w = lookup k t.rows ∧
      let root := some (w.up.install g).1
      let count := w.up.r.length t.rows.length
      a.Ran c (insert t.rows.length w g) fun out =>
        a.Seen (lookup k t.rows) root count none out ∧
        Output fixed c cmp a.initial h (some t) k (some v) (lookup k t.rows)
          (a.db.read a.held) root count

end Update.Plan

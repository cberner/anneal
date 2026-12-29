-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanClientSpec

namespace Update.Plan
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

-- The service may be holding a mutable value guard after the public
-- return. It must be possible to release it, and every release must
-- implement this same edit with the indicated single deferred erase.
def Settles {σ τ : Type} (a : Trial σ τ) (fixed : Bool) (c : Config)
    (cmp : Compare) (h : Nat) (t : View) (k : Bytes) (j : RemovePath.Job)
    (root : Option Child) (out : Out) :=
  ∃ i v, j.a.ids = [i] ∧ j.xs[i]? = some (k, v) ∧ lookup k t.rows = some v ∧
    a.Seen (some v) root (t.rows.length - 1)
      (Memory.due c j.a.p i (Guard.source j)) out ∧
    (∃ y, Direct.Release a.db c a.held j y) ∧
    ∀ y, Direct.Release a.db c a.held j y →
      Direct.Run a.db c a.held j.pending y ∧
      (j.delayed = false → y = a.held) ∧
      (j.delayed = true → Guard.Pending c j (a.db.read a.held) (a.db.read y)) ∧
      Output fixed c cmp a.initial h (some t) k none (lookup k t.rows)
        (a.db.read y) root (t.rows.length - 1)

-- The service supplies page and reservation replies. It does not
-- supply an erase, repair, resulting tree, or expected value.
def Delete (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (b : Direct.Instance) :=
  ∀ (σ τ : Type) (a : Trial σ τ) d h t (f : Feed.Supply) k sum,
    a.Valid fixed c (removeId fixed) → a.db.Contract c → a.db.Tracks a.before d →
    Starts c d a.initial h t → Point.typed fixed k →
    let op := Direct.Primitive.delete (f.input c cmp) pick d a.initial c h t.root k true
    op (fun z =>
      (delete fixed c k t.rows.length z.1 z.2.1 z.2.2).map
        (a.cutting fixed c b (cell t sum) k) = some true) →
    ∃ j w g plan, Returns op (j, w, g) ∧
      delete fixed c k t.rows.length j w g = some plan ∧
      let root := (Direct.Cuts.install g (w.up j).r).1
      a.Ran c plan (Settles a fixed c cmp h t k j root)

def Checks (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (ins del : Direct.Instance) :=
  Empty fixed c cmp del ∧ Create fixed c cmp ins ∧ Miss fixed c cmp del ∧
    Insert fixed c cmp pick ins ∧ Delete fixed c cmp pick del

def Law :=
  (∀ c, Checks true (Direct.words c) compareWords (fun a _ => a)
    Direct.Calls.insertWord Direct.Calls.deleteWord) ∧
  ∀ c, Checks false (Direct.slices c) compareBytes (byteSeparator none)
    Direct.Calls.insertBytes Direct.Calls.deleteBytes

end Update.Plan

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableSpec

namespace Update.Descent
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Direct.Primitive (Returns)

variable {σ τ : Type}


-- Derive the local frame inputs from the primitive service. The
-- recursive result and the list of requests are outputs. The two
-- lists of insertion frames describe the same code at different
-- entry points. Use the full bodies to obtain the child returns
-- and their continuations to interpret the page services.
inductive Subcall where
  | idle
  | put (ctx : List Publish.Context) (layers entries : List Frame.Code)
  | miss (t : Driver.Search)
  | cut (saved : Data) (route : Publish.Route)

def BoundTo (fixed : Bool) (c : Config) (cmp : Compare) (pick : Separator)
    (db : Direct.Backend τ) (s : Table.Snapshot τ) (f : Feed.Supply)
    (k : Bytes) (value : Option Bytes) (task : Subcall) :=
  let a := f.input c cmp
  let store := db.read s.version
  let d := s.directory
  match s.tree, value, task with
  | none, _, .idle => True
  | some t, some v, .put ctx ps es =>
    ∃ w g, Returns (Direct.Primitive.insert a pick d store c s.height
      t.root s.sum k v) (w, g) ∧
      ctx = Publish.context w ∧
      Frame.Issued (!fixed) (Call.fromPage w) d store w.tip w.base.2
        w.up.a true w.up.ids w.up.rs ps ∧
      Frame.Layers (!fixed) (Call.fromPage w) store w ps ∧
      Frame.Entered (!fixed) w.tip w.up.a true ps es
  | some t, none, .miss p =>
    Returns (Direct.Primitive.miss a d store c s.height t.root k) p
  | some t, none, .cut saved route =>
    ∃ j w g i v, Returns (Direct.Primitive.delete a pick d store c s.height
      t.root k true) (j, w, g) ∧
      j.a.ids = [i] ∧ j.xs[i]? = some (k, v) ∧
      saved = Guard.payload c j.a.p j.a.page i v (Guard.source j) ∧
      (∃ ps, Frame.CutCalls (!fixed) true c k saved (w.up j).t ps) ∧
      Publish.Accounts (!fixed) c k saved (w.up j).t (w.up j).rs j w route
  | _, _, _ => False

def recursive (id : Nat) : Bool :=
  Nat.beq id Site.descendInsert || Nat.beq id Site.descendDelete

def Subcall.site : Subcall → Option Nat
  | .idle => none
  | .put .. => some Site.descendInsert
  | .miss _ | .cut .. => some Site.descendDelete

-- These runs contain no proposed top-level reply, scheduled
-- subtree batch or public caller return. Transfer each child result
-- through the actual continuation, starting at the innermost frame.
def Subcall.Runs (fixed : Bool) (c : Config) (k : Bytes)
    (ys : List Data) (rs : List Request) : Subcall → Prop
  | .idle => False
  | .put ctx ps es =>
    Frame.Nested es ys ∧ Publish.writes ctx ps ys = some rs
  | .miss t =>
    Frame.forwarded (!fixed) false c k absent t ys ∧ rs = []
  | .cut saved route =>
    Publish.charged (!fixed) c k saved route ys rs

def Explains (fixed : Bool) (c : Config) (k : Bytes) (q : Schedule) (d : Subcall) :=
  ∀ id xs v, Event.call id xs v ∈ q.events → recursive id = true →
    d.site = some id ∧
    (∃ ys, d.Runs fixed c k ys q.subtree) ∧
    ∀ ys rs, d.Runs fixed c k ys rs → ys.head? = some v ∧ rs = q.subtree

end Update.Descent

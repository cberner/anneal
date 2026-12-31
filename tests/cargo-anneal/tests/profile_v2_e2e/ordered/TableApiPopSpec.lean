-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopKeySpec
import TableApiPopCursorSpec
import ScanSpec
import UpdateCheckSpec

namespace TableApi.Pop
open Spec Dispatch Point

open TreeFlow.RemovePath TreeFlow.Rebuild

-- Define the endpoint without using search, a cursor, or a page index.
def End (last : Bool) (xs : List Entry) (e : Entry) (kept : List Entry) :=
  if last then xs = kept ++ [e] else xs = e :: kept

def edge (last : Bool) : Gap Bytes := if last then .past else .start

def Descended (w : Scan.World) (last : Bool) (p : Page) (x : Scan.Focus) :=
  let run := fun finish value path =>
    Scan.Trace w .descend [.page p, Scan.gap (edge last), .mutable (.frames []),
      .mutable Scan.fetcher] (.live [p]) finish value [.frames path, Scan.fetcher]
  (∃ done, run (.live done) (Scan.ok (Scan.leafValue x.tip)) x.path) ∨
    ∃ done q path, w.allow done q = false ∧
      run (.failed done q) (Scan.err (.failure q)) path

structure Located (f : Bool) (c : Config) (cmp : Compare) (s : Store) (last : Bool)
    (h : Nat) (t : View) (x : Scan.Focus) (e : Entry) (kept : List Entry) : Prop where
  split : End last t.rows e kept
  index : inBounds last x.tip.pos x.tip.len
  slot : ∃ page xs, s x.tip.page = some page ∧ Fields.LeafFields c page xs ∧
    x.tip.len = xs.length ∧ xs[Index last x.tip.pos]? = some e
  gap : Scan.AtGap c s h t x (if last then t.rows else []) (if last then [] else t.rows)
  descent : ∀ allow,
    let w : Scan.World := ⟨c, s, cmp, Scan.probes f c cmp, allow⟩
    Scan.Down w (edge last) t.root x ∧ Descended w last t.root x

-- The grants name the physical page and path returned by descent. Up
-- evaluates bottom-up from the local allocation and sibling responses.
-- Neither the selected bytes, output tree nor selected-key search is an
-- input. The saved vector is consumed in reverse in pop_leaf_entry.
def frames (hs : List Hop) : List Scan.Frame :=
  (hs.map fun h => Scan.Frame.mk h.parent.parent h.parent.i).reverse

structure Grants (c : Config) (pick : Separator) (d : PageLog.Directory) (s : Store)
    (t : View) (last : Bool) (x : Scan.Focus) (j : Job) (w : Direct.Cuts.Path)
    (g : Grant) : Prop where
  cfg : j.a.c = c
  top : (w.up j).t.p = t.root
  single : j.single = true
  allow : j.allow = true
  page : j.a.p = x.tip.page
  index : j.a.ids = [Index last x.tip.pos]
  path : frames (w.up j).hs = x.path
  localReads : w.Allowed pick j d s
  space : Direct.Cuts.Space c (PageLog.final d (w.up j).rs) g (w.up j).r

-- A delayed value guard pins the old image up to its destructor. The
-- key has no erase action and still decodes after releasing the value.
def Published (f : Bool) (c : Config) (cmp : Compare) (s : Store) (h : Nat) (t : View)
    (e : Entry) (kept : List Entry) (db : Store) (root : Option TreeFlow.Child) :=
  Update.Output f c cmp s h (some t) e.1 none (some e.2) db root kept.length ∧
  t.rows.length = kept.length + 1 ∧
  ∃ level view, Option.map View.root view = root.map Prod.fst ∧
    Update.Valid c db level view ∧ Update.rows view = kept ∧
    lookup e.1 kept = none ∧
    (∀ k, k ≠ e.1 → lookup k kept = lookup k t.rows) ∧
    (kept = [] → view = none)

def Released {σ : Type} (a : Direct.Backend σ) (f : Bool) (c : Config) (cmp : Compare)
    (start : σ) (h : Nat) (t : View) (e : Entry) (kept : List Entry)
    (j : Job) (u : Direct.Cuts.Up) (g : Grant) (i : Nat) (v : Data) :=
  let root := Direct.Cuts.install g u.r
  let writes := u.rs ++ root.2
  (∃ z, Direct.Run a c start writes z) ∧
  ∀ z, Direct.Run a c start writes z →
    Update.Guard.Reads f v e.2 ∧ Update.Guard.value (a.read z) v = some e.2 ∧
    Update.Guard.Drops f c v j i ∧ (∃ y, Direct.Release a c z j y) ∧
    ∀ y, Direct.Release a c z j y →
      Direct.Run a c z j.pending y ∧
      (j.delayed = false → y = z) ∧
      (j.delayed = true → Update.Guard.Pending c j (a.read z) (a.read y)) ∧
      Published f c cmp (a.read start) h t e kept (a.read y) root.1

def Delivers (c : Config) (root : Data) (last : Bool) (out : Data) :=
  ∀ name, Run (pop last) [writeTable name c root]
    [⟨.newMut, Update.loans c root, handle⟩, ⟨.seek, [handle, toward last], Point.ok unit⟩,
     ⟨if last then .removePrev else .removeNext, [handle], out⟩, merge] out

-- The native controller uses handles. Slot replays its successful
-- deletion with concrete guards. Require that exact reply at the head
-- of the projected loop and the same ordered pair at the public exit.
def Popped {σ : Type} (a : Direct.Backend σ) (f : Bool) (c : Config) (cmp : Compare)
    (start : σ) (h : Nat) (t : View) (last : Bool) (x : Scan.Focus)
    (e : Entry) (kept : List Entry) (j : Job) (w : Direct.Cuts.Path)
    (g : Grant) (sum : BitVec 128) :=
  let u := w.up j
  let n := t.rows.length
  let root := present (TreeFlow.header t.root sum.toNat n)
  let i := Index last x.tip.pos
  let k := keyGuard j i e.1
  let v := Update.Guard.payload c j.a.p j.a.page i e.2 (Update.Guard.source j)
  let reply := Point.ok (.fields [j.reply.arg, present k, v])
  let op := body c t.root sum.toNat n
  let path := TreeFlow.Driver.path u.hs
  a.read start t.root = some u.t.image ∧ j.xs[i]? = some e ∧ KeyBuilt f j i e.1 ∧
  Ready c t.root sum.toNat n last (immutable t.root u.t.image)
    (tip j.a.old x.tip.pos x.tip.len) ∧
  Taken c root last j.a.old x.tip.pos x.tip.len u.hs ∧
  TreeFlow.Driver.indexed u.hs ∧ TreeFlow.Driver.top u.hs j.reply.arg = u.r.arg ∧
  TreeFlow.Driver.Pop ⟨c, j.a.p, j.a.page, i, j.a.q⟩ u.hs t.root sum.toNat n j.own ∧
  PopLoop c t.root sum.toNat n j.a.old i u.hs j.reply.arg k v ∧
  Delivers c root last (Point.ok (present (.fields [k, v]))) ∧
  Slot f ⟨c, j.a.p, j.a.page, i, j.a.q⟩ j e k v reply ∧
  Returns .popLeaf [op, j.a.old, path, .word i]
    (erase op j.a.old i reply :: (ascend op path k v n (fun _ => none) u.hs j.reply.arg).1)
    (Point.ok (.fields [k, v])) ∧
  Released a f c cmp start h t e kept j u g i v

def Mutation (f : Bool) (c : Config) (cmp : Compare) (pick : Separator) :=
  ∀ (σ : Type) (a : Direct.Backend σ) start d, a.Contract c → a.Tracks start d →
  ∀ h t, TreeEdit.Starts c d (a.read start) h t → ∀ last,
    ∃ x e kept, Located f c cmp (a.read start) last h t x e kept ∧
      ∀ j w g sum, Grants c pick d (a.read start) t last x j w g →
        Popped a f c cmp start h t last x e kept j w g sum

def Law :=
  (CursorLaw ∧ LoopLaw) ∧ (∀ c last, Empty c last ∧ Delivers c absent last (Point.ok absent)) ∧
  (∀ c, Mutation true (Direct.words c) compareWords (fun a _ => a)) ∧
  ∀ c, Mutation false (Direct.slices c) compareBytes (byteSeparator none)

end TableApi.Pop

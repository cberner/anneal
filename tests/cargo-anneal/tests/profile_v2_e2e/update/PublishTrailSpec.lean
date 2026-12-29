-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublishRepairSpec

namespace Update.Publish.Trail
open Spec Dispatch TreeFlow TreeFlow.Repair TreeFlow.RemovePath PageLog
open PlanDelete Direct.Repair

-- Keep the service arguments as well as the return value. The bill
-- reads the pushes, builder grants and releases of this invocation.
-- The execution consumes those very same segments in program order.
structure Main where
  prefixCalls : List Frame.Input
  pushes : List Event
  builds : List Event
  tail : List Event

def Main.inputs (m : Main) :=
  m.prefixCalls ++ Frame.events (m.pushes ++ m.builds ++ m.tail)

structure Record where
  service : List Frame.Input
  returned : Data
  body : Main

-- A successful call of 189 includes either 188 (redirect) or 164
-- (finalize). Supply only its arguments and primitive services. Its
-- result must be computed before the outer function can resume.
structure Plan where
  sub : Frame.Code
  resume : Data → Main

def Executes (byte : Bool) (w : Parent) (input : Data)
    (plan : Plan) (t : Record) (out : Data) :=
  t.service = plan.sub.start.inputs ∧
  Frame.Executes plan.sub (success t.returned) ∧
  t.body = plan.resume t.returned ∧
  Frame.Executes ⟨repair byte, 0, init (w.source input), t.body.inputs⟩
    (success out)

noncomputable def ending (b : Bool) (c : Config) (a : Parts) (last : End) : Frame.Code :=
  let size := [Event.call 41 [branchBuilder] absent,
    .call 150 [branchBuilder] (.word (a.size c))]
  let es := match last with
    | .promote => match a.nodes with
      | [x] => [Event.call 41 [branchBuilder] (present (entryChild x))]
      | _ => []
    | .short => size ++
        [Event.call 37 [branchBuilder] (.fields [a.childrenArg, a.keysArg])]
    | .build g => size ++ builder b g.p
  ⟨finalize b, Frame.beginAt [branchBuilder, .word c.pageSize] es⟩

def replace (b : Bool) (r : Redirect) (own : Bool) : Plan :=
  let es := compare b r
  let perm := permit r.a own
  let calls :=
    if r.same then Frame.events (es ++ [Direct.Path.release r.a.p r.a.page])
    else if own then Frame.events (es ++ perm :: change r.a r.i r.child)
    else Frame.events (es ++ [perm]) ++ Frame.borrow :: Frame.events (copy b r)
  ⟨⟨redirect b, 0, init r.args, calls⟩, fun v =>
    ⟨Frame.events [page b r.a, .call 188 r.args (success v)], [], [],
      if r.copied own then [close r.a.c r.a.p] else []⟩⟩

def start (b : Bool) (w : Parent) :=
  Frame.events (page b w.a :: read b w.a) ++
    Frame.borrow :: Frame.events (count w.a :: allocate b w.c w.n)

noncomputable def prune (b : Bool) (w : Parent) (last : End) : Plan :=
  ⟨ending b w.c w.without last, fun v =>
    ⟨start b w, count w.a :: (children w 0 w.a.ps ++
      count w.a :: count w.a :: keys w 0 w.kept), [],
      Direct.Repair.finish w v ++ retire w⟩⟩

noncomputable def spare (b : Bool) (a : Leaves) (last : End) : Plan :=
  let w := a.p
  ⟨ending b a.c a.exchanged last, fun v =>
    ⟨start b w ++ Frame.events (Direct.Repair.saved b a ++ Direct.Repair.lookup b a) ++
        [Frame.borrow],
      makeLeaf b a a.cut.kept ++ [rows a],
      [.call 162 [leafBuilder] (success (writable a.q)),
       .call 146 [branchBuilder, w.a.rd] unit, numberOf b a.q,
       .call 40 [branchBuilder, .word w.i, num a.q, .word 999] unit],
      Direct.Repair.finish w v ++ retire w ++
        [drop a.q, Direct.Path.release a.m.q a.peer, .call 20 [.bytes a.page] unit]⟩⟩

noncomputable def sweep (b : Bool) (m : Merge) (header pushes : List Event)
    (needed : Prop) (z : Joined) (last : End) : Plan :=
  let w := m.p
  ⟨ending b w.c (w.rebuilt z) last, fun v =>
    ⟨start b w ++ Frame.events (header ++ first w) ++ [Frame.borrow],
      pushes, deliver b m needed z, Direct.Repair.last b m v⟩⟩

noncomputable def inner (b : Bool) (a : Pair) (gs : Direct.Cuts.Buffers)
    (last : End) (g : Direct.Cuts.Group) : Plan :=
  let z := (gs.branch (a.join g.nodes)).1
  let m := match g with
    | .child x => a.start x
    | .branch v => a.partialGroup v
  let es := match g with
    | .child x => singleton b a x
    | .branch v => Direct.Repair.group b a v
  sweep b m (branchView b a) es (a.need g.nodes) z last

noncomputable def merge (b : Bool) (a : Leaves) (xs ys : List Entry)
    (gs : Direct.Cuts.Buffers) (k : Bytes) (last : End) : Plan :=
  let data := together a xs ys
  let z := (gs.leaf data k).1
  let prefixCalls := Direct.Repair.saved b a ++ (Direct.Repair.lookup b a ++ [count a.p.a])
  sweep b a.m prefixCalls (mix b a) (Rebuild.divide a.c data) z last

def partialBranch : Data → Option Direct.Cuts.Group
  | .tagged 4 [q, .word n] => do
    let p ← number q
    some (.child (p, BitVec.ofNat 128 n))
  | .tagged 3 [.vector xs, .vector ys] => do
    let ps ← items node xs
    let ks ← items key ys
    some (.branch ⟨ps, ks⟩)
  | _ => none

-- Decode the selector and the old image at the 191 → 189 boundary.
-- A pending leaf never obtains a second image from the grant source.
noncomputable def prepare (b : Bool) (w : Parent) (p : Page) :
    RepairCall → Data → Option Plan
  | .replace own g, .tagged 0 [child] => do
    let q ← number child
    some (replace b (patch w p q g) own)
  | .empty last, .tagged 1 [] => some (prune b w last)
  | .inner page ps ks gs last, v => do
    let g ← partialBranch v
    some (inner b ⟨w, page, ps, ks⟩ gs last g)
  | .spare _ page single g last, .tagged 2 [.bytes image, sel] => do
    let ids ← positions sel
    some (spare b ⟨w, image, page, ids, single, g.p⟩ last)
  | .merge xs ys page single q gs k last, .tagged 2 [.bytes image, sel] => do
    let ids ← positions sel
    some (merge b ⟨w, image, page, ids, single, q⟩ xs ys gs k last)
  | _, _ => none

end Update.Publish.Trail

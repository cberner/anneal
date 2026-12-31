-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryGateSpec
import ProgressEditSpec

namespace TableProgress.Fault
open Spec Dispatch TreeFlow TreeFlow.Grow PlanDelete

-- Use the pinned entry bodies themselves, not a successful-run
-- controller with an arbitrary error event added at the boundary.
def insertion (byte : Bool) := if byte then ByteProgram.body_184 else WordProgram.body_184
def removal (byte : Bool) := if byte then ByteProgram.body_192 else WordProgram.body_192

def Unchanged (b : Trusted.MirAst.Body) (old e : Data) (s : Regs) (events : List Event) :=
  Path b (fun _ => False) (fun pc state => ∃ t,
    step b pc state = some (t, .done (Point.err e)) ∧ t 1000 = some old) 0 s events

def refused (c : Config) (p : Page) (e : Data) :=
  Event.call 170 [allocator c, num p, absent] (Point.err e)

def Refused (b : Bool) (c : Config) (p : Page) (n sum : Nat) (k v : Bytes) (e : Data) :=
  let root := present (header p sum n)
  Unchanged (insertion b) root e (initial c (.bytes k) (.bytes v) root) [refused c p e] ∧
  Unchanged (removal b) root e (Driver.initial c k true root) [refused c p e]

-- A failure below the root returns through the same handler but has
-- already passed the root page and checksum to the recursive call.
def Denied (b : Bool) (a : Source) (e : Data) :=
  let root := present (header a.p a.sum.toNat a.n)
  let loaded := Direct.Path.load a.c a.p a.page
  Unchanged (insertion b) root e (initial a.c (.bytes a.k) (.bytes a.v) root)
    [loaded, .call 183 (a.call true) (Point.err e)] ∧
  Unchanged (removal b) root e (Driver.initial a.c a.k true root)
    [loaded, .call 191 (Driver.Args a.c a.p a.page a.k true) (Point.err e)]

-- The full Dispatch interpreter observes ArcInner.data, whereas the
-- direct controller projects the same tracker to the service identity.
def emptyFrame (c : Config) (k v : Bytes) :=
  let op := Data.fields [.alias 1000, allocator c, .token 5, .fields [tracking], unit, unit, unit]
  pack [(1, op), (2, .bytes k), (3, .bytes v), (1000, absent)]

def NoLeaf (b : Bool) (c : Config) (k v : Bytes) (e : Data) :=
  let widthCall := Event.call (Direct.Path.fixed b) [] (width c.keyWidth)
  Unchanged (insertion b) absent e (emptyFrame c k v)
    [widthCall, widthCall,
      .call 69 [allocator c, tracking, .word 1, width c.keyWidth, width c.valueWidth] leafBuilder,
      .call 70 [leafBuilder, .bytes k, .bytes v] unit, .call 162 [leafBuilder] (Point.err e)]

-- Both the native forwarding bodies and the table callers see this
-- exact error. No old-value guard is manufactured on the error path.
open Update in
def FailedInsert (f : Bool) (c : Config) (root : Data) (k v : Bytes) (e : Data) :=
  let a := Point.asValue f k
  let b := Point.asValue f v
  let out := Point.err e
  let op := operation c root
  Setup f c root ∧ Encoded f k ∧ Encoded f v ∧
  Trace (forward f) [op, a, b]
    [encode f k, encode f v, .call (if f then 84 else 46) [op, .bytes k, .bytes v] out] out ∧
  Trace (insertBody f) [account c root, a, b]
    [start f c root, .call (if f then 34 else 31) [op, a, b] out, release, finish] out ∧
  ∀ name, TableApi.Run .writeInsert [TableApi.writeTable name c root, a, b]
    [TableApi.validate k v (TableApi.checkedSize k.length v.length), TableApi.setup c root,
      TableApi.inserting c root a b out, TableApi.merge] out

open Update in
def FailedRemove (f : Bool) (c : Config) (root : Data) (k : Bytes) (e : Data) :=
  let a := Point.asValue f k
  let out := Point.err e
  let op := operation c root
  Setup f c root ∧ Encoded f k ∧
  Trace (backward f) [op, a]
    [encode f k, .call (if f then 86 else 85) [op, .bytes k, .word 1] out] out ∧
  Trace (removeBody f) [account c root, a]
    [start f c root, .call (if f then 37 else 36) [op, a] out, release, finish] out ∧
  ∀ name, TableApi.Run .writeRemove [TableApi.writeTable name c root, a]
    [TableApi.setup c root, TableApi.deleting c root a out, TableApi.merge] out

-- 'below' distinguishes a failed fetch from a permitted fetch followed
-- by an error deeper in the tree. In either case, drop this page once.
open Direct.Path in
def inserting (b : Bool) (l : Lift.Layer) (below : Bool) (e : Data) :=
  let visit := if below then
    [load l.c l.child l.data] ++
    (if l.right then [Event.call 28 [l.a.rd] (.word l.a.ps.length)] else []) ++
    [.call 183 (l.childSource.call l.rightmost) (Point.err e)]
  else [refused l.c l.child e]
  Trace (insert b) (l.parent.call l.right)
    ([.call (memory b) [l.a.old] (.page l.a.page),
      .call (fixed b) [] (width l.c.keyWidth),
      .call 26 [l.a.old, width l.c.keyWidth] l.a.rd,
      .call 139 [l.a.rd, .bytes l.key] (.fields [.word l.i, num l.child]),
      .call 29 [l.a.rd, .word l.i] (present (.word (l.a.sum l.i).toNat))] ++
      visit ++ [release l.p l.a.page]) (Point.err e)

open Direct.Path in
def removing (b : Bool) (l : Lift.Layer) (below : Bool) (e : Data) :=
  let args := Driver.Args l.c l.p l.a.page l.key true
  let visit := if below then
    [load l.c l.child l.data,
      .call 191 (Driver.Args l.c l.child l.data l.key true) (Point.err e)]
  else [refused l.c l.child e]
  Trace (deletion b) args [.call (memory b) [l.a.old] (.page l.a.page),
    .call 190 args (Point.err e)] (Point.err e) ∧
  Trace (eraseBranch b) args
    ([.call (number b) [l.a.old] (num l.p),
      .call (fixed b) [] (width l.c.keyWidth),
      .call 26 [l.a.old, width l.c.keyWidth] l.a.rd,
      .call 139 [l.a.rd, .bytes l.key] (.fields [.word l.i, num l.child])] ++
      visit ++ [release l.p l.a.page]) (Point.err e)

def Frame (b : Bool) (l : Lift.Layer) (below : Bool) (e : Data) :=
  inserting b l below e ∧ removing b l below e

end TableProgress.Fault

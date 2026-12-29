-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameRunSpec

namespace Update.Frame
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog Direct PlanDelete
open Rebuild (Grant)

-- The program counter, saved locals and primitive answers of a
-- continuation. No field contains the function's own return value.
structure Start where
  pc : Nat
  regs : Regs
  inputs : List Input

def events (xs : List Event) := xs.map Input.event
def borrow := Input.core .arcServiceRef [tracking] tracking
def queue (p : Page) := Input.core .vecPush [.token 5, num p] unit

def Start.serves (frame : Start) (b : Trusted.MirAst.Body) (out : Data) :=
  Determines b frame.pc frame.regs frame.inputs out

section
open AtLeaf LeafCall

def inPlace (byte : Bool) (prior : Data) (t : Tip) (image : Bytes) : Start :=
  let a := t.a
  let x := t.x
  let done := acquire byte a x ++ current byte a x.i image
  let copy := Data.page t.kv.2
  ⟨54, AtLeaf.init a x, if x.found then
    events (number byte a :: AtLeaf.value a x.i t.kv) ++
    .core (.vec (.fromSlice (.int .i8 false) true)) [.bytes t.kv.2] copy ::
      events (.call 23 [copy] prior :: done)
  else events (number byte a :: done)⟩

def copied (byte : Bool) (prior : Data) (t : Tip) (g : Grant) : Start :=
  let a := t.a
  let x := t.x
  ⟨89, AtLeaf.init a x,
    events (AtLeaf.value a x.i t.kv ++ [number byte a, rangeAt a x.i, memory byte a]) ++
      borrow :: (events (patch byte a x.i g.p g.buf) ++
        queue a.p :: events [previous prior a x.i])⟩

noncomputable def edge (byte : Bool) (t : Tip) (g : Grant) (k : Bytes)
    (kv : Entry) (append : Bool) : Start :=
  let a := t.a
  let before := above a kv k
  let test := if t.x.i = 0 then [get a 0 kv, AtLeaf.key kv, AtLeaf.separator a.k kv.1 k] else before
  let add := newPage byte a g.p (Grow.written a.c g.buf a.k a.v)
  let finish := [number byte a, Direct.Path.release a.p a.page]
  ⟨if append then 142 else 14, AtLeaf.init a t.x,
    if append then events before ++ borrow :: events (add ++ finish)
    else borrow :: events (add ++ test ++ finish)⟩

-- Keep the original builder calls, allocation replies, disposal and
-- guard creation in one script. The first live registers precede
-- every push, including the one carrying the caller's new value.
def filling (byte : Bool) (a : Source) (x : Slot) (l r : List Entry) :=
  borrow :: events (AtLeaf.count a :: (AtLeaf.make byte a (n a + 1) ++
    AtLeaf.count a :: AtLeaf.feed a x l r))

def disposal (prior : Data) (a : Source) (x : Slot) :=
  let drop := Direct.Path.release a.p a.page
  let own := Event.call 179 [allocator a.c, num a.p] (boolean x.own)
  let check := [rangeAt a x.i, own]
  if x.found then
    if x.own then events (check ++ [.call 129 [old a] (.page a.page), drop]) ++
      borrow :: events [.call 166 [allocator a.c, num a.p, tracking] unit,
        .call 22 [.page a.page, .range (lo a x.i) (hi a x.i)] prior]
    else events check ++ queue a.p :: events [previous prior a x.i]
  else events [drop, Repair.close a.c a.p]

noncomputable def wholeLeaf (byte : Bool) (prior : Data) (t : Tip) (g : Grant) : Start :=
  let a := t.a
  let x := t.x
  ⟨168, AtLeaf.init a x, filling byte a x t.l t.r ++
    (events [AtLeaf.cut a t.rows, .call 162 [leafBuilder] (success (writable g.p)),
      number byte a] ++
    (disposal prior a x ++ events (Repair.numberOf byte g.p ::
      readValue byte a g.p (g.image a.c t.rows) x.i)))⟩

noncomputable def splitLeaf (byte : Bool) (prior : Data) (t : Tip)
    (g h : Grant) (k : Bytes) : Start :=
  let a := t.a
  let x := t.x
  let pair := success (.fields [writable g.p, .bytes k, writable h.p])
  ⟨168, AtLeaf.init a x, filling byte a x t.l t.r ++
    (events [AtLeaf.cut a t.rows, .call 161 [leafBuilder] pair] ++
    .core (.vec (.fromSlice (.int .i8 false) true)) [.bytes k] (.bytes k) ::
    (events [number byte a] ++
    (disposal prior a x ++ events (guarded byte a x g.p h.p
      (g.image a.c t.left) (h.image a.c t.rightRows)))))⟩

inductive Leaf (byte : Bool) (prior : Data) (t : Tip) (s : Store) :
    List Request → Start → Prop where
  | edit (image : Bytes) (write : effect t.a.c s t.a.p t.edit = some (some image)) :
    Leaf byte prior t s [⟨t.a.p, t.edit⟩] (inPlace byte prior t image)
  | copy (g : Grant) (hit : t.found = true) :
    Leaf byte prior t s [t.patch g.p, t.oldRetired] (copied byte prior t g)
  | large (g : Grant) (k : Bytes) (kv : Entry) (only : t.old = [kv])
      (miss : t.found = false) :
    Leaf byte prior t s [singleton g.p g.buf t.a.k t.a.v] (edge byte t g k kv false)
  | append (g : Grant) (k : Bytes) (kv : Entry) (last : t.old.getLast? = some kv)
      (miss : t.found = false) :
    Leaf byte prior t s [singleton g.p g.buf t.a.k t.a.v] (edge byte t g k kv true)
  | single (g : Grant) (last : t.x.i = n t.a → t.r = []) :
    Leaf byte prior t s [g.make t.rows, t.oldRetired] (wholeLeaf byte prior t g)
  | both (g h : Grant) (k : Bytes) (last : t.x.i = n t.a → t.r = []) :
    Leaf byte prior t s [g.make t.left, h.make t.rightRows, t.oldRetired]
      (splitLeaf byte prior t g h k)
end

-- Start before the branch builder allocation. Every pushed child,
-- checksum and separator comes from this execution with local 603
-- supplied by the lower frame.
def preparing (byte : Bool) (x : Lift.Add) :=
  match x.a.ps with
  | [] => []
  | p :: ps => borrow :: events (Splice.actions byte x p ps)

def built (byte : Bool) (x : Lift.Add) (g : Grant) : Start :=
  ⟨362, Rise.start x.l x.sibling, preparing byte x ++
    (events (Splice.test x :: (Repair.builder byte g.p ++ Splice.retire byte x)) ++
      [.release x.sibling.extra])⟩

def split (byte : Bool) (x : Lift.Add) (g h : Grant) : Start :=
  let m := middle x
  ⟨362, Rise.start x.l x.sibling, preparing byte x ++
    (events [Splice.test x, .call 160 [branchBuilder]
      (success (.fields [writable g.p, .bytes m, writable h.p])),
      Repair.numberOf byte g.p] ++
      .core (.vec (.fromSlice (.int .i8 false) true)) [.bytes m] (.bytes m) ::
        (events ([Repair.numberOf byte h.p, Repair.drop h.p, Repair.drop g.p] ++
          Splice.retire byte x) ++ [.release x.sibling.extra]))⟩

-- At the parent the call arguments are computed from the child's
-- reply. In particular slot 603 carries all five returned fields.
inductive Parent (byte : Bool) (l : Lift.Layer) (r : Result) :
    List Request → Start → Prop where
  | same (empty : r.sibling = none) (same : l.Same r) :
    Parent byte l r [] ⟨317, Rise.start l r,
      events [Repair.page byte l.a] ++
        .release absent :: events [Direct.Path.release l.p l.a.page]⟩
  | patch (empty : r.sibling = none) (dirty : ¬l.Same r) :
    Parent byte l r [⟨l.p, Lift.edit l r⟩] ⟨324, Rise.start l r,
      events (Rise.gate byte l true ++
        [Direct.Path.release l.p l.a.page,
         .call 171 [allocator l.c, num l.p] (success (writable l.p))] ++
        Rise.patch byte l r l.p ++ [Repair.drop l.p]) ++ [.release absent]⟩
  | clone (g : Grant) (empty : r.sibling = none) (dirty : ¬l.Same r) :
    Parent byte l r (Lift.copiedSteps l r g.p)
      ⟨324, Rise.start l r, events (Rise.gate byte l false ++ [Rise.read byte l]) ++
        borrow :: (events (Rise.clone byte l r g) ++ [.release absent])⟩
  | single (k : Bytes) (y : Child) (g : Grant) (child : r.sibling = some (k, y))
      (start : Splice.Prepared byte ⟨l, r, k, y⟩) :
    Parent byte l r [Lift.single (Lift.Add.mk l r k y).parts g, retire l]
      (built byte ⟨l, r, k, y⟩ g)
  | both (k : Bytes) (y : Child) (g h : Grant) (child : r.sibling = some (k, y))
      (start : Splice.Prepared byte ⟨l, r, k, y⟩) :
    Parent byte l r [Lift.left (Lift.Add.mk l r k y).parts g,
      Lift.right (Lift.Add.mk l r k y).parts h, retire l]
      (split byte ⟨l, r, k, y⟩ g h)

end Update.Frame

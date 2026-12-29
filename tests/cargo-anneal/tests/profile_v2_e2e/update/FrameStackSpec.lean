-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameInsertSpec
import EntryReadsSpec
import GuardInsertSpec

namespace Update.Frame
open Spec Dispatch TreeFlow TreeFlow.Grow TreeFlow.Cascade PageLog

-- A continuation takes the suspended caller state and the service
-- replies. Execution chooses its own list of block actions. No
-- schedule, trim or expected return value is an input to the code.
structure Code where
  body : Trusted.MirAst.Body
  start : Start

def Executes (x : Code) (out : Data) :=
  ∃ acts, acts.filterMap Action.reply = x.start.inputs ∧
    Runs x.body out acts x.start.pc x.start.regs

def Reports : List Code → List Data → Prop
  | [], [] => True
  | p :: ps, y :: ys => Executes p y ∧ Reports ps ys
  | _, _ => False

-- A caller does not supply the recursive result. Use the value that
-- the lower frame actually returned, retaining the arguments at the
-- first insert_helper call (body 183 in the controller program).
def send (v : Data) : List Input → Option (List Input)
  | [] => none
  | .event (.call 183 args _) :: rest => some (.event (.call 183 args v) :: rest)
  | x :: xs => do return x :: (← send v xs)

def receive (p : Code) : Option Data → Option Code
  | none => some p
  | some v => do
    let inputs ← send v p.start.inputs
    some { p with start := { p.start with inputs } }

-- Each execution starts on entry with the original arguments and
-- chooses its own actions. A parent with no call slot for the child
-- fails before execution. The root returns the head of the result list.
def Nested : List Code → List Data → Prop
  | [], [] => True
  | p :: ps, y :: ys =>
    Nested ps ys ∧ ∃ q, receive p ys.head? = some q ∧ Executes q y
  | _, _ => False

-- The first item is the return from the outermost frame.
def Answers (ps : List Code) (v : Data) :=
  (∃ ys, Reports ps ys) ∧
  ∀ ys, Reports ps ys → ys.head? = some v

-- Reconstruct the initial call. The prefix consists only of the
-- additional services before the first operation of the continuation.
-- The code must compute the control flow and all its live registers.
def launch (byte : Bool) (a : Source) (right : Bool) (es : List Event)
    (x : Start) : Code :=
  ⟨Direct.Path.insert byte, ⟨0, Dispatch.init (a.call right), events es ++ x.inputs⟩⟩

section
open Direct LeafCall AtLeaf PlanDelete

def opening (byte : Bool) (t : Tip) :=
  let a := t.a
  let extras := if t.found then [] else
    [Event.call 172 [allocator a.c] (.word a.c.pageSize),
     .call 108 [rd a, .word a.c.pageSize] (.test (large a))]
  Event.call (Direct.Path.memory byte) [old a] (.page a.page) ::
    Direct.Path.openLeaf byte a.c a.p a.page a.k t.x.i t.found ++ extras

def permission (byte : Bool) (t : Tip) :=
  let a := t.a
  [number byte a, .call 179 [allocator a.c, num a.p] (boolean t.x.own)] ++
    if t.x.own then [Event.call 122 (args a t.x) (.test (t.x.Permission a))] else []

def sizing (byte : Bool) (t : Tip) : List Event :=
  if t.x.right then
    AtLeaf.count t.a :: (if t.x.i = n t.a then capacity byte t.a else [])
  else []

-- Choose the requested observations by their endpoint. The endpoint
-- does not enter the interpreter. In particular, changing a hit or a
-- capacity decision must still reach the same continuation by running
-- from block zero with the original six arguments.
def probes (byte : Bool) (t : Tip) (pc : Nat) :=
  opening byte t ++
    if pc = 14 then [] else permission byte t ++
      if pc = 54 ∨ pc = 89 then [] else
        (if t.x.found then value t.a t.x.i t.kv else []) ++ sizing byte t

end

def Complete (byte : Bool) (a : Source) (right : Bool) (es : List Event)
    (x : Start) :=
  ∀ y, Executes (launch byte a right es x) y ↔ Executes ⟨Direct.Path.insert byte, x⟩ y

def LeafEntry (byte : Bool) (t : Tip) (x : Start) :=
  (x.pc ≠ 14 → t.x.own = true → Direct.AtLeaf.Closure byte t.a t.x) ∧
  Complete byte t.a t.right (probes byte t x.pc) x

-- Pair each continuation with an entry-started execution. The parent
-- takes the recursive reply from the lower entry-started calls.
inductive Entered (byte : Bool) (tip : Tip) :
    Source → Bool → List Code → List Code → Prop where
  | leaf (x : Start) :
    Entered byte tip tip.a tip.right [⟨Direct.Path.insert byte, x⟩]
      [launch byte tip.a tip.right (probes byte tip x.pc) x]
  | parent (l : Lift.Layer) (r : Result) (x : Start) {ps es}
      (below : Entered byte tip l.childSource l.rightmost ps es)
      (reply : Answers es (success r.arg)) :
    Entered byte tip l.parent l.right (⟨Direct.Path.insert byte, x⟩ :: ps)
      (launch byte l.parent l.right (Direct.Path.route byte l r) x :: es)

-- A parent may consume only the reply delivered by all successful
-- executions of the lower frames. The output of this frame is free.
inductive Issued (byte : Bool) (prior : Data) (d : Directory) (s : Store) :
    Tip → List Request → Source → Bool → List Page → List Request → List Code → Prop where
  | tip (t : Tip) {rs x}
      (opened : t.Open d s) (key : t.found = true → t.kv.1 = t.a.k)
      (leaf : Leaf byte prior t s rs x) (started : LeafEntry byte t x) :
    Issued byte prior d s t rs t.a t.right [t.a.p] rs
      [⟨Direct.Path.insert byte, x⟩]
  | up (l : Lift.Layer) (r : Result) {t base ids rs more ps x}
      (opened : TreeFlow.Cascade.Parent l d s)
      (slot : ∃ hit, Spec.Located l.c l.a.ks l.key l.i hit)
      (outside : l.p ∉ ids)
      (lower : Issued byte prior d s t base l.childSource l.rightmost ids rs ps)
      (child : Answers ps (success r.arg))
      (controller : Parent byte l r more x)
      (started : Complete byte l.parent l.right (Direct.Path.route byte l r) x) :
    Issued byte prior d s t base l.parent l.right (l.p :: ids) (rs ++ more)
      (⟨Direct.Path.insert byte, x⟩ :: ps)

-- Keep each issued frame tied to the service path, including the
-- exact layer and its child report. The original buffers are recovered
-- from these grants when the caller decodes the recorded publications.
inductive Layers (byte : Bool) (prior : Data) (s : Store) :
    Direct.Reads.Path → List Code → Prop where
  | tip (t : Tip) (e : Direct.Reads.Leaf) {x}
      (leaf : Leaf byte prior t s (e.apply t).2 x) :
    Layers byte prior s (.leaf t e) [⟨Direct.Path.insert byte, x⟩]
  | up (l : Lift.Layer) (e : Direct.Reads.BranchRead) {lower : Direct.Reads.Path} {ps x} {r : Result}
      (child : Layers byte prior s lower ps)
      (answer : Answers ps (success r.arg))
      (parent : Parent byte l r (e.apply l lower.up.r).2 x) :
    Layers byte prior s (.branch l e lower) (⟨Direct.Path.insert byte, x⟩ :: ps)

def Insertion (fixed : Bool) (d : Directory) (s : Store) (t : Tip)
    (base : List Request) (a : Source) (right : Bool)
    (ids : List Page) (rs : List Request) (prior : Data) (r : Result) :=
  ∃ ps, Issued (!fixed) prior d s t base a right ids rs ps ∧ Answers ps (success r.arg)

-- The parent receives the entire five-field tuple through local
-- 603. Rebuild the live registers without reading the recorded
-- value of 603. A missing caller slot cannot supply a default.
def deliver (p : Code) (child : Data) : Option Code := do
  let .tagged 0 [arg] := child | none
  let s := p.start.regs
  let a ← s 1
  let page ← s 2
  let rd ← s 590
  let pos ← s 594
  let sum ← s 3
  let addr ← s 595
  let check ← s 599
  let drop ← s 912
  let regs := pack [(1, a), (2, page), (3, sum), (590, rd), (594, pos),
    (595, addr), (599, check), (603, arg), (912, drop)]
  some { p with start := { p.start with regs := regs } }

def pushed : List Code → List Data → Prop
  | [], [] => True
  | p :: ps, v :: ys =>
    pushed ps ys ∧
      match ys with
      | [] => Executes p v
      | child :: _ => ∃ q, deliver p child = some q ∧ Executes q v
  | _, _ => False

end Update.Frame

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryMir
import EntryTraceSpec

namespace Direct.Path
open Trusted.MirAst Spec Dispatch TreeFlow
open TreeFlow.Driver PlanDelete

def deletion (byte : Bool) :=
  if byte then ByteProgram.body_191 else WordProgram.body_191

def eraseBranch (byte : Bool) :=
  if byte then ByteProgram.body_190 else WordProgram.body_190

def eraseLeaf (byte : Bool) :=
  if byte then ByteProgram.body_181 else WordProgram.body_181

def memory (byte : Bool) := if byte then 9 else 4
def number (byte : Bool) := if byte then 8 else 3
def fixed (byte : Bool) := if byte then 4 else 10

-- Use Dispatch.Trace on the original programs, with the direct call
-- ids checked in Bound. Calls record arguments as well as results.
def Forward (byte : Bool) (c : Config) (p : Page) (page key : Bytes)
    (allow hit : Bool) (v : Data) (leaf : Bool) :=
  let args := Args c p page key allow
  let out := Driver.answer v hit
  let id := if leaf then 181 else 190
  Trace (deletion byte) args
    [.call (memory byte) [immutable p page] (.page page), .call id args out] out

def release (p : Page) (page : Bytes) :=
  Event.call 14 [immutable p page] unit

def load (c : Config) (p : Page) (page : Bytes) :=
  Event.call 170 [allocator c, num p, absent] (success (immutable p page))

def Handle (byte : Bool) (a : Branch) (i : Nat) (p : Page) (page key : Bytes)
    (allow hit : Bool) (before after : Data) :=
  let args := Args a.c a.p a.page key allow
  Trace (eraseBranch byte) args
    ([.call (number byte) [a.old] (num a.p),
      .call (fixed byte) [] (width a.c.keyWidth),
      .call 26 [a.old, width a.c.keyWidth] a.rd,
      .call 139 [a.rd, .bytes key] (.fields [.word i, num p]),
      load a.c p page,
      .call 191 (Args a.c p page key allow) (Driver.answer before hit)] ++
     if hit then
       [.call 189 [helper a.c, a.old, .word i, before] (success after)]
     else [release a.p a.page])
    (Driver.answer (if hit then after else subtree a.p) hit)

def openLeaf (byte : Bool) (c : Config) (p : Page) (page key : Bytes)
    (i : Nat) (hit : Bool) : List Event :=
  [.call (memory byte) [immutable p page] (.page page),
   .call (fixed byte) [] (width c.keyWidth),
   .call (fixed byte) [] (width c.valueWidth),
   .call 49 [.page page, width c.keyWidth, width c.valueWidth] (view c page),
   .call 54 [view c page, .bytes key] (.fields [.word i, boolean hit])]

def Lookup (byte : Bool) (s : Single) (key : Bytes) (allow own hit : Bool) :=
  Trace (eraseLeaf byte) (Args s.c s.p s.page key allow)
    (openLeaf byte s.c s.p s.page key s.i hit ++
      if hit then [.call 180 (s.input allow false)
        (s.output allow own false s.a.choice)]
      else [.call (number byte) [s.a.old] (num s.p), release s.p s.page])
    (Driver.answer
      (if hit then s.a.completed (one s.i) allow own s.a.choice
       else subtree s.p) hit)

-- Couple each returned deletion to the search frame which consumes it.
-- Unlike the controller adapter, a miss takes the page-release edge.
def Walk (byte : Bool) (c : Config) (key : Bytes) (allow hit : Bool) :
    Search → Prop
  | t@(.stop p bs _ i q own) =>
    Forward byte c p bs key allow hit (t.report c allow hit) true ∧
    Lookup byte ⟨c, p, bs, i, q⟩ key allow own hit
  | t@(.frame p bs ps ks i child after) =>
    Forward byte c p bs key allow hit (t.report c allow hit) false ∧
    Handle byte ⟨c, p, bs, ps, ks⟩ i child.p child.image key allow hit
      (child.report c allow hit) after ∧
    Walk byte c key allow hit child

def Searched (c : Config) (key : Bytes) (allow hit : Bool) (t : Search)
    (res : Data) :=
  t.Calls c key allow hit ∧ Walk c.keyWidth.isNone c key allow hit t ∧
  t.report c allow hit = res

end Direct.Path

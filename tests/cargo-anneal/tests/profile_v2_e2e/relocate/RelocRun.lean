-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocCalls

namespace Reloc
open Spec

-- The entry bodies and all recursively interpreted callees are
-- parameters. In the native instances these come from the capture.
-- The three allocator operations use the independent service bodies.
structure Table where
  typed : Instance
  fixed : Instance
  get : Instance
  helper : Instance
  newTree : Instance
  getRoot : Instance
  untyped : Instance
  header : Instance
  openReader : Instance
  readCount : Instance
  childCount : Instance
  childPage : Instance
  openWriter : Instance
  writeCount : Instance
  writeChild : Instance

def source (k : Kind) : Table :=
  ⟨k.typed, k.fixed, k.get, Input.helper, Input.newTree,
    Input.getRoot, Input.untyped, Input.header, Input.openReader,
    Input.readCount, Input.childCount, Input.childPage,
    Input.openWriter, Input.writeCount, Input.writeChild⟩

def Table.callee (p : Table) : Site → Option Instance
  | .width => some p.fixed
  | .getPage => some Input.getPage
  | .getMut => some Input.getMut
  | .free => some Input.freePage
  | .typedRoot => some p.get
  | .newTree => some p.newTree
  | .getRoot => some p.getRoot
  | .untyped => some p.untyped
  | .header => some p.header
  | .openReader => some p.openReader
  | .readCount => some p.readCount
  | .childCount => some p.childCount
  | .childPage => some p.childPage
  | .openWriter => some p.openWriter
  | .writeCount => some p.writeCount
  | .writeChild => some p.writeChild
  | _ => none

abbrev callee (k : Kind) := (source k).callee

-- Check the resolved rustc name at every call to another interpreted
-- method. For the two instantiations with shared code this also links
-- their distinct get_root and fixed_width calls.
def symbolAt (pc : Nat) : List (Nat × String) → Option String
  | [] => none
  | (block, name) :: xs =>
    if pc = block then some name else symbolAt pc xs

def Linked (caller : Instance) (pc : Nat) (child : Instance) :=
  symbolAt pc caller.symbols = some child.identity

-- Each derivation is finite and ends at a MIR return. Neither a failed
-- check nor an unreachable or diverging terminator has a rule. The first
-- argument comes back separately to account for mutable receiver writes.
inductive Drive (k : Kind) (r : Plan) (program : Table) :
    Instance → Data → Data → Frame → Nat → Regs → Frame → Prop where
  | jump {b ret recv out pc s f t next} :
      step b pc s f.buf = some (t, .jump next) →
      Drive k r program b ret recv out next t f → Drive k r program b ret recv out pc s f
  | check {b ret recv out pc s f t p next} :
      step b pc s f.buf = some (t, .check p next) → p →
      Drive k r program b ret recv out next t f → Drive k r program b ret recv out pc s f
  | yes {b ret recv out pc s f t p x y} :
      step b pc s f.buf = some (t, .choice p x y) → p →
      Drive k r program b ret recv out x t f → Drive k r program b ret recv out pc s f
  | no {b ret recv out pc s f t p x y} :
      step b pc s f.buf = some (t, .choice p x y) → ¬p →
      Drive k r program b ret recv out y t f → Drive k r program b ret recv out pc s f
  | call {b ret recv out pc s f t fn xs dst next v g} :
      step b pc s f.buf = some (t, .call fn xs dst next) →
      Primitive k r fn xs f v g →
      Drive k r program b ret recv out next (set t dst (some v)) g →
      Drive k r program b ret recv out pc s f
  | enter {b ret recv out pc s f t fn xs dst next child v a g} :
      step b pc s f.buf = some (t, .call fn xs dst next) →
      program.callee fn = some child → Linked b pc child → xs.length = child.arity →
      Drive k r program child v a g 0 (init xs) f →
      Drive k r program b ret recv out next (set (writeBack t xs a) dst (some v)) g →
      Drive k r program b ret recv out pc s f
  | descend {b ret recv out pc s f t xs dst next v a m} :
      step b pc s f.buf = some (t, .call .helper xs dst next) →
      Linked b pc program.helper → xs.length = program.helper.arity →
      Drive k r program program.helper v a (closed m) 0 (init xs) (closed f.mem) →
      Drive k r program b ret recv out next (set (writeBack t xs a) dst (some v))
        { f with mem := m } →
      Drive k r program b ret recv out pc s f
  | more {b ret recv out pc s f t slot i n dst next} :
      step b pc s f.buf = some (t, .call .next [.alias slot (range i n)] dst next) →
      i < n → n < 2^64 →
      Drive k r program b ret recv out next
        (set (set t slot (some (range (i + 1) n))) dst (some (present (.num i)))) f →
      Drive k r program b ret recv out pc s f
  | stop {b ret recv out pc s f t slot i n dst next} :
      step b pc s f.buf = some (t, .call .next [.alias slot (range i n)] dst next) →
      n ≤ i → Drive k r program b ret recv out next (set t dst (some absent)) f →
      Drive k r program b ret recv out pc s f
  | drop {b ret recv out pc s f t x next g} :
      step b pc s f.buf = some (t, .drop x next) → Drop x f g →
      Drive k r program b ret recv out next t g → Drive k r program b ret recv out pc s f
  | done {b ret recv pc s f t} :
      step b pc s f.buf = some (t, .done ret recv) → Drive k r program b ret recv f pc s f

abbrev Run (k : Kind) (r : Plan) := Drive k r (source k)

def Executes (k : Kind) (r : Plan) (b : Instance) (xs : List Data)
    (before : Memory) (ret recv : Data) (after : Memory) : Prop :=
  xs.length = b.arity ∧
  Run k r b ret recv (closed after) 0 (init xs) (closed before)

end Reloc

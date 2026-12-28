-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchSpec

namespace Dispatch
open Trusted.MirAst

-- A comparison of the value computations and exits in each block.
-- Profile v2 can carry an Option or tuple where Tree Borrows carries
-- the corresponding explicit enum or struct layout. Do not identify
-- their memory representations or assume the aliasing checks coincide.
structure Projection where
  name : String
  arity : Nat
  external : Bool
  blocks : List (Regs → Block)

def observe (b : Body) : Projection :=
  ⟨b.identity, b.argumentCount, b.isExternal, b.basicBlocks.map fun bb s => do
    finish (← statements s bb.statements) bb.terminator⟩

def Agree (xs ys : List Body) :=
  xs.length = ys.length ∧
  ∀ (i : Nat) b d, xs[i]? = some b → ys[i]? = some d →
    b.identity = d.identity ∧ b.argumentCount = d.argumentCount ∧
    b.isExternal = d.isExternal ∧
    (∀ pc s, step b pc s = step d pc s) ∧
    ∀ args calls out, Trace b args calls out ↔ Trace d args calls out

-- Compare a reader capture with its copy inside a larger program.
-- Each slot is the new callee index. An omitted body gets the sentinel
-- large.bodies.length, which cannot be a call target in the large
-- program. The caller specifies exactly which indices may be absent.
def sameReaders (slots skip : List Nat) (small large : Program) (start : Nat) :=
  let dest := fun i => if skip.contains i then large.bodies.length
    else slots[i]?.getD large.bodies.length
  let present := (List.range' start 6).filter fun i => !skip.contains i
  present.map (fun i => large.bodies[dest i]?) =
    present.map (fun i => small.bodies[i]?.map (renumber dest))

-- Split the comparisons so replay can reduce each group independently.
def Embedded (slots skip : List Nat) (small large : Program) :=
  let Same := sameReaders slots skip small large
  small.bodies.length = 54 ∧ slots.length = 54 ∧
  Same 0 ∧ Same 6 ∧ Same 12 ∧ Same 18 ∧ Same 24 ∧
  Same 30 ∧ Same 36 ∧ Same 42 ∧ Same 48

end Dispatch

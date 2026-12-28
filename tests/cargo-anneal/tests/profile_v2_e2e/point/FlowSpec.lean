-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchSpec

namespace Point
open Dispatch Trusted.MirAst

-- Keep a fixed set of registers at each loop join. No execution can
-- choose to forget an argument, resolve a comparison, or cut a run
-- short. The masks name exactly the locals used in the loop proofs.
abbrev Mask := Nat → Option (List Nat)

def straight : Mask := fun _ => none

def probeMask : Mask
  | 2 => some [1, 2, 3, 4]
  | _ => none

def readMask : Mask
  | 2 => some [1, 2, 3, 4, 8]
  | 9 => some [21, 16, 1, 2, 3, 4, 8]
  | 12 => some [16, 1, 2, 3, 4, 8]
  | 13 => some [16, 3, 4]
  | 31 => some [0, 4]
  | _ => none

def retain (mask : Mask) (pc : Nat) (s : Regs) :=
  match mask pc with
  | none => s
  | some live => keep s live

-- Nonterminal exits used in the read-only fragment of Dispatch.
inductive Turn (t : Regs) :
    Exit → Nat → Regs → List Event → List Event → Prop where
  | jump {pc es} : Turn t (.jump pc) pc t es es
  | check {p pc es} : p → Turn t (.assert_ p pc) pc t es es
  | yes {p x y es} : p → Turn t (.choice p x y) x t es es
  | no {p x y es} : ¬p → Turn t (.choice p x y) y t es es
  | call {id args dst pc v es} : Turn t (.invoke id args dst pc) pc
      (put t dst (some v)) (.call id args v :: es) es
  | mapped {id f a dst pc v es} : Turn t (.map id f a dst pc) pc
      (put t dst (some (.tagged 1 [v]))) (.call id [f, a] v :: es) es
  | more {lo hi it dst pc es} : lo < hi →
      Turn t (.range lo hi it dst pc) pc (advance t it dst lo hi) es es

inductive Flow (b : Body) (mask : Mask) (out : Data) :
    Nat → Regs → List Event → Prop where
  | tick {pc s t exit next u es rest} :
      step b pc s = some (t, exit) →
      Turn t exit next u es rest →
      Flow b mask out next (retain mask next u) rest →
      Flow b mask out pc s es
  | done {pc s t v} :
      step b pc s = some (t, .done v) → v = out → Flow b mask out pc s []

abbrev Route (b : Body) (mask : Mask) (args : List Data)
    (es : List Event) (out : Data) :=
  Flow b mask out 0 (init args) es

-- A callee sees only its own inputs. In particular it is never given
-- a logical tree, an insertion index, or the result of abstract lookup.
abbrev Answers := Nat → List Data → Data → Prop

inductive Allowed (ask : Answers) : List Event → Prop where
  | nil : Allowed ask []
  | cons {id args v rest} : ask id args v → Allowed ask rest →
      Allowed ask (.call id args v :: rest)

def Full (ask : Answers) (b : Body) (mask : Mask) (args : List Data) (out : Data) :=
  ∃ es, Route b mask args es out ∧ Allowed ask es

-- Install the actual body at its capture slot. Its callees belong to
-- the previous layer of the acyclic call graph.
def install (id : Nat) (b : Body) (mask : Mask) (inner other : Answers) : Answers :=
  fun slot => if slot = id then Full inner b mask else other slot

def Functional (ask : Answers) :=
  ∀ id args a b, ask id args a → ask id args b → a = b

end Point

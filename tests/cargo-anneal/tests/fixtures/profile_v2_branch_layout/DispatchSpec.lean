-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchBlockSpec

namespace Dispatch
open Trusted.MirAst

-- Omitted locals cannot be used until assigned. Trimming at a loop
-- back edge makes the invariant independent of dead temporaries.
def empty : Regs := fun _ => none

def keep (s : Regs) : List Nat → Regs
  | [] => empty
  | i :: rest => put (keep s rest) i (s i)

def init (args : List Data) : Regs
  | 0 => none
  | i + 1 => args[i]?

def advance (s : Regs) (it dst lo hi : Nat) :=
  put (put s it (some (.range (lo + 1) hi))) dst (some (.tagged 1 [.word lo]))

def width := Data.column
def unit := Data.fields []

def pack : List (Nat × Data) → Regs
  | [] => empty
  | (i, v) :: vs => put (pack vs) i (some v)

inductive Path (b : Body) (post : Data → Prop)
    (stopAt : Nat → Regs → Prop) : Nat → Regs → List Event → Prop where
  | jump {pc s t next es} :
    step b pc s = some (t, .jump next) →
    Path b post stopAt next t es → Path b post stopAt pc s es
  | check {pc s t p next es} :
    step b pc s = some (t, .assert_ p next) → p →
    Path b post stopAt next t es → Path b post stopAt pc s es
  | yes {pc s t p x y es} :
    step b pc s = some (t, .choice p x y) → p →
    Path b post stopAt x t es → Path b post stopAt pc s es
  | no {pc s t p x y es} :
    step b pc s = some (t, .choice p x y) → ¬p →
    Path b post stopAt y t es → Path b post stopAt pc s es
  | call {pc s t id vs dst next v es} :
    step b pc s = some (t, .invoke id vs dst next) →
    Path b post stopAt next (put t dst (some v)) es →
    Path b post stopAt pc s (.call id vs v :: es)
  | copy {pc s t dst lo hi src ret next es} :
    step b pc s = some (t, .copy dst lo hi src ret next) →
    lo ≤ hi ∧ hi ≤ dst.length ∧ src.length = hi - lo →
    Path b post stopAt next (put t ret (some unit)) es →
    Path b post stopAt pc s (.copy dst lo hi src :: es)
  | cursors {pc s t id page x y src dst span ret next u v es} :
    step b pc s = some (t, .cursors id page x y src dst span ret next) →
    Path b post stopAt next (put (put (put t x (some (.word u))) y
      (some (.word v))) ret (some unit)) es →
    Path b post stopAt pc s (.cursors id page src dst span u v :: es)
  | mapped {pc s t id f arg dst next v es} :
    step b pc s = some (t, .map id f arg dst next) →
    Path b post stopAt next (put t dst (some (.tagged 1 [v]))) es →
    Path b post stopAt pc s (.call id [f, arg] v :: es)
  | sum {pc s t id vs dst next total es} :
    step b pc s = some (t, .sum id vs dst next) →
    Path b post stopAt next (put t dst (some (.word total))) es →
    Path b post stopAt pc s (.sum id vs total :: es)
  | index {pc s t xs i dst next v es} :
    step b pc s = some (t, .index xs i dst next) →
    xs[i]? = some v →
    Path b post stopAt next (put t dst (some v)) es → Path b post stopAt pc s es
  | last {pc s t xs dst next v es} :
    step b pc s = some (t, .last xs dst next) →
    xs.getLast? = some v →
    Path b post stopAt next (put t dst (some (.tagged 1 [v]))) es →
    Path b post stopAt pc s es
  | windows {pc s t id xs dst next ok es} :
    step b pc s = some (t, .windowsAll id xs dst next) →
    Path b post stopAt next (put t dst (some (.word (if ok then 1 else 0)))) es →
    Path b post stopAt pc s (.windowsAll id xs ok :: es)
  | more {pc s t lo hi it dst next es} :
    step b pc s = some (t, .range lo hi it dst next) → lo < hi →
    Path b post stopAt next (advance t it dst lo hi) es → Path b post stopAt pc s es
  | stop {pc s t lo hi it dst next es} :
    step b pc s = some (t, .range lo hi it dst next) → hi ≤ lo →
    Path b post stopAt next (put t dst (some (.tagged 0 []))) es → Path b post stopAt pc s es
  | trim {pc s es} (live : List Nat) :
    Path b post stopAt pc (keep s live) es → Path b post stopAt pc s es
  | done {pc s t v} :
    step b pc s = some (t, .done v) → post v → Path b post stopAt pc s []
  | cut {pc s} : stopAt pc s → Path b post stopAt pc s []

  -- Check the comparison at the call that consumes it. The projected
  -- call supplies the same prefix and the numeric encoding of the
  -- final argument. No register can be overwritten by a choice of
  -- when to convert the test.
  | compared {pc s t id dst next w es p} (leading : List Data) (v : Bool) :
    step b pc s = some (t, .invoke id (leading ++ [.test p]) dst next) →
    (p ↔ v = true) →
    Path b post stopAt next (put t dst (some w)) es →
    Path b post stopAt pc s
      (.call id (leading ++ [.word (if v then 1 else 0)]) w :: es)

abbrev Run (b : Body) (out : Data) :=
  Path b (fun v => v = out) (fun _ _ => False)

-- Pause immediately before statement pos. Check every scalar and
-- reference argument that the separately proved suffix reads.
def Saved (b : Body) (target pos : Nat) (inputs : List (Nat × Data))
    (pc : Nat) (s : Regs) :=
  pc = target ∧ ∃ block t, b.basicBlocks[pc]? = some block ∧
    statements s (block.statements.take pos) = some t ∧
    keep t (inputs.map Prod.fst) = pack inputs

abbrev Before (b : Body) (target pos : Nat) (inputs : List (Nat × Data)) :=
  Path b (fun _ => False) (Saved b target pos inputs)

def Trace (b : Body) (args : List Data) (calls : List Event) (out : Data) :=
  Run b out 0 (init args) calls

-- Check shared reader and update bodies across independently numbered
-- captures. Renumber only the direct callees. All other fields, including
-- identities, argument types and blocks, must agree exactly.
def relocate (f : DefId → DefId) (t : TerminatorKind) : TerminatorKind :=
  match t with
  | .call i a d n u => .call (f i) a d n u
  | .callVia v i a d n u => .callVia v (f i) a d n u
  | other => other

def renumber (f : DefId → DefId) (b : Body) : Body :=
  { b with basicBlocks :=
    b.basicBlocks.map fun bb => { bb with terminator := relocate f bb.terminator } }

end Dispatch

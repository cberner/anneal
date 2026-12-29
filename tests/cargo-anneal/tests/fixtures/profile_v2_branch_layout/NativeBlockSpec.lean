-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeReleaseSpec

namespace Native
open Trusted.MirAst

inductive Exit (α : Type) where
  | jump (pc : Nat)
  | switch (x : Arg) (arms : List (Nat × Nat)) (fallback : Nat)
  | check (x : Arg) (expected : Bool) (pc : Nat)
  | call (site : α) (args : List Arg) (dst pc : Nat)
  | release (plan : Glue)
  | done
  | aborted
  | dead

abbrev Block (α : Type) := Code × Exit α

structure Sites (α : Type) where
  direct : Nat → Option α
  via : CallVia → Nat → Option α
  core : CoreCallOp → Option α
  release : Nat → Bool
  unpackArgs : Nat → Bool

structure Frame (α : Type) where
  sites : Sites α
  blocks : List BasicBlock
  original : Nat
  limit : Nat
  -- An inert formatting tail behind an unconditional panic, if present.
  erased : Option Nat

def Frame.dropPlan {α : Type} (f : Frame α) (xs : List StatementKind)
    (term : TerminatorKind) : Option (Exit α) := do
  some (.release (← glue f.sites.release f.blocks f.original f.limit 16 [] xs term))

-- Ordinary calls, branches and returns have no private instructions.
-- Only the release and adapter cases consume extra assignments.
def Frame.finish {α : Type} (f : Frame α) (pc : Nat) :
    List StatementKind → TerminatorKind → Option (Exit α)
  | [], .return_ => some .done
  | [], .unreachable => some .dead
  | [], .goto next => some (.jump next)
  | [], .drop p next .unreachable => do some (.release (.raw (← address p) next))
  | [], .assert x ok _ next .unreachable => do some (.check (← arg x) ok next)
  | xs, .switchInt x arms => do
    if let .copy ⟨i, []⟩ := x then
      if f.limit ≤ i then return ← f.dropPlan xs (.switchInt x arms)
    if !xs.isEmpty then none else
      some (.switch (← arg x) (arms.branches.map fun a => (a.1.toNat, a.2)) arms.otherwise)
  | _, .coreCall .panicAbort _ _ none .unreachable => some .aborted
  | _, .unsupported => if f.erased = some pc then some .aborted else none
  | [], .coreCall op args ⟨dst, []⟩ (some next) .unreachable => do
    some (.call (← f.sites.core op) (← collect arg args) dst next)
  | xs, .call id args ⟨dst, []⟩ (some next) .unreachable => do
    if f.sites.release id then
      f.dropPlan xs (.call id args ⟨dst, []⟩ (some next) .unreachable)
    else
      let inputs ← if f.sites.unpackArgs id then unpack f.limit xs args
                   else if xs.isEmpty then collect arg args else none
      some (.call (← f.sites.direct id) inputs dst next)
  | [], .callVia via id args ⟨dst, []⟩ (some next) .unreachable => do
    some (.call (← f.sites.via via id) (← collect arg args) dst next)
  | _, _ => none

def Frame.decode {α : Type} (f : Frame α) (pc : Nat)
    (xs : List StatementKind) (term : TerminatorKind) :
    Option (List StatementKind × Exit α) := do
  let (code, extra) := splitCode f.limit xs
  return (code, ← f.finish pc extra term)

def Frame.block {α : Type} (f : Frame α) (pc : Nat)
    (b : BasicBlock) : Option (Block α) := do
  if b.cleanup then none else
  let (xs, exit) ← f.decode pc b.statements b.terminator
  match exit with
  | .aborted => some ([], exit)
  | _ => some (← code f.limit xs, exit)

-- Return each comparison separately. This lets the kernel reduce one
-- block at a time, even for the long cursor and relocation loops.
def Frame.read {α : Type} (f : Frame α) : List (Option (Block α)) :=
  (List.range f.original).map (fun pc => f.blocks[pc]?.bind (f.block pc))

-- Reduce lists of more than 128 local declarations under the default
-- recursion limit.
def countLocals {α : Type} : List α → Nat
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs => 8 + countLocals xs
  | xs => xs.length

-- Preserve the resolved callee of each source call. Comparing the
-- operation alone would lose the key specialization. Generated drop
-- glue has no source call and is checked through the entire drop plan.
def targets (release : Nat → Bool) :
    Nat → Nat → List BasicBlock → List (Nat × Nat)
  | 0, _, _ | _, _, [] => []
  | n + 1, pc, b :: rest =>
    let tail := targets release n (pc + 1) rest
    match b.terminator with
    | .call id _ _ _ _ => if release id then tail else (pc, id) :: tail
    | .callVia _ id _ _ _ _ => (pc, id) :: tail
    | _ => tail

def symbol (pc : Nat) : List (Nat × String) → Option String
  | [] => none
  | (i, name) :: rest =>
    if pc = i then some name
    else symbol pc rest

-- Missing symbols reduce to none on the source side. The native side
-- always requires some name. Unknown body indices fail project.
def named (release : Nat → Bool) (count : Nat) (p : Program)
    (id : Nat) (name : Nat → String) (symbols : List (Nat × String)) :=
  let calls := targets release count 0 ((p.bodies[id]?.map Body.basicBlocks).getD [])
  calls.map (fun e => symbol e.1 symbols) =
    calls.map (fun e => some (name e.2))

def project {α : Type} (sites : Sites α) (erased : Option Nat)
    (args locals count : Nat) (b : Body) : Option (List (Option (Block α))) :=
  if b.isExternal || !(b.argumentCount == args) || locals > countLocals b.locals then none
  else
    let f : Frame α := ⟨sites, b.basicBlocks, count, locals, erased⟩
    some f.read

end Native

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryWrittenSpec
import EntryHitSpec

namespace Update.Frame
open Spec Dispatch Trusted.MirAst

-- The inputs to a projected continuation consist of primitive
-- service replies and cleanup, in order of use.
-- There is no instruction for choosing the value of a return.
inductive Input where
  | event (e : Event)
  | core (op : CoreCallOp) (args : List Data) (reply : Data)
  | skip (id : Nat) (args : List Data)
  | release (sibling : Data)

inductive Action where
  | advance
  | branch (taken : Bool)
  | supply (input : Input)

def Action.reply : Action → Option Input
  | .supply x => some x
  | _ => none

-- A transition is enabled only if its guard holds. The successor
-- registers are computed from the captured block and the response.
structure Next where
  pc : Nat
  regs : Regs
  guard : Prop

-- A scalar Boolean crosses the call boundary as its integer
-- representation. The callee cannot choose its truth value.
def Supplied (actual observed : List Data) :=
  actual = observed ∨
  ∃ (xs : List Data) (p : Prop) (v : Bool),
    actual = xs ++ [.test p] ∧ observed = xs ++ [.word (if v then 1 else 0)] ∧
      (p ↔ v = true)

def event (e : Event) (s : Regs) : Exit → Option Next
  | .invoke id args dst pc => match e with
    | .call target inputs v =>
      some ⟨pc, put s dst (some v), id = target ∧ Supplied args inputs⟩
    | _ => none
  | .copy dst lo hi src ret pc =>
    some ⟨pc, put s ret (some unit), e = .copy dst lo hi src ∧
      lo ≤ hi ∧ hi ≤ dst.length ∧ src.length = hi - lo⟩
  | .map id f arg dst pc => match e with
    | .call target inputs v =>
      some ⟨pc, put s dst (some (.tagged 1 [v])), id = target ∧ inputs = [f, arg]⟩
    | _ => none
  | .sum id vs dst pc => match e with
    | .sum target items n =>
      some ⟨pc, put s dst (some (.word n)), id = target ∧ vs = items⟩
    | _ => none
  | .windowsAll id xs dst pc => match e with
    | .windowsAll target items ok =>
      some ⟨pc, put s dst (some (.word (if ok then 1 else 0))),
        id = target ∧ xs = items⟩
    | _ => none
  | .cursors id page x y src dst span ret pc => match e with
    | .cursors _ _ _ _ _ u v =>
      some ⟨pc, put (put (put s x (some (.word u))) y (some (.word v)))
        ret (some unit), e = .cursors id page src dst span u v⟩
    | _ => none
  | _ => none

def go (s : Regs) : Exit → Option Next
  | .jump pc => some ⟨pc, s, True⟩
  | .assert_ p pc => some ⟨pc, s, p⟩
  | .index xs i dst pc => do
    let v ← xs[i]?
    some ⟨pc, put s dst (some v), True⟩
  | .last xs dst pc => do
    let v ← xs.getLast?
    some ⟨pc, put s dst (some (.tagged 1 [v])), True⟩
  | .range lo hi it dst pc =>
    if lo < hi then some ⟨pc, advance s it dst lo hi, True⟩
    else some ⟨pc, put s dst (some (.tagged 0 [])), True⟩
  | _ => none

-- An external primitive must not replace an executable block.
-- Check this for the actual operation and call arguments. In
-- particular an ordinary vector push is never a page retirement.
def External (name : CoreCallOp) (args : List Data) :=
  ∀ t ops dst k, operands t ops = some args →
    finish t (.coreCall name ops ⟨dst, []⟩ (some k) .unreachable) = none

def respond (t : Regs) : TerminatorKind → Input → Option Next
  | .coreCall op ops ⟨dst, []⟩ (some k) .unreachable, .core name args v =>
    some ⟨k, put t dst (some v), op = name ∧ operands t ops = some args ∧
      External name args⟩
  | .callVia .boolThen id ops ⟨dst, []⟩ (some k) .unreachable, .skip name args =>
    some ⟨k, put t dst (some TreeFlow.absent), id = name ∧
      operands t ops = some [TreeFlow.boolean false, .fields args]⟩
  | .drop ⟨603, [.field 2 ty]⟩ k .unreachable, .release sibling =>
    some ⟨k, put t 603 none, atPlace t ⟨603, [.field 2 ty]⟩ = some sibling⟩
  | _, _ => none

def resume (b : Body) (pc : Nat) (s : Regs) (a : Input) : Option Next := do
  let block ← b.basicBlocks[pc]?
  let t ← statements s block.statements
  respond t block.terminator a

def next (b : Body) (pc : Nat) (s : Regs) : Action → Option Next
  | .advance => (step b pc s).bind fun q => go q.1 q.2
  | .branch take => do
    let (t, .choice p i j) ← step b pc s | none
    some ⟨if take then i else j, t, if take then p else ¬p⟩
  | .supply (.event e) => (step b pc s).bind fun q => event e q.1 q.2
  | .supply (.core op args v) => resume b pc s (.core op args v)
  | .supply (.skip id args) => resume b pc s (.skip id args)
  | .supply (.release sibling) => resume b pc s (.release sibling)

-- A successful execution must actually return after the last
-- action. It cannot use a callback in place of reading the MIR
-- return register or stop before a destructor.
def Runs (b : Body) (v : Data) : List Action → Nat → Regs → Prop
  | [], pc, s => ∃ t, step b pc s = some (t, .done v)
  | a :: rest, pc, s => ∃ q, next b pc s a = some q ∧ q.guard ∧
    Runs b v rest q.pc q.regs

def Determines (b : Body) (pc : Nat) (s : Regs) (xs : List Input) (v : Data) :=
  ∃ actions, actions.filterMap Action.reply = xs ∧
    ∀ out, Runs b out actions pc s ↔ out = v

end Update.Frame

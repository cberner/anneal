-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MirEval

namespace MVCC.ReplayDevice
open MirView ControllerPath MirEval

-- Execute the concrete device first. A second component follows the
-- symbolic origins. Neither a service event nor its expected result
-- is an input to the device. Reject a discrepancy at the instruction
-- where it occurs, including changes hidden by projection.
-- Keep assignments newest first. A late read of a parameter then
-- searches a list instead of reducing a nested function per write.
abbrev Assignments (α : Type) := List (Nat × α)

def resolve {α : Type} (writes : Assignments α) (initial : Nat → α) (i : Nat) :=
  (writes.lookup i).getD (initial i)

structure Tracked (M : Type) where
  data : M
  writes : Assignments Flow.Value

variable {M S : Type}

def Tracked.env (x : Tracked M) : Flow.Env := resolve x.writes .input

def start (x : M) : Tracked M := ⟨x, []⟩

def holds (e : Flow.Env) (x : Tracked M) := e = x.env

def scalar (d : Device M) (x : Tracked M) (a : MirView.Input) := do
  let n ← d.scalar x.data a
  if Flow.possible (operand x.env a) n then some n else none

def branch (d : Device M) (x : M) : Edge → Option Nat
  | .switch a _ _ => d.scalar x a
  | _ => none

def event (d : Device M) (x : M) : Instruction → Effect
  | .statement s => .change s
  | .edge t => .transfer t (fork t (branch d x t))

def advance (pc : Nat) (writes : Assignments Flow.Value) : Instruction → Assignments Flow.Value
  | .statement (.assign ⟨i, []⟩ expr) => (i, eval (resolve writes .input) expr) :: writes
  | .edge (.call _ _ i _) => (i, .result pc) :: writes
  | _ => writes

def response (pc : Nat) (e : Flow.Env) (v : Effect) (act : Service S) (x : S) :=
  match visible pc e v with
  | none => some x
  | some a => act x a

variable [DecidableEq S]

def lift (d : Device M) (read : M → S) (act : Service S) : Device (Tracked M) :=
  ⟨scalar d, fun pc op ⟨x, writes⟩ => do
    let y ← d.execute pc op x
    if response pc (resolve writes .input) (event d x op) act (read x) = some (read y) then
      some ⟨y, advance pc writes op⟩
    else none⟩

def actual (d : Device M) (read : M → S) (act : Service S)
    (x : M) (vs : List Visit) (y : Tracked M) : TypedPath.Input (Tracked M) :=
  ⟨(lift d read act).machine, holds, start x, vs, y⟩

-- One witnessed execution fixes *every* returning run of the original
-- device, including its trace, branch operands and final memory.
structure Certified (b : Body) (p : Flow.Body) (d : Device M) (read : M → S)
    (act : Service S) (x : M) (vs : List Visit) (y : Tracked M) : Prop where
  raw : Run b d.machine (some 0) x vs y.data
  unique : ∀ ws z, Run b d.machine (some 0) x ws z → ws = vs ∧ z = y.data
  frame : Frame (actual d read act x vs y).op (fun s => read s.data) act
  checked : ∀ t, TypedCalls.Uses b (decisions vs) t →
    TypedPath.Checked b p (actual d read act x vs y) t

def Law :=
  ∀ b name p, Matches b name p →
  ∀ (M S : Type) [DecidableEq S] (d : Device M) (read : M → S) (act : Service S) x n vs y,
    run (lift d read act) b n (some 0) (start x) = some (vs, y) →
      Certified b p d read act x vs y

end MVCC.ReplayDevice

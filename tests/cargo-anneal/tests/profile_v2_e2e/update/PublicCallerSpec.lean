-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicAdapterSpec

namespace Update.Machine.Caller
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public

variable {σ τ : Type}

-- A reply proposes a callee number and a complete successor. It
-- cannot intercept an ordinary instruction, panic or undefined
-- operation. Only an external call at the current program point
-- can use a reply. Its local service contract still governs effects.
abbrev Handler (σ : Type) := σ → Option (Nat × σ)

noncomputable def serve (e : Engine σ) (reply : Handler σ) : Service σ :=
  fun i x y => reply x = some (i, y) ∧ e.tick x = .fault .unsupported

-- Supplementary tests can restrict an external call to a particular
-- caller and operands. The general run uses the full external table.
abbrev Accept := Nat → Nat → List Operand → Place → Nat → Bool

def anyCall : Accept := fun _ _ _ _ _ => true

noncomputable def edge (e : Engine σ) (x y : σ) (id : Nat) (accept : Accept) : Bool :=
  match e.active x, e.active y with
  | some f, some g =>
    match f.sysrootOp?, g.sysrootOp?, activeFrameBody e.program f with
    | none, none, some b =>
      match b.basicBlocks[f.blockIdx]? with
      | some bb =>
        match bb.terminator with
        | .call i ops dst (some pc) .unreachable =>
          match e.program.bodies[i]? with
          | some body =>
            body.isExternal && Nat.beq i id && accept f.defId i ops dst pc &&
              Nat.beq f.stmtIdx bb.statements.length &&
              Nat.beq g.defId f.defId && Nat.beq g.blockIdx pc &&
              Nat.beq g.stmtIdx 0 && Nat.beq (e.depth y) (e.depth x)
          | none => false
        | _ => false
      | none => false
    | _, _, _ => false
  | _, _ => false

-- Fuel includes the return instruction. None makes no claim about
-- whether the machine is stuck, timed out or terminated abnormally.
noncomputable def execute (e : Engine σ) (reply : Handler σ) : Nat → σ → Option Out
  | 0, _ => none
  | n + 1, x =>
    match e.tick x with
    | .done (.returned out) => some out
    | .step y => execute e reply n y
    | .fault .unsupported =>
      match reply x with
      | some (i, y) => if edge e x y i anyCall then execute e reply n y else none
      | none => none
    | _ => none

noncomputable def invoke (e : Engine σ) (reply : Handler σ)
    (input : Query) (fuel : Nat) :=
  match e.boot input with
  | .ok s => execute e reply fuel s
  | .error _ => none

-- Independent of well-formedness or the map contract. In particular
-- an incorrect service target cannot create a second kind of success.
def Replay (e : Engine σ) :=
  ∀ reply x out, let done := Run e (serve e reply) (.done (.returned out)) x
    (∀ n, execute e reply n x = some out → done) ∧
    (done → ∃ n, ∀ k, execute e reply (n+k) x = some out)

-- Use the supplied function at the service boundary. The installed
-- layout reads registers and calls. The adapter reports publications.
-- Entry depth, the initial frame and determinacy are derived.
def Prepared (e : Engine σ) (id : Nat) (m : Call.Method) (b : Direct.Instance)
    (init : Regs) (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (a : Adapter σ τ) (pages : Memory.Pages) (reply : Handler σ) (input : Query) :=
  match e.boot input with
  | .error _ => False
  | .ok s =>
    a.state s = before ∧ m.outer.owner = account m.config slot ∧
    Memory.inputs input m.fixed = some m.args ∧
    (Memory.root e.program id input input.callerMem).map Memory.encode = some m.before ∧
    Started m init b q e (Memory.view e id m.config m.fixed
      { a with service := serve e reply } pages input q.requests) id db s

def Certified (e : Engine σ) (id : Nat) (m : Call.Method) (b : Direct.Instance)
    (init : Regs) (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (post : τ → Result → Prop) :=
  Replay e ∧
  ∀ a pages reply input, Prepared e id m b init db before q a pages reply input →
    ∃ out n, (∀ k, invoke e reply input (n+k) = some out) ∧
      (∀ k v, invoke e reply input k = some v → v = out) ∧
      let held := a.held out.callerMem
      Direct.Run db m.config before q.requests held ∧
      post held (Memory.result pages e.program id input out) ∧
      Memory.Observes e.program id m.fixed pages input (db.read held) out

end Update.Machine.Caller

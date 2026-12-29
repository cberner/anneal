-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineTraceSpec

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow PlanDelete

-- The two captures assign different numbers to the same definitions.
-- Translate just the direct call indices, then use M2's checked MIR
-- decoder. A failed conversion cannot establish a nonempty listing.
def controller (fixed : Bool) (raw : Body) :=
  let ports := if fixed then wordPorts else bytePorts
  Direct.Calls.fromBody (!fixed) (Dispatch.renumber (fun i => port i ports) raw)

variable {σ : Type}

def Matches (e : Engine σ) (fixed : Bool) (id : Nat) (b : Direct.Instance) :=
  ∃ raw, e.program.bodies[id]? = some raw ∧ controller fixed raw = b

-- Track writes through a dereferenced root separately from assignment
-- to a local. This test reads the actual destination in the next state.
def Stored (a : Layout σ) (y : σ) (s : Regs) (p : Direct.Address) (v : Data) :=
  match p.path with
  | [] => a.reg y p.base = some v
  | [.deref] => s p.base = some Public.slot ∧ a.cell y = some v
  | _ => False

inductive Assign (a : Layout σ) (y : σ) (s : Regs) :
    Direct.Statement → Regs → Prop where
  | nop : Assign a y s .nop s
  | mention {p} : Assign a y s (.mention p) s
  | live {i} : Assign a y s (.live i) (Direct.set s i none)
  | dead {i} : Assign a y s (.dead i) (Direct.set s i none)
  | bind {p rhs v t} : Direct.evaluate s rhs = some v →
    Direct.store s p v = some t → Stored a y s p v → Assign a y s (.bind p rhs) t

inductive BodySteps (e : Engine σ) (a : Layout σ) (id pc : Nat) :
    Nat → List Direct.Statement → σ → Regs → σ → Regs → Prop where
  | nil {i x s} : Here e id pc i x → BodySteps e a id pc i [] x s x s
  | cons {i op rest x s y t z u} :
    Here e id pc i x → e.tick x = .step y → Assign a y s op t →
    BodySteps e a id pc (i + 1) rest y t z u →
    BodySteps e a id pc i (op :: rest) x s z u

def Incoming (e : Engine σ) (a : Layout σ) (z : σ) (xs : List Data) :=
  ∃ f b block callee ops dst pc, e.active z = some f ∧
    f.sysrootOp? = none ∧ activeFrameBody e.program f = some b ∧
    b.basicBlocks[f.blockIdx]? = some block ∧
    f.stmtIdx = block.statements.length ∧
    block.terminator = .call callee ops dst (some pc) .unreachable ∧
    a.args z ops = some xs

-- A local record for the instruction after the last statement.
-- Keep only direct callback observations and destructor arguments.
-- The child result, events and final header are outputs of the trace.
-- M2 decodes both a MIR drop and a release service taking a moved
-- place as a drop. Inspect the operand before ownership transfers.
def Dropping (e : Engine σ) (a : Layout σ) (z : σ) (v : Data) :=
  ∃ f b block p next, e.active z = some f ∧ f.sysrootOp? = none ∧
    activeFrameBody e.program f = some b ∧
    b.basicBlocks[f.blockIdx]? = some block ∧
    f.stmtIdx = block.statements.length ∧
    (block.terminator = .drop p next .unreachable ∨
      ∃ id dst, block.terminator =
        .call id [.move p] dst (some next) .unreachable) ∧
    a.args z [.move p] = some [v]

-- Some jumps return a core result into a local before resuming.
def CoreResult (e : Engine σ) (a : Layout σ) (z y : σ) (t : Regs) :=
  ∀ f b block op ops dst pc, e.active z = some f →
    activeFrameBody e.program f = some b →
    b.basicBlocks[f.blockIdx]? = some block →
    block.terminator = .coreCall op ops ⟨dst, []⟩ (some pc) .unreachable →
    a.reg y dst = t dst

inductive Resume (e : Engine σ) (a : Layout σ) (service : Service σ)
    (c : Config) (effect : Option Data) (z : σ) (t : Regs) :
    Direct.Transfer → σ → Nat → Regs → List Event → List Data → List Event → Prop where
  | jump {next y} : e.tick z = .step y → CoreResult e a z y t →
    Resume e a service c effect z t (.jump next) y next t [] [] []
  | check {p next y} : e.tick z = .step y → p →
    Resume e a service c effect z t (.check p next) y next t [] [] []
  | drop {v next y path} : Dropping e a z v →
    Segment e service (e.depth z) z y path →
    Resume e a service c effect z t (.drop v next) y next t [] [v] []
  | call {callee xs dst next y v path} :
    Incoming e a z xs → Segment e service (e.depth z) z y path →
    a.reg y dst = some v →
    Resume e a service c effect z t (.call callee xs dst next) y next
      (Direct.set t dst (some v)) [.call callee xs v] [] []
  | finish {reply n dst next y new path} :
    Incoming e a z [helper c, reply, .word n] →
    Segment e service (e.depth z) z y path →
    a.reg y dst = some (success unit) → a.cell y = some new →
    path.all a.valid = true → effect = some new →
    Finish.Write c reply n (path.flatMap a.write) new →
    Resume e a service c effect z t (.finish [helper c, reply, .word n] dst next)
      y next (Direct.set (Direct.set t 1000 (some new)) dst (some (success unit)))
      [Driver.finish c reply n] [] (path.flatMap a.replay)

inductive Path (e : Engine σ) (a : Layout σ) (service : Service σ)
    (c : Config) (id : Nat) (b : Direct.Instance) (effect : Option Data)
    (resumed : σ) : Nat → σ → Regs → List Event → List Data →
    List Event → Data → Data → Prop where
  | next {pc block x s z t u op y j q es ds log calls drops more v root} :
    b.code[pc]? = some block →
    BodySteps e a id pc 0 block.code x s z t →
    Direct.exit t block.exit = some (u, op) →
    Resume e a service c effect z u op y j q es ds log →
    Path e a service c id b effect resumed j y q calls drops more v root →
    Path e a service c id b effect resumed pc x s (es ++ calls) (ds ++ drops)
      (log ++ more) v root
  | done {pc block x s z t v root} :
    b.code[pc]? = some block →
    BodySteps e a id pc 0 block.code x s z t →
    block.exit = .return_ → t 0 = some v → t 1000 = some root →
    a.reg z 0 = some v → a.cell z = some root →
    e.tick z = .step resumed →
    Path e a service c id b effect resumed pc x s [] [] [] v root

end Update.Machine

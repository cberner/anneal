-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeRun

namespace ControllerPath
open MirView

-- An admitted invocation runs on the caller's concrete state. At each
-- instruction the primitive receives the actual typed operation. The
-- input reader and the primitive have no projected locals or branch
-- vector. The primitive contract covers the Rust effects of that one
-- instruction, including argument passing, drops and returning a value.
inductive Instruction where
  | statement (s : Statement)
  | edge (t : Edge)

structure Machine (Mem : Type) where
  scalar : Mem → Input → Option Nat
  perform : Nat → Instruction → Mem → Mem → Prop

variable {Mem : Type}

inductive Statements (m : Machine Mem) (pc : Nat) : Mem → List Statement → Mem → Prop where
  | nil {x} : Statements m pc x [] x
  | cons {x s y ss z} (first : m.perform pc (.statement s) x y)
      (rest : Statements m pc y ss z) : Statements m pc x (s :: ss) z

-- Branch on the operand in the state *after* the statements, before
-- effects of the terminator. Only normal returns are in scope. Err
-- values return normally. Aborts and failed assertions have no successor.
inductive Successor (m : Machine Mem) (x : Mem) : Edge → Option Nat → Option Nat → Prop where
  | jump {k} : Successor m x (.jump k) none (some k)
  | call {f args dest k} : Successor m x (.call f args dest (some k)) none (some k)
  | drop {p k replace} : Successor m x (.drop p k replace) none (some k)
  | check {a ok k kind args} (read : m.scalar x a = some (if ok then 1 else 0)) :
    Successor m x (.check a ok k kind args) none (some k)
  | branch {a arms other n} (read : m.scalar x a = some n) :
    Successor m x (.switch a arms other) (some n) (some (Flow.select n other arms))
  | done : Successor m x .done none none

structure Visit where
  pc : Nat
  block : Block
  value : Option Nat

-- A return closes the list. A later block, a jump to a missing block,
-- or a cut in the middle of a loop cannot witness execution.
inductive Run (b : Body) (m : Machine Mem) :
    Option Nat → Mem → List Visit → Mem → Prop where
  | endAt {x} : Run b m none x [] x
  | block {pc code value next x y u z rest}
      (atPc : fetch b pc = some code)
      (body : Statements m pc x code.statements y)
      (go : Successor m y code.edge value next)
      (edge : m.perform pc (.edge code.edge) y u)
      (tail : Run b m next u rest z) :
    Run b m (some pc) x (⟨pc, code, value⟩ :: rest) z

-- A switch with only one possible destination still reads its
-- operand in Run. The observer needs no decision for that step.
def fork : Edge → Option Nat → Option Nat
  | .switch _ arms other, v =>
    if arms.all (fun e => e.2 == other) then none else v
  | _, _ => none

def decisions : List Visit → List Nat
  | [] => []
  | v :: vs => (fork v.block.edge v.value).toList ++ decisions vs

abbrev Record := Nat × Effect

def record (pc : Nat) (s : Statement) : Record := (pc, .change s)

def trace : List Visit → List Record
  | [] => []
  | v :: vs => v.block.statements.map (record v.pc) ++
    (v.pc, .transfer v.block.edge (fork v.block.edge v.value)) :: trace vs

def erase : Trail → List Record
  | .start => []
  | .snoc log pc _ event => erase log ++ [(pc, event)]

def bindResult (e : Flow.Env) (pc : Nat) : Edge → Flow.Env
  | .call _ _ dest _ => Flow.put e dest (.result pc)
  | _ => e

-- Relate concrete locals to the symbolic origins used by Frame. The
-- relation need only be preserved by individual primitive operations.
-- In particular a concrete scalar at a literal origin must agree.
structure Models (m : Machine Mem) (holds : Flow.Env → Mem → Prop) : Prop where
  literal : ∀ e x a n k, holds e x → operand e a = .lit k →
    m.scalar x a = some n → k = n
  change : ∀ e pc s x y, holds e x → m.perform pc (.statement s) x y →
    holds (update e s) y
  transfer : ∀ e pc t x y, holds e x → m.perform pc (.edge t) x y →
    holds (bindResult e pc t) y

def action (m : Machine Mem) (holds : Flow.Env → Mem → Prop) : Primitive Mem
  | pc, e, .change s, x, y => holds e x ∧ m.perform pc (.statement s) x y
  | pc, e, .transfer t k, x, y =>
    holds e x ∧ m.perform pc (.edge t) x y ∧
      ∃ value next, Successor m x t value next ∧ fork t value = k

inductive Walk {S : Type} (next : S → S) : S → S → Prop where
  | nil {x} : Walk next x x
  | step {x y} (rest : Walk next (next x) y) : Walk next x y

def projected (p : Flow.Body) : Flow.Step → Flow.Step
  | .next pc e ds log => Flow.step p none pc e ds log
  | s => s

structure Returned (b : Body) (m : Machine Mem) (holds : Flow.Env → Mem → Prop)
    (x : Mem) (vs : List Visit) (y : Mem) (log : Trail) (e : Flow.Env) : Prop where
  native : Walk (advance b none) (entry 0 (decisions vs)) (.returned log e)
  effects : erase log = trace vs
  applied : Applies (action m holds) x log y
  result : holds e y

def Law :=
  ∀ b name p, Matches b name p →
    ∀ (Mem : Type) (m : Machine Mem) holds, Models m holds →
    ∀ x vs y, holds .input x → Run b m (some 0) x vs y →
    ∃ log e, Returned b m holds x vs y log e ∧
      Walk (projected p) (.next 0 .input (decisions vs) id)
        (.done (observe log [.returned (e 0)]) e) ∧
      ∀ (S : Type) (read : Mem → S) (act : Service S), Frame (action m holds) read act →
        fold act (read x) (observe log []) = some (read y)

end ControllerPath

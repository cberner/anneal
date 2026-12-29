-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ObservedCallSpec
import MachineRunSpec

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Dispatch TreeFlow

-- The last successful call returns Result<Option<AccessGuard>>. Only
-- payload decoding depends on the guard layout or on the store.
def answer (guard : Val → Option Data) : Val → Option Data
  | .adtVal 0 (.tuple [.adtVal 0 (.tuple [])]) => some (success absent)
  | .adtVal 0 (.tuple [.adtVal 1 (.tuple [g])]) => do
    some (success (present (← guard g)))
  | _ => none

-- A local ABI contract. Each read sees only the current state.
-- `cell` follows the loan to the transaction's root. The final read
-- uses the returned caller memory, after all stack slots have gone.
structure Layout (σ : Type) where
  reg : σ → Nat → Option Data
  cell : σ → Option Data
  args : σ → List Operand → Option (List Data)
  header : CallerMemory → Option Data
  payload : CallerMemory → Val → Option Data
  -- Two vocabularies for the same finish call. Write stops at the
  -- root store. Replay includes each callback through return.
  -- A failed decode cannot stand for an edge with no callback.
  record : σ × σ → Option (List Event × List Event)

variable {σ : Type}

def Layout.valid (a : Layout σ) (edge : σ × σ) := (a.record edge).isSome

def Layout.write (a : Layout σ) (edge : σ × σ) :=
  ((a.record edge).map Prod.snd).getD []

def Layout.replay (a : Layout σ) (edge : σ × σ) :=
  ((a.record edge).map Prod.fst).getD []

def Layout.returned (a : Layout σ) (out : Out) :=
  answer (a.payload out.callerMem) out.ret

def CodeAt (e : Engine σ) (id : Nat) (b : Body) :=
  ∃ raw, e.program.bodies[id]? = some raw ∧ raw.basicBlocks = b.basicBlocks

-- Ghost registers remember consumed temporaries. The concrete machine
-- must take the step. Every new value is checked at its destination.
-- Storage markers invalidate the saved value, even on slot reuse.
inductive Write (a : Layout σ) (y : σ) (s : Regs) :
    StatementKind → Regs → Prop where
  | nop : Write a y s .nop s
  | mention {p} : Write a y s (.placeMention p) s
  | live {i} : Write a y s (.storageLive i) (Dispatch.put s i none)
  | dead {i} : Write a y s (.storageDead i) (Dispatch.put s i none)
  | assign {i rhs v} : expr s rhs = some v → a.reg y i = some v →
    Write a y s (.assign ⟨i, []⟩ rhs) (Dispatch.put s i (some v))

inductive Prefix (e : Engine σ) (a : Layout σ) (id pc : Nat) :
    Nat → List StatementKind → σ → Regs → σ → Regs → Prop where
  | nil {i x s} : Here e id pc i x → Prefix e a id pc i [] x s x s
  | cons {i op rest x s y t z u} :
    Here e id pc i x → e.tick x = .step y → Write a y s op t →
    Prefix e a id pc (i + 1) rest y t z u →
    Prefix e a id pc i (op :: rest) x s z u

-- Four core operations suffice on successful wrapper paths.
inductive Core : CoreCallOp → List Data → Data → Prop where
  | arc {tag} : Core .arcServiceRef [.fields [tag]] tag
  | array {xs} : Core .arrayAsSlice [.bytes xs] (.bytes xs)
  | slice {xs} : Core .sliceAsRefBytes [.bytes xs] (.bytes xs)
  | branch {ok err v} :
    Core (.tryBranchResult ok err) [.tagged 0 [v]] (.tagged 0 [v])

inductive Jump (a : Layout σ) (y : σ) (s : Regs) :
    TerminatorKind → Nat → Regs → Prop where
  | go {pc} : Jump a y s (.goto pc) pc s
  | switch {op table n} : operand s op = some (.word n) →
    Jump a y s (.switchInt op table) (target table n) s
  | core {op ops args dst pc v} :
    operands s ops = some args → Core op args v → a.reg y dst = some v →
    Jump a y s (.coreCall op ops ⟨dst, []⟩ (some pc) .unreachable) pc
      (Dispatch.put s dst (some v))

end Update.Machine

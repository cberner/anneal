-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutBlockSpec

namespace MutCursor
open Scan (Data Regs outputs observe)

-- Bundle straight-line execution. Exhausting this bound leaves a jump
-- to the unexecuted block. It can neither skip work nor prove termination.
def follow (m : Method) (pc : Nat) (s : Regs) : Nat → Transition
  | 0 => some (s, .jump pc)
  | n + 1 => do
    let (t, exit) ← block m pc s
    match exit with
    | .jump next => follow m next t n
    | other => some (t, other)

def step (m : Method) (pc : Nat) (s : Regs) := follow m pc s 16

structure Target where
  method : Method
  watch : List Nat
  out : Data
  changes : List Data
  rest : List Event

def target (m : Method) (args : List Data) (out : Data) (changes : List Data)
    (rest : List Event) : Target :=
  ⟨m, observe 1 args, out, changes, rest⟩

def entry (m : Method) (args : List Data) := step m 0 (start m args)

-- Runs are finite trees. A call executes the resolved method and
-- resumes with just its remaining events. No rule accepts abort, a
-- missing successor, a false assertion or an unconsumed service.
inductive Reached : Target → Transition → List Event → Prop where
  | jump {g log t pc} :
    Reached g (step g.method pc t) log →
    Reached g (some (t, .jump pc)) log
  | yes {g log t p a b} :
    p → Reached g (step g.method a t) log →
    Reached g (some (t, .choice p a b)) log
  | no {g log t p a b} :
    ¬p → Reached g (step g.method b t) log →
    Reached g (some (t, .choice p a b)) log
  | check {g log t p pc} :
    p → Reached g (step g.method pc t) log →
    Reached g (some (t, .check p pc)) log
  | call {g log t m f out changes mid u} :
    Reached (target m f.args out changes mid) (entry m f.args) log →
    resume t f out changes = some u →
    Reached g (step g.method f.pc u) mid →
    Reached g (some (t, .call m f)) log
  | event {g log t site f out changes u} :
    resume t f out changes = some u →
    Reached g (step g.method f.pc u) log →
    Reached g (some (t, .event site f)) (⟨site, f.args, out, changes⟩ :: log)
  | done {g t} :
    outputs t g.watch = some g.changes →
    Reached g (some (t, .done g.out)) g.rest

def Run (m : Method) (args : List Data) (out : Data) (changes : List Data)
    (log : List Event) :=
  ∀ rest, Reached (target m args out changes rest) (entry m args) (log ++ rest)

def Returns (m : Method) (args : List Data) (out : Data) (changes : List Data)
    (log : List Event) :=
  Run m args out changes log ∧
    ∀ v vs, Run m args v vs log → v = out ∧ vs = changes

end MutCursor

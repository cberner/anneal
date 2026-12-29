-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinishObserveSpec
import ForwardFrameSpec

namespace Update.Machine.Memory
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public

variable {σ τ : Type}

def first (e : Engine σ) (id : Nat) (s : σ) :=
  match e.active s with
  | none => false
  | some f => Nat.beq (e.depth s) 1 && Nat.beq f.defId id &&
    Nat.beq f.blockIdx 0 && Nat.beq f.stmtIdx 0 && f.sysrootOp?.isNone

def last (e : Engine σ) (s : σ) :=
  match e.tick s with
  | .done (.returned out) => some out
  | _ => none

-- Use only the installed engine, caller, table configuration and
-- storage services for the public inputs and outputs. During the
-- call read the table root from the same address in live memory.
-- Decode the old guard at each store, return and pop where it is
-- observed. Use live reads for all other locals and arguments.
-- The adapter supplies the transaction state and service handler.
noncomputable def enter (c : Config) (fixed : Bool) (input : Query) :
    Nat → Option Data
  | 1 => some (account c slot)
  | i + 2 => (inputs input fixed).bind (fun xs => xs[i]?)
  | _ => none

noncomputable def view (e : Engine σ) (id : Nat) (c : Config) (fixed : Bool)
    (a : Adapter σ τ) (pages : Pages) (input : Query)
    (writes : List PageLog.Request) : Adapter σ τ :=
  let readHeader := fun cm => (root e.program id input cm).map encode
  let readGuard := fun cm v => (loan pages cm v).map Loan.data
  { a with
    abi := {
      reg := fun s i =>
        if first e id s then enter c fixed input i
        else match last e s, i with
          | some out, 0 => answer (readGuard out.callerMem) out.ret
          | _, _ => fromLocal e id c fixed input pages writes s i
      args := fromOperands e id c fixed input pages writes
      cell := fun s =>
        if first e id s then readHeader input.callerMem
        else match last e s with
          | some out => readHeader out.callerMem
          | none => readHeader ⟨(e.memory s).allocations⟩
      payload := readGuard
      header := readHeader
      record := Finish.record e id c fixed pages input }
    state := fun s =>
      if first e id s then a.state s
      else match last e s with
        | some out => a.held out.callerMem
        | none => a.state s
    validExit := fun s =>
      if Nat.beq (e.depth s) 1 then
        first e id s = false ∧ ∃ out, e.tick s = .done (.returned out)
      else a.validExit s }

-- No general opening or return rule. Decode the pre-state supplied
-- by the client and require the local rules at actual block entries.
def Start (e : Engine σ) (id : Nat) (m : Call.Method) (b : Direct.Instance)
    (init : Regs) (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (a : Adapter σ τ) (pages : Pages) (input : Query) (s : σ) :=
  e.initial input s ∧ e.depth s = 1 ∧ a.state s = before ∧
    Here e id 0 0 s ∧ m.outer.owner = account m.config slot ∧
    inputs input m.fixed = some m.args ∧
    (root e.program id input input.callerMem).map encode = some m.before ∧
    Determinate e a.service ∧
    Started m init b q e (view e id m.config m.fixed a pages input q.requests) id db s

-- Connect the map postcondition to two reads a caller can perform
-- without any knowledge of the control path or internal registers.
def Observes (p : Program) (id : Nat) (fixed : Bool) (a : Pages)
    (input : Query) (s : Store) (out : Out) :=
  let r := result a p id input out
  (∀ old, r.Reads fixed s old → value a s out = some old) ∧
  (∀ h, r.header = some (encode h) →
    root p id input out.callerMem = some h ∧
    (root p id input out.callerMem).map size = some (size h)) ∧
  Releases a r

def Serves (e : Engine σ) (id : Nat) (m : Call.Method) (b : Direct.Instance)
    (init : Regs) (db : Direct.Backend τ) (before : τ) (q : Schedule)
    (post : τ → Result → Prop) :=
  ∀ a pages input s, Start e id m b init db before q a pages input s →
    (∃ out, Run e a.service (.done (.returned out)) s) ∧
    ∀ out, Run e a.service (.done (.returned out)) s →
      let held := a.held out.callerMem
      Direct.Run db m.config before q.requests held ∧
      post held (result pages e.program id input out) ∧
      Observes e.program id m.fixed pages input (db.read held) out

end Update.Machine.Memory

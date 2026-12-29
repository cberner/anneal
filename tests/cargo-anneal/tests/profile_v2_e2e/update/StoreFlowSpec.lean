-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditAdvanceSpec

namespace Update.Machine.StoreFlow
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog Caller

variable {σ : Type}

-- Register zero holds the result. The root is stored through a
-- reference and is represented by the separate cell numbered 1000.
inductive Field where
  | result
  | root

def index : Field → Nat
  | .result => 0
  | .root => 1000

def observe (a : Layout σ) (x : σ) : Field → Option Data
  | .result => a.reg x 0
  | .root => a.cell x

def target (s : Regs) (p : Direct.Address) : Field → Prop
  | .result => p.path = [] ∧ p.base = 0
  | .root => p.path = [.deref] ∧ s p.base = some Public.slot

-- The projection of a new value comes from the state just after
-- the assignment. Walk both machines from the start of this block
-- to that statement. Compare the read there with the one after the
-- transfer, including any intervening cleanup or callback.
inductive Written (e : Engine σ) (a : Layout σ) (f : Field) (y : σ) (v : Data) :
    List Direct.Statement → σ → Regs → Prop where
  | bind {p rhs tail x s z} : target s p f →
    Direct.evaluate s rhs = some v → e.tick x = .step z →
    observe a z f = some v → observe a y f = observe a z f →
    Written e a f y v (.bind p rhs :: tail) x s
  | more {op tail x s z t} : e.tick x = .step z →
    Direct.instructions s [op] = some t →
    Written e a f y v tail z t → Written e a f y v (op :: tail) x s

-- If the value did not change, compare the transfer endpoints.
-- An uninitialized result carries no value to the following block.
def Origin (e : Engine σ) (a : Layout σ) (b : Direct.Instance)
    (pc : Nat) (x : σ) (s : Regs) (y : σ) (u : Regs) (f : Field) :=
  ∀ v, u (index f) = some v →
    (s (index f) = some v ∧ observe a y f = observe a x f) ∨
    ∃ block, b.code[pc]? = some block ∧ Written e a f y v block.code x s

def Initial (a : Layout σ) (x : σ) (s : Regs) :=
  s 0 = none ∧ a.cell x = s 1000

-- Only the deletion finisher can change the root outside the
-- statements in this frame. Read that write from its own contract.
def Cross (e : Engine σ) (a : Layout σ) (b : Direct.Instance)
    (pc : Nat) (x : σ) (s : Regs) (y : σ) (u : Regs) (op : Direct.Transfer) :=
  Origin e a b pc x s y u .result ∧
    match op with
    | .finish _ dst _ => dst ≠ 1000
    | _ => Origin e a b pc x s y u .root

end Update.Machine.StoreFlow

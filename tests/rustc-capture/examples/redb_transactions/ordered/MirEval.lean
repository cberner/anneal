-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedPath

namespace MVCC.MirEval
open ControllerPath
open MirView (Body Block Edge Statement)

-- A deterministic projection of primitive operations. This machine
-- runs directly on the typed blocks. It receives neither symbolic
-- origins nor a path. Unsupported calls can refuse the operation.
structure Device (M : Type) where
  scalar : M → MirView.Input → Option Nat
  execute : Nat → Instruction → M → Option M

variable {M : Type}

def Device.machine (d : Device M) : Machine M :=
  ⟨d.scalar, fun pc op x y => d.execute pc op x = some y⟩

def next (d : Device M) (x : M) : Edge → Option (Option Nat × Option Nat)
  | .jump pc | .drop _ pc _ | .call _ _ _ (some pc) => some (none, some pc)
  | .done => some (none, none)
  | .check a want pc _ _ => do
    let n ← d.scalar x a
    if n = (if want then 1 else 0) then some (none, some pc) else none
  | .switch a arms other => do
    let n ← d.scalar x a
    some (some n, some (Flow.select n other arms))
  | .call _ _ _ none | .unreachable => none

def statements (d : Device M) (pc : Nat) : M → List Statement → Option M
  | x, [] => some x
  | x, s :: ss => (d.execute pc (.statement s) x).bind fun y => statements d pc y ss

structure Step (M : Type) where
  visit : Visit
  target : Option Nat
  state : M

-- For a small body the pc can reduce to a numeral even when its
-- calculation contains a free variable (e.g. an arbitrary page
-- index). Avoid kernel reduction of division on that open term.
def fetchBlock (b : Body) (pc : Nat) :=
  if pc < 16 then b.blocks[0]?.bind fun group => group[pc]?
  else MirView.fetch b pc

def tick (d : Device M) (b : Body) (pc : Nat) (x : M) : Option (Step M) := do
  let code ← fetchBlock b pc
  let y ← statements d pc x code.statements
  let (value, target) ← next d y code.edge
  let z ← d.execute pc (.edge code.edge) y
  some ⟨⟨pc, code, value⟩, target, z⟩

abbrev Result (M : Type) := List Visit × M

def run (d : Device M) (b : Body) : Nat → Option Nat → M → Option (Result M)
  | _, none, x => some ([], x)
  | 0, some _, _ => none
  | n + 1, some pc, x => do
    let t ← tick d b pc x
    let (vs, y) ← run d b n t.target t.state
    some (t.visit :: vs, y)

-- Fuel is only a bound for computing witnesses. An admitted return
-- can be recovered at any bound covering its actual block count.
def Law :=
  ∀ (M : Type) (d : Device M), TypedPath.Deterministic d.machine ∧
    ∀ b n pc x vs y, run d b n pc x = some (vs, y) ↔
      Run b d.machine pc x vs y ∧ vs.length ≤ n

end MVCC.MirEval

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchDataSpec

namespace Dispatch
open Trusted.MirAst

-- Each event records a direct call or a sum through a known closure.
-- The caller proof fixes both the arguments and the return value at
-- every occurrence. Separate the event from evidence for its callee.
inductive Event where
  | call (id : Nat) (inputs : List Data) (result : Data)
  | sum (id : Nat) (values : List Data) (total : Nat)

inductive Exit where
  | jump (pc : Nat)
  | assert_ (p : Prop) (pc : Nat)
  | choice (p : Prop) (yes no : Nat)
  | invoke (id : Nat) (args : List Data) (dst pc : Nat)
  | index (items : List Data) (i dst pc : Nat)
  | range (start stop it dst pc : Nat)
  | map (id : Nat) (closure value : Data) (dst pc : Nat)
  | sum (id : Nat) (items : List Data) (dst pc : Nat)
  | done (v : Data)

abbrev Block := Option (Regs × Exit)

def result (s : Regs) (dst pc : Nat) (v : Data) : Block :=
  some (put s dst (some v), .jump pc)

def actuals (s : Regs) : List Data → Option (List Data)
  | [] => some []
  | v :: rest => do some ((← read s v) :: (← actuals s rest))

def core (s : Regs) (dst pc : Nat) : CoreCallOp → List Data → Block
  | .intFrom .i32 false .i64 false, [.word n]
  | .intFrom .i16 false .isize false, [.word n] => result s dst pc (.word n)
  | .numSaturatingSub .isize false, [.word a, .word b] =>
    result s dst pc (.word (a - b))
  | .memSizeOf (.int .i128 false), [] => result s dst pc (.word 16)
  | .memSizeOf (.int .i32 false), [] => result s dst pc (.word 4)
  | .optionIsNone _, [.column none] => result s dst pc (.word 1)
  | .optionIsNone _, [.column (some _)] => result s dst pc (.word 0)
  | .optionUnwrap _, [.tagged 1 [v]]
  | .optionFallback false, [.tagged 1 [v], _]
  | .optionFallback true, [.tagged 1 [v]] => result s dst pc v
  | .optionFallback false, [.tagged 0 [], v] => result s dst pc v
  | .intTryFrom .isize false .isize true, [.word n] =>
    let t := put s dst (some (.tagged 0 [.signed (Int.ofNat n)]))
    some (t, .assert_ (n < 2 ^ 63) pc)
  | .resultUnwrap _ _, [.tagged 0 [v]] => result s dst pc v
  | .vecWithCapacity (.int .i8 false), [.word n] =>
    result s dst pc (.emptyVec n)
  | .vecResize, [.alias i, .word n, .word fill] => do
    let .emptyVec cap ← s i | none
    let t := put s i (some (.filled n fill))
    some (put t dst (some (.fields [])), .assert_ (n ≤ cap) pc)
  | .vecDerefMut, [.page xs] => result s dst pc (.page xs)
  | .vecDerefMut, [.filled n fill] => result s dst pc (.filled n fill)
  | .sliceLen, [.vector vs]
  | .vecLen, [.vector vs] => result s dst pc (.word vs.length)
  | .vecIndex, [.vector vs, .word i] => some (s, .index vs i dst pc)
  | .vecIntoIter, [.vector vs] | .vecDeref, [.vector vs]
  | .sliceIter, [.vector vs] => result s dst pc (.vector vs)
  | .sliceTake, [.vector vs, .word n] =>
    result s dst pc (.vector (vs.take n))
  | .sliceMap, [.vector vs, .fields []] => result s dst pc (.vector vs)
  | .sliceLen, [.page xs]
  | .sliceLen, [.bytes xs] => result s dst pc (.word xs.length)
  | .cowAsBytes, [.bytes xs] | .cowClone, [.bytes xs] =>
    result s dst pc (.bytes xs)
  | .sliceNext, [.alias i]
  | .vecIntoIterNext, [.alias i] => do
    let .vector vs ← s i | none
    match vs with
    | [] => result s dst pc (.tagged 0 [])
    | v :: vs => result (put s i (some (.vector vs))) dst pc (.tagged 1 [v])
  | .rangeIntoIter, [.range lo hi] => result s dst pc (.range lo hi)
  | .rangeNext, [.alias i] => do
    let .range lo hi ← s i | none
    some (s, .range lo hi i dst pc)
  | .tryBranchResult _ _, [.tagged 0 [v]] =>
    result s dst pc (.tagged 0 [v])
  | _, _ => none

def findTarget (n fallback : Nat) : List (BitVec 128 × Nat) → Nat
  | [] => fallback
  | (v, pc) :: rest => if v.toNat = n then pc else findTarget n fallback rest

def target (table : SwitchTargets) (n : Nat) :=
  findTarget n table.otherwise table.branches

def finish (s : Regs) : TerminatorKind → Block
  | .goto pc => some (s, .jump pc)
  | .return_ => do some (s, .done (← s 0))
  | .switchInt o table => do
    match ← operand s o with
    | .word i => some (s, .jump (target table i))
    | .test p => some (s, .choice p (target table 1) (target table 0))
    | _ => none
  | .assert o wanted _ pc .unreachable => do
    let .test p ← operand s o | none
    some (s, .assert_ (if wanted then p else ¬p) pc)
  | .call id ops ⟨dst, []⟩ (some pc) .unreachable => do
    let vs ← actuals s (← operands s ops)
    some (s, .invoke id vs dst pc)
  | .coreCall op ops ⟨dst, []⟩ (some pc) .unreachable => do
    core s dst pc op (← operands s ops)
  | .callVia .optionMap id ops ⟨dst, []⟩ (some pc) .unreachable => do
    let [.tagged 1 [v], f] ← operands s ops | none
    some (s, .map id f v dst pc)
  | .callVia .mappedSum id ops ⟨dst, []⟩ (some pc) .unreachable => do
    let [.vector items] ← operands s ops | none
    some (s, .sum id items dst pc)
  | .drop ⟨i, []⟩ pc .unreachable => some (put s i none, .jump pc)
  | _ => none

def step (b : Body) (pc : Nat) (s : Regs) : Block := do
  let block ← b.basicBlocks[pc]?
  finish (← statements s block.statements) block.terminator

end Dispatch

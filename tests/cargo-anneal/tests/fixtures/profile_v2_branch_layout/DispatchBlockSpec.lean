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

-- Each event records a direct call or a traversal via a known closure.
-- The caller proof fixes both the arguments and the return value at
-- every occurrence. Separate the event from evidence for its callee.
inductive Event where
  | call (id : Nat) (inputs : List Data) (result : Data)
  | copy (dst : Spec.Bytes) (lo hi : Nat) (src : Spec.Bytes)
  | sum (id : Nat) (values : List Data) (total : Nat)
  | windowsAll (id : Nat) (items : List Data) (answer : Bool)
  | cursors (id : Nat) (page : Spec.Bytes) (source dest : Nat) (span : Data)
      (newSource newDest : Nat)

inductive Exit where
  | jump (pc : Nat)
  | assert_ (p : Prop) (pc : Nat)
  | choice (p : Prop) (yes no : Nat)
  | cursors (id : Nat) (page : Spec.Bytes) (x y src dst : Nat)
      (span : Data) (ret pc : Nat)
  | copy (dst : Spec.Bytes) (lo hi : Nat) (src : Spec.Bytes) (ret pc : Nat)
  | invoke (id : Nat) (args : List Data) (dst pc : Nat)
  | index (items : List Data) (i dst pc : Nat)
  | range (start stop it dst pc : Nat)
  | map (id : Nat) (closure value : Data) (dst pc : Nat)
  | sum (id : Nat) (items : List Data) (dst pc : Nat)
  | last (items : List Data) (dst pc : Nat)
  | windowsAll (id : Nat) (items : List Data) (dst pc : Nat)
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
  | .numMidpoint .isize false, [.word a, .word b] =>
    result s dst pc (.word (Nat.div (a + b) 2))
  | .numSaturatingSub .isize false, [.word a, .word b] =>
    result s dst pc (.word (a - b))
  | .memSizeOf (.int .i128 false), [] => result s dst pc (.word 16)
  | .memSizeOf (.int .i64 false), [] => result s dst pc (.word 8)
  | .memSizeOf (.int .i32 false), [] => result s dst pc (.word 4)
  | .optionIsNone _, [.column none]
  | .optionIsNone _, [.tagged 0 []]
  | .optionIsSome _, [.tagged 1 [_]] => result s dst pc (.word 1)
  | .optionIsNone _, [.tagged 1 [_]]
  | .optionIsSome _, [.tagged 0 []] => result s dst pc (.word 0)
  | .optionIsNone _, [.column (some _)] => result s dst pc (.word 0)
  | .optionBorrow .shared _, [.tagged 0 []] =>
    result s dst pc (.tagged 0 [])
  | .optionBorrow .shared _, [.tagged 1 [v]] =>
    result s dst pc (.tagged 1 [v])
  | .optionUnwrap _, [.tagged 1 [v]]
  | .optionFallback false, [.tagged 1 [v], _]
  | .optionFallback true, [.tagged 1 [v]] => result s dst pc v
  | .optionFallback false, [.tagged 0 [], v] => result s dst pc v
  | .intTryFrom .i64 false .i32 false, [.word n] =>
    let t := put s dst (some (.tagged 0 [.word n]))
    some (t, .assert_ (n < 2 ^ 32) pc)
  | .intTryFrom .isize false .i16 false, [.word n] =>
    let v := if n ≤ 65535 then Data.tagged 0 [.word n] else .tagged 1 [.fields []]
    result s dst pc v
  | .resultIsOk (.int .i16 false) _, [.tagged 0 [_]] => result s dst pc (.word 1)
  | .resultIsOk (.int .i16 false) _, [.tagged 1 [_]] => result s dst pc (.word 0)
  | .intTryFrom .isize false .isize true, [.word n] =>
    let t := put s dst (some (.tagged 0 [.signed (Int.ofNat n)]))
    some (t, .assert_ (n < 2 ^ 63) pc)
  | .resultUnwrap _ _, [.tagged 0 [v]] => result s dst pc v
  | .sliceIsEmpty _, [.vector vs] => result s dst pc (.test (vs.length = 0))
  | .sliceWindows, [.vector vs, .word 2] => result s dst pc (.windows vs)
  | .sliceLast _, [.vector vs] => some (s, .last vs dst pc)
  | .rangeLen, [.range lo hi] => result s dst pc (.word (hi - lo))
  | .rangeClone, [.range lo hi] => result s dst pc (.range lo hi)
  | .numCheckedSub .isize false, [.word n, .word k]
  | .numCheckedSub .i64 false, [.word n, .word k] =>
    let t := put s dst (some (.tagged 1 [.word (n - k)]))
    some (t, .assert_ (k ≤ n) pc)
  | .vecNew (.range (.int .isize false)), []
  | .vecNew (.struct_ ..), [] => result s dst pc (.vector [])
  | .vecPush, [.alias i, v] => do
    let (after, room) ← match ← s i with
      | .buffer cap xs => some (.buffer cap (xs ++ [v]), xs.length < cap)
      | .vector xs => some (.vector (xs ++ [v]), xs.length < 2 ^ 63)
      | _ => none
    let t := put s i (some after)
    some (put t dst (some (.fields [])), .assert_ room pc)
  | .vecLen, [.buffer _ xs] => result s dst pc (.word xs.length)
  | .vecIndex, [.buffer _ xs, .word i] => some (s, .index xs i dst pc)
  | .vecDeref, [.buffer _ xs] => result s dst pc (.vector xs)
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
  -- Integer records use the general Vec iterator. Borrowed pairs
  -- keep the private cursor. Both yield the vector in forward order.
  | .iterator .vecIntoIter, [.vector vs]
  | .vecIntoIter, [.vector vs] | .vecDeref, [.vector vs]
  | .sliceIter, [.vector vs] => result s dst pc (.vector vs)
  | .vecDeref, [.bytes bs]
  | .cowIntoOwned, [.tagged 0 [.bytes bs]]
  | .cowIntoOwned, [.bytes bs] => result s dst pc (.bytes bs)
  | .cmpMin .isize false, [.word i, .word j] => result s dst pc (.word (min i j))
  | .cmpMax .isize false, [.word i, .word j] => result s dst pc (.word (max i j))
  | .sliceAsRefBytes, [.bytes bs]
  | .arrayAsSlice, [.bytes bs] => result s dst pc (.bytes bs)
  | .intToLeBytes .i64 false, [.word n] =>
    result s dst pc (.bytes (Spec.little 8 n))
  | .arrayTryFromSlice (.int .i8 false) n, [.bytes bs] =>
    let t := put s dst (some (.tagged 0 [.bytes bs]))
    some (t, .assert_ (bs.length = n) pc)
  | .intFromLeBytes .i16 false, [.bytes bs] =>
    result s dst pc (.word (Spec.readNat 2 bs))
  | .intFromLeBytes .i32 false, [.bytes bs] =>
    result s dst pc (.word (Spec.readNat 4 bs))
  | .intFromLeBytes .i64 false, [.bytes bs] =>
    result s dst pc (.word (Spec.readNat 8 bs))
  -- Follow only the successful get. The caller must prove both bounds
  -- before using the selected offset bytes.
  | .sliceGetRange (.int .i8 false), [.page bs, .range i j] =>
    let bytes := Data.bytes ((bs.drop i).take (j - i))
    let t := put s dst (some (.tagged 1 [bytes]))
    some (t, .assert_ (i ≤ j ∧ j ≤ bs.length) pc)
  | .sliceIndexRange .shared (.int .i8 false), [.page bs, .range i j] =>
    let t := put s dst (some (.bytes ((bs.drop i).take (j - i))))
    some (t, .assert_ (i ≤ j ∧ j ≤ bs.length) pc)
  | .sliceIndexRange .mut (.int .i8 false), [.page bs, .range i j] =>
    let t := put s dst (some (.fields [.page bs, .range i j]))
    some (t, .assert_ (i ≤ j ∧ j ≤ bs.length) pc)
  | .sliceCopyFromSlice (.int .i8 false), [.page bs, .page old] =>
    some (s, .copy bs 0 bs.length old dst pc)
  | .sliceCopyFromSlice (.int .i8 false), [.fields [.page bs, .range i j], .bytes v] =>
    some (s, .copy bs i j v dst pc)
  | .sliceTake, [.vector vs, .word n] =>
    result s dst pc (.vector (vs.take n))
  | .sliceMap, [.vector vs, .fields []] => result s dst pc (.vector vs)
  | .sliceLen, [.page xs]
  | .sliceLen, [.bytes xs] => result s dst pc (.word xs.length)
  | .cowFromSlice, [.bytes xs]
  | .cowAsBytes, [.bytes xs] | .cowClone, [.bytes xs] =>
    result s dst pc (.bytes xs)
  | .sliceNext, [.alias i]
  | .iterator .vecNext, [.alias i]
  | .vecIntoIterNext, [.alias i] => do
    let .vector vs ← s i | none
    match vs with
    | [] => result s dst pc (.tagged 0 [])
    | v :: vs => result (put s i (some (.vector vs))) dst pc (.tagged 1 [v])
  | .rangeIntoIter, [.range lo hi] => result s dst pc (.range lo hi)
  | .rangeNext, [.alias i] => do
    let .range lo hi ← s i | none
    some (s, .range lo hi i dst pc)
  | .tryBranchOption _, [.tagged 1 [v]]
  | .tryBranchResult _ _, [.tagged 0 [v]] =>
    result s dst pc (.tagged 0 [v])
  | .tryBranchResult _ _, [.tagged 1 [e]] =>
    result s dst pc (.tagged 1 [.tagged 1 [e]])
  | .fromResidualResult _ _, [.tagged 1 [e]] =>
    result s dst pc (.tagged 1 [e])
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
    let args ← operands s ops
    match args with
    | [.page page, .alias x, .alias y, span] =>
      let .word src ← s x | none
      let .word dest ← s y | none
      if x = y then none else
        some (s, .cursors id page x y src dest span dst pc)
    | _ => some (s, .invoke id (← actuals s args) dst pc)
  -- Project the element kind before reading the requested capacity.
  -- The two profiles use different layout IDs for a pair of slices.
  | .coreCall (.vecWithCapacity (.struct_ ..)) ops ⟨dst, []⟩ (some pc) .unreachable
  | .coreCall (.vecWithCapacity (.range (.int .isize false))) ops
      ⟨dst, []⟩ (some pc) .unreachable => do
    let [.word n] ← operands s ops | none
    result s dst pc (.buffer n [])
  | .coreCall op ops ⟨dst, []⟩ (some pc) .unreachable => do
    core s dst pc op (← operands s ops)
  | .callVia .optionMap id ops ⟨dst, []⟩ (some pc) .unreachable => do
    match ← operands s ops with
    | [.tagged 0 [], _] => result s dst pc (.tagged 0 [])
    | [.tagged 1 [v], f] => some (s, .map id f v dst pc)
    | _ => none
  | .callVia .windowsAll id ops ⟨dst, []⟩ (some pc) .unreachable => do
    let [.windows vs, .fields []] ← actuals s (← operands s ops) | none
    some (s, .windowsAll id vs dst pc)
  | .callVia .mappedSum id ops ⟨dst, []⟩ (some pc) .unreachable => do
    let [.vector items] ← operands s ops | none
    some (s, .sum id items dst pc)
  | .drop ⟨i, []⟩ pc .unreachable => some (put s i none, .jump pc)
  | _ => none

def step (b : Body) (pc : Nat) (s : Regs) : Block := do
  let block ← b.basicBlocks[pc]?
  finish (← statements s block.statements) block.terminator

end Dispatch

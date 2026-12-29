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

def actuals (s : Regs) : List Data → Option (List Data)
  | [] => some []
  | v :: rest => do some ((← read s v) :: (← actuals s rest))

-- A primitive may read an alias, update its target and store a
-- result. Keep those accesses explicit so that retaining additional
-- dead registers cannot affect a successful step. A missing read
-- has no successor.
inductive Transfer where
  | unhandled
  | stop (e : Exit)
  | need (i : Nat) (next : Data → Transfer)
  | value (x : Operand) (next : Data → Transfer)
  | args (xs : List Operand) (next : List Data → Transfer)
  | resolve (xs : List Data) (next : List Data → Transfer)
  | clear (i : Nat) (next : Transfer)
  | write (i : Nat) (v : Data) (next : Transfer)

def Transfer.run (s : Regs) : Transfer → Block
  | .unhandled => none
  | .stop e => some (s, e)
  | .need i next => do Transfer.run s (next (← s i))
  | .value o next => do Transfer.run s (next (← operand s o))
  | .args os next => do Transfer.run s (next (← operands s os))
  | .resolve xs next => do Transfer.run s (next (← actuals s xs))
  | .clear i more => Transfer.run (put s i none) more
  | .write i v more => Transfer.run (put s i (some v)) more

def storeResult (dst pc : Nat) (v : Data) : Transfer :=
  .write dst v (.stop (.jump pc))

-- Integer records use general Vec iteration in V2. Borrowed pairs
-- keep the private cursor. Both yield the vector in forward order.
def forwardOp : CoreCallOp → CoreCallOp
  | .iterator .vecIntoIter => .vecIntoIter
  | .iterator .vecNext => .vecIntoIterNext
  | op => op

def core (dst pc : Nat) : CoreCallOp → List Data → Transfer
  | .defaultVal .unit, [] => storeResult dst pc (.fields [])
  -- Only the service at ArcInner.data can be borrowed. The table
  -- projection keeps the service identity in this private slot.
  | .arcServiceRef, [.fields [handle]] => storeResult dst pc handle
  | .intFrom .i32 false .i64 false, [.word n]
  | .intFrom .i16 false .isize false, [.word n] => storeResult dst pc (.word n)
  | .numMidpoint .isize false, [.word a, .word b] =>
    storeResult dst pc (.word (Nat.div (a + b) 2))
  | .numSaturatingSub .isize false, [.word a, .word b] =>
    storeResult dst pc (.word (a - b))
  | .memSizeOf (.int .i128 false), [] => storeResult dst pc (.word 16)
  | .memSizeOf (.int .i64 false), [] => storeResult dst pc (.word 8)
  | .memSizeOf (.int .i32 false), [] => storeResult dst pc (.word 4)
  | .optionIsNone _, [.column none]
  | .optionIsNone _, [.tagged 0 []]
  | .optionIsSome _, [.tagged 1 [_]] => storeResult dst pc (.word 1)
  | .optionIsNone _, [.tagged 1 [_]]
  | .optionIsSome _, [.tagged 0 []] => storeResult dst pc (.word 0)
  | .optionIsNone _, [.column (some _)] => storeResult dst pc (.word 0)
  | .optionBorrow .shared _, [.tagged 0 []] =>
    storeResult dst pc (.tagged 0 [])
  | .optionBorrow .shared _, [.tagged 1 [v]] =>
    storeResult dst pc (.tagged 1 [v])
  | .optionUnwrap _, [.tagged 1 [v]]
  | .optionFallback false, [.tagged 1 [v], _]
  | .optionFallback true, [.tagged 1 [v]] => storeResult dst pc v
  | .optionFallback false, [.tagged 0 [], v] => storeResult dst pc v
  | .intTryFrom .i64 false .i32 false, [.word n] =>
    .write dst (.tagged 0 [.word n]) (.stop (.assert_ (n < 2 ^ 32) pc))
  | .intTryFrom .isize false .i16 false, [.word n] =>
    let v := if n ≤ 65535 then Data.tagged 0 [.word n] else .tagged 1 [.fields []]
    storeResult dst pc v
  | .resultIsOk (.int .i16 false) _, [.tagged 0 [_]] => storeResult dst pc (.word 1)
  | .resultIsOk (.int .i16 false) _, [.tagged 1 [_]] => storeResult dst pc (.word 0)
  | .intTryFrom .isize false .isize true, [.word n] =>
    .write dst (.tagged 0 [.signed (Int.ofNat n)]) (.stop (.assert_ (n < 2 ^ 63) pc))
  | .resultUnwrap _ _, [.tagged 0 [v]] => storeResult dst pc v
  | .sliceIsEmpty _, [.vector vs] => storeResult dst pc (.test (vs.length = 0))
  | .sliceWindows, [.vector vs, .word 2] => storeResult dst pc (.windows vs)
  | .sliceLast _, [.vector vs] => .stop (.last vs dst pc)
  | .rangeLen, [.range lo hi] => storeResult dst pc (.word (hi - lo))
  | .rangeClone, [.range lo hi] => storeResult dst pc (.range lo hi)
  | .numCheckedSub .isize false, [.word n, .word k]
  | .numCheckedSub .i64 false, [.word n, .word k] =>
    .write dst (.tagged 1 [.word (n - k)]) (.stop (.assert_ (k ≤ n) pc))
  | .vecNew (.range (.int .isize false)), []
  | .vecNew (.struct_ ..), [] => storeResult dst pc (.vector [])
  | .vecPush, [.alias i, v] => .need i fun
    | .buffer cap xs =>
      .write i (.buffer cap (xs ++ [v])) (.write dst (.fields [])
        (.stop (.assert_ (xs.length < cap) pc)))
    | .vector xs =>
      .write i (.vector (xs ++ [v])) (.write dst (.fields [])
        (.stop (.assert_ (xs.length < 2 ^ 63) pc)))
    | _ => .unhandled
  | .vecLen, [.buffer _ xs] => storeResult dst pc (.word xs.length)
  | .vecIndex, [.buffer _ xs, .word i] => .stop (.index xs i dst pc)
  | .vecDeref, [.buffer _ xs] => storeResult dst pc (.vector xs)
  | .vecWithCapacity (.int .i8 false), [.word n] =>
    storeResult dst pc (.emptyVec n)
  | .vecResize, [.alias i, .word n, .word fill] => .need i fun
    | .emptyVec cap => .write i (.filled n fill) (.write dst (.fields [])
        (.stop (.assert_ (n ≤ cap) pc)))
    | _ => .unhandled
  -- The old-value guard owns its byte vector. Its view borrows the same
  -- image used by EitherPage::memory, including for an empty value.
  | .vecLen, [.page xs] => storeResult dst pc (.word xs.length)
  | .vecDeref, [.page xs]
  | .vecDerefMut, [.page xs] => storeResult dst pc (.page xs)
  | .vecDerefMut, [.filled n fill] => storeResult dst pc (.filled n fill)
  | .sliceLen, [.vector vs]
  | .vecLen, [.vector vs] => storeResult dst pc (.word vs.length)
  | .vecIndex, [.vector vs, .word i] => .stop (.index vs i dst pc)
  | .vecIntoIter, [.vector vs] | .vecDeref, [.vector vs]
  | .sliceIter, [.vector vs] => storeResult dst pc (.vector vs)
  | .vecDeref, [.bytes bs]
  | .cowIntoOwned, [.tagged 0 [.bytes bs]]
  | .cowIntoOwned, [.bytes bs] => storeResult dst pc (.bytes bs)
  | .cmpMin .isize false, [.word i, .word j] => storeResult dst pc (.word (min i j))
  | .cmpMax .isize false, [.word i, .word j] => storeResult dst pc (.word (max i j))
  | .sliceAsRefBytes, [.bytes bs]
  | .arrayAsSlice, [.bytes bs] => storeResult dst pc (.bytes bs)
  | .intToLeBytes .i64 false, [.word n] =>
    storeResult dst pc (.bytes (Spec.little 8 n))
  | .arrayTryFromSlice (.int .i8 false) n, [.bytes bs] =>
    .write dst (.tagged 0 [.bytes bs]) (.stop (.assert_ (bs.length = n) pc))
  | .intFromLeBytes .i16 false, [.bytes bs] =>
    storeResult dst pc (.word (Spec.readNat 2 bs))
  | .intFromLeBytes .i32 false, [.bytes bs] =>
    storeResult dst pc (.word (Spec.readNat 4 bs))
  | .intFromLeBytes .i64 false, [.bytes bs] =>
    storeResult dst pc (.word (Spec.readNat 8 bs))
  -- Follow only the successful get. The caller must prove both bounds
  -- before using the selected offset bytes.
  | .sliceGetRange (.int .i8 false), [.page bs, .range i j] =>
    let bytes := Data.bytes ((bs.drop i).take (j - i))
    .write dst (.tagged 1 [bytes]) (.stop (.assert_ (i ≤ j ∧ j ≤ bs.length) pc))
  | .sliceIndexRange .shared (.int .i8 false), [.page bs, .range i j] =>
    .write dst (.bytes ((bs.drop i).take (j - i))) (.stop (.assert_ (i ≤ j ∧ j ≤ bs.length) pc))
  | .sliceIndexRange .mut (.int .i8 false), [.page bs, .range i j] =>
    .write dst (.fields [.page bs, .range i j]) (.stop (.assert_ (i ≤ j ∧ j ≤ bs.length) pc))
  | .sliceCopyFromSlice (.int .i8 false), [.page bs, .page old] =>
    .stop (.copy bs 0 bs.length old dst pc)
  | .sliceCopyFromSlice (.int .i8 false), [.fields [.page bs, .range i j], .bytes v] =>
    .stop (.copy bs i j v dst pc)
  | .sliceTake, [.vector vs, .word n] =>
    storeResult dst pc (.vector (vs.take n))
  | .sliceMap, [.vector vs, .fields []] => storeResult dst pc (.vector vs)
  | .sliceLen, [.page xs]
  | .sliceLen, [.bytes xs] => storeResult dst pc (.word xs.length)
  | .cowFromSlice, [.bytes xs]
  | .cowAsBytes, [.bytes xs] | .cowClone, [.bytes xs] =>
    storeResult dst pc (.bytes xs)
  | .sliceNext, [.alias i]
  | .vecIntoIterNext, [.alias i] => .need i fun
    | .vector [] => storeResult dst pc (.tagged 0 [])
    | .vector (v :: vs) =>
      .write i (.vector vs) (storeResult dst pc (.tagged 1 [v]))
    | _ => .unhandled
  | .rangeIntoIter, [.range lo hi] => storeResult dst pc (.range lo hi)
  | .rangeNext, [.alias i] => .need i fun
    | .range lo hi => .stop (.range lo hi i dst pc)
    | _ => .unhandled
  | .tryBranchOption _, [.tagged 1 [v]]
  | .tryBranchResult _ _, [.tagged 0 [v]] =>
    storeResult dst pc (.tagged 0 [v])
  | .tryBranchResult _ _, [.tagged 1 [e]] =>
    storeResult dst pc (.tagged 1 [.tagged 1 [e]])
  | .fromResidualResult _ _, [.tagged 1 [e]] =>
    storeResult dst pc (.tagged 1 [e])
  | _, _ => .unhandled

def findTarget (n fallback : Nat) : List (BitVec 128 × Nat) → Nat
  | [] => fallback
  | (v, pc) :: rest => if v.toNat = n then pc else findTarget n fallback rest

def target (table : SwitchTargets) (n : Nat) :=
  findTarget n table.otherwise table.branches

def transfer : TerminatorKind → Transfer
  | .goto pc => .stop (.jump pc)
  | .return_ => .need 0 fun v => .stop (.done v)
  | .switchInt o table => .value o fun
    | .word i => .stop (.jump (target table i))
    | .test p => .stop (.choice p (target table 1) (target table 0))
    | _ => .unhandled
  | .assert o wanted _ pc .unreachable => .value o fun
    | .test p => .stop (.assert_ (if wanted then p else ¬p) pc)
    | _ => .unhandled
  | .call id ops ⟨dst, []⟩ (some pc) .unreachable => .args ops fun
    | [.page page, .alias x, .alias y, span] => .need x fun
      | .word src => .need y fun
        | .word dest =>
          if x = y then .unhandled
          else .stop (.cursors id page x y src dest span dst pc)
        | _ => .unhandled
      | _ => .unhandled
    | vs => .resolve vs fun vs => .stop (.invoke id vs dst pc)
  -- Project the element kind before reading the requested capacity.
  -- The two profiles use different layout IDs for a pair of slices.
  | .coreCall (.vecWithCapacity (.struct_ ..)) ops ⟨dst, []⟩ (some pc) .unreachable
  | .coreCall (.vecWithCapacity (.range (.int .isize false))) ops
      ⟨dst, []⟩ (some pc) .unreachable => .args ops fun
    | [.word n] => storeResult dst pc (.buffer n [])
    | _ => .unhandled
  | .coreCall op ops ⟨dst, []⟩ (some pc) .unreachable =>
    .args ops (core dst pc (forwardOp op))
  | .callVia .optionMapOr id ops ⟨dst, []⟩ (some pc) .unreachable => .args ops fun
    | [.tagged 0 [], d, _] => storeResult dst pc d
    | [.tagged 1 [v], _, f] => .stop (.invoke id [f, v] dst pc)
    | _ => .unhandled
  | .callVia .optionMap id ops ⟨dst, []⟩ (some pc) .unreachable => .args ops fun
    | [.tagged 0 [], _] => storeResult dst pc (.tagged 0 [])
    | [.tagged 1 [v], f] => .stop (.map id f v dst pc)
    | _ => .unhandled
  | .callVia .windowsAll id ops ⟨dst, []⟩ (some pc) .unreachable =>
    .args ops fun vs => .resolve vs fun
      | [.windows xs, .fields []] => .stop (.windowsAll id xs dst pc)
      | _ => .unhandled
  | .callVia .mappedSum id ops ⟨dst, []⟩ (some pc) .unreachable => .args ops fun
    | [.vector items] => .stop (.sum id items dst pc)
    | _ => .unhandled
  | .drop ⟨i, []⟩ pc .unreachable => .clear i (.stop (.jump pc))
  | _ => .unhandled

def finish (s : Regs) (op : TerminatorKind) : Block :=
  (transfer op).run s

def step (b : Body) (pc : Nat) (s : Regs) : Block := do
  let block ← b.basicBlocks[pc]?
  finish (← statements s block.statements) block.terminator

end Dispatch

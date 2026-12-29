-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertionReadSpec

namespace Update.Machine.Memory.Insertion
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow PlanDelete

-- The offsets in the two specializations agree. Read the value
-- under its actual type in the frame that reached this block.
noncomputable def View.worker (x : View) (i : Nat) (v : Val) : Option Data :=
  match i, v with
  | 18, .adtVal 0 (.tuple [h]) | 17, .adtVal 0 (.tuple [h]) =>
    (Removal.pinned x.pages x.cm h).map success
  | 14, _ | 13, _ => x.reply v
  | 36, .bool b => some (boolean b)
  | 40, _ | 115, _ => built v
  | 48, _ | 83, _ => if x.tracker v then some tracking else none
  | 50, _ | 85, _ | 86, _ | 104, _ | 105, _ => column v
  | 45, _ => x.branchBuilderAt 0 0 v
  | 80, _ => x.leafBuilderAt false v
  | 51, .unit | 55, .unit | 58, .unit | 87, .unit => some unit
  | 64, .adtVal 0 (.tuple [h]) | 63, .adtVal 0 (.tuple [h])
  | 93, .adtVal 0 (.tuple [h]) | 92, .adtVal 0 (.tuple [h]) =>
    (x.lease h).map success
  | 71, _ | 108, _ => (Removal.number v).map num
  | 102, .slicePtr p n => (buffer x.cm p n.toNat).map Data.page
  | 100, _ => leaf x.cm v
  | 106, _ | 113, _ => (Removal.index v).map Data.word
  | 110, _ => if x.fresh v then some (guard 0) else none
  | _, _ => none

-- First insertion builds a leaf with a single pair. Observe both
-- borrowed slices in the queue before the build takes ownership.
noncomputable def View.singleton (x : View) (pc : Nat) :
    List (MirTy × Val) → Option (List Data)
  | xs => do
    match pc, xs with
    | 38, [] | 39, [] | 48, [] | 49, [] => some []
    | 40, [(_, a), (_, t), (_, n), (_, k), (_, v)] =>
      if x.r.atField 0 a && x.tracker t then
        some [allocator x.c, tracking, .word (← Removal.index n), ← column k, ← column v]
      else none
    | 41, [b, (_, k), (_, v)] =>
      let start ← x.leafBuilderAt false (← deref x.cm b)
      some [start, ← byteOperand x.cm k, ← byteOperand x.cm v]
    | 42, [(_, b)] => some [← x.leafBuilderAt true b]
    | 50, [(_, .slicePtr p n), (_, k), (_, v)] =>
      some [.page (← buffer x.cm p n.toNat), ← column k, ← column v]
    | 51, [a] => some [← leaf x.cm (← deref x.cm a)]
    | 54, [(_, v), (_, off), (_, len)] =>
      some [← x.lease v, .word (← Removal.index off), .word (← Removal.index len)]
    | _, _ => none

-- The remaining root-building calls follow a split. Check the
-- child and key counts on each use of the builder, including the
-- final move. Require live separator bytes at the drop as well.
noncomputable def View.parent (x : View) (pc : Nat) :
    List (MirTy × Val) → Option (List Data)
  | xs => do
    match pc, xs with
    | 19, [] => some []
    | 20, [(_, a), (_, t), (_, n), (_, k)] =>
      if x.r.atField 0 a && x.tracker t then
        some [allocator x.c, tracking, .word (← Removal.index n), ← column k]
      else none
    | 21, [b, (_, v), (_, .scalar ⟨.i128, false, s⟩)]
    | 23, [b, (_, v), (_, .scalar ⟨.i128, false, s⟩)] =>
      let n := (Nat.beq pc 23).toNat
      let atPush ← x.branchBuilderAt n n (← deref x.cm b)
      some [atPush, num (← Removal.number v), .word s.toNat]
    | 22, [b, k] =>
      some [← x.branchBuilderAt 1 0 (← deref x.cm b), ← Removal.key x.cm (← deref x.cm k)]
    | 24, [(_, b)] => some [← x.branchBuilderAt 2 1 b]
    | 31, [(_, v)] => some [← x.lease v]
    | 32, [(_, k)] => some [← Removal.key x.cm k]
    | _, _ => none

noncomputable def View.args (x : View) (pc : Nat) (xs : List (MirTy × Val)) :
    Option (List Data) := do
  match pc, xs with
  | 1, [(_, a), (_, v), (_, .enumVal _ 0)] =>
    if x.r.atField 0 a then some [allocator x.c, num (← Removal.number v), absent]
    else none
  | 5, [b, (_, h), (_, .scalar ⟨.i128, false, s⟩), (_, k), (_, v), (_, .bool r)] =>
    if x.r.borrow x.cm b then
      some [helper x.c, ← Removal.pinned x.pages x.cm h, .word s.toNat,
        ← byteOperand x.cm k, ← byteOperand x.cm v, boolean r]
    else none
  | 30, [(_, v), (_, .scalar ⟨.i128, false, s⟩), (_, .scalar ⟨.i64, false, n⟩)]
  | 33, [(_, v), (_, .scalar ⟨.i128, false, s⟩), (_, .scalar ⟨.i64, false, n⟩)]
  | 55, [(_, v), (_, .scalar ⟨.i128, false, s⟩), (_, .scalar ⟨.i64, false, n⟩)] =>
    some [num (← Removal.number v), .word s.toNat, .word n.toNat]
  | 65, [a] | 68, [a] | 52, [a] => some [← x.lease (← deref x.cm a)]
  | _, _ => if pc < 38 then x.parent pc xs else x.singleton pc xs

end Update.Machine.Memory.Insertion

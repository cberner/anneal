-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace Splice
open Spec

-- The open range starts immediately after the last emitted range.
-- Splitting before appending keeps an oversized singleton intact.
noncomputable def leaves (c : Config) (pending : List Entry) :
    List Entry → List (List Entry)
  | [] => single pending
  | x :: xs =>
    let more := pending ++ [x]
    if 1 < more.length ∧ (c.pageSize < leafSize c more ∨ 65535 < more.length)
    then pending :: leaves c [x] xs
    else leaves c more xs

-- build_replacement_leaves rebalances just the final two chunks if
-- the last would immediately qualify for merging. It calls build_split
-- unconditionally in that case.
noncomputable def balance (c : Config) :
    List (List Entry) → List (List Entry)
  | [a, b] =>
    if leafSize c b < Nat.div c.pageSize 3 then
      let xs := a ++ b
      let cut := clamp xs.length (division (Nat.div (payload xs) 2) xs)
      [xs.take cut, xs.drop cut]
    else [a, b]
  | a :: b :: d :: rest => a :: balance c (b :: d :: rest)
  | xs => xs

def LeafLaw : Prop :=
  ∀ c xs, let greedy := leaves c [] xs
    let plan := balance c greedy
    (∀ ys, ys ∈ greedy → ys.length = 1 ∨ leafSize c ys ≤ c.pageSize) ∧
    plan.flatten = xs ∧
    ∀ ys, ys ∈ plan → ys ≠ [] ∧ ys.length ≤ 65535

-- Each spliced child carries its separator to the right. The last
-- child's separator is never written on this level, even at a cut.
abbrev Child := Page × Bytes

-- A branch level preserves old checksums. Only its last child may
-- have no known separator. The final key is omitted on every page.
structure Arm where
  p : Page
  sum : BitVec 128
  k : Option Bytes

def Arm.key (a : Arm) := a.k.getD []

noncomputable def branches (c : Config) (pending : List Arm) :
    List Arm → List (List Arm)
  | [] => if pending.isEmpty then [] else [pending]
  | x :: xs =>
    let n := pending.length
    let bytes := (pending.map Arm.key).flatten.length
    if 2 ≤ n ∧ (c.pageSize < branchSize n bytes c.keyWidth.isSome ∨
        65535 < n) then
      pending :: branches c [x] xs
    else branches c (pending ++ [x]) xs

-- build_branch_nodes never leaves a single child alone. A full
-- neighbor gives up its last child instead of taking on another key.
def repairTail : List (List Arm) → List (List Arm)
  | [a, b] =>
    if b.length = 1 then
      if 65535 < a.length then
        [a.take (a.length - 1), a.drop (a.length - 1) ++ b]
      else [a ++ b]
    else [a, b]
  | a :: b :: d :: rest => a :: repairTail (b :: d :: rest)
  | xs => xs

def BranchLaw : Prop :=
  ∀ c (xs : List Arm), 2 ≤ xs.length →
    let plan := repairTail (branches c [] xs)
    plan.flatten = xs ∧
    ∀ ys, ys ∈ plan → 2 ≤ ys.length ∧ ys.length ≤ 65536

end Splice

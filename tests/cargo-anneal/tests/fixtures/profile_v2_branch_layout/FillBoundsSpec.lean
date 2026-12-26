-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SpliceSpec

namespace FillBounds
open Spec Splice

-- Order-zero pages are the target. A successful write must fit its
-- actual allocation, which can be larger. There is no minimum byte
-- count beyond the layout, even for non-root pages.
def LeafCount (xs : List Entry) := xs ≠ [] ∧ xs.length ≤ 65535

def Ordinary (c : Config) (xs : List Entry) :=
  LeafCount xs ∧ (xs.length = 1 ∨ leafSize c xs ≤ c.pageSize)

-- A cut accounts for both headers. The first pair reaching half the
-- payload goes on the left. Only the last pair can force an early stop.
-- Moving the cut to satisfy a count limit saturates that side's peer.
def Cut (c : Config) (xs l r : List Entry) :=
  let half := Nat.div (payload xs) 2
  l ++ r = xs ∧ LeafCount l ∧ LeafCount r ∧
  leafSize c l + leafSize c r = leafSize c xs + 4 ∧
  (half ≤ payload l ∨ r.length = 1 ∨ l.length = 65535) ∧
  (∀ before x, l = before ++ [x] →
    before = [] ∨ payload before < half ∨ r.length = 65535) ∧
  (half ≤ payload l → payload r ≤ payload xs - half)

noncomputable def splitAt (xs : List Entry) :=
  clamp xs.length (division (Nat.div (payload xs) 2) xs)

-- Insertion and sibling absorption split at most once. Rechecking
-- whether the resulting halves fit would give a different policy.
def PairPlan (c : Config) (xs : List Entry) (plan : List (List Entry)) :=
  (xs = [] ∧ plan = []) ∨ (Ordinary c xs ∧ plan = [xs]) ∨
  ∃ l r, plan = [l, r] ∧ Cut c xs l r ∧
    (c.pageSize < leafSize c xs ∨ 65535 < xs.length)

-- A cut is maximal in input order. It must be justified by the very
-- next item, including when a nearly page-sized item strands a small
-- predecessor. Only the last chunk is exempt from this test.
inductive Greedy {α : Type} (fits : List α → Prop)
    (stop : List α → α → Prop) : List (List α) → Prop where
  | done : Greedy fits stop []
  | step {ys rest} (ok : fits ys)
      (full : ∀ x xs, rest.flatten = x :: xs → stop ys x)
      (tail : Greedy fits stop rest) : Greedy fits stop (ys :: rest)

def LeafStop (c : Config) (xs : List Entry) (x : Entry) :=
  xs.length = 65535 ∨ c.pageSize < leafSize c (xs ++ [x])

-- Repack only the last two pages, only on a strict shortfall.
-- Repeating the split until both pages were full enough need not work.
def LeafTail (c : Config) (raw out : List (List Entry)) :=
  (out = raw ∧ ∀ pre a b, raw = pre ++ [a,b] →
    Nat.div c.pageSize 3 ≤ leafSize c b) ∨
  ∃ pre a b l r, raw = pre ++ [a,b] ∧ out = pre ++ [l,r] ∧
    leafSize c b < Nat.div c.pageSize 3 ∧ Cut c (a ++ b) l r

def LeafRun (c : Config) (xs : List Entry) :=
  let raw := leaves c [] xs
  let out := balance c raw
  raw.flatten = xs ∧ Greedy (Ordinary c) (LeafStop c) raw ∧
  LeafTail c raw out ∧ out.flatten = xs ∧
  (∀ ys, ys ∈ out → LeafCount ys) ∧
  (∀ ys, ys ∈ out → c.pageSize < leafSize c ys → 1 < ys.length →
    ∃ pre l r, out = pre ++ [l,r] ∧ (ys = l ∨ ys = r))

-- Charging one more child stores the previous child's key. At a cut
-- that key is promoted instead. Two children are the minimum even if
-- their single separator is already too large.
noncomputable def charge (c : Config) (xs : List Arm) :=
  branchSize xs.length (xs.map Arm.key).flatten.length c.keyWidth.isSome

noncomputable def used (c : Config) (xs : List Arm) :=
  charge c xs.dropLast

def BranchRoom (c : Config) (xs : List Arm) :=
  xs ≠ [] ∧ xs.length ≤ 65536 ∧ (xs.length ≤ 2 ∨ used c xs ≤ c.pageSize)

def BranchStop (c : Config) (xs : List Arm) (_ : Arm) :=
  2 ≤ xs.length ∧ (xs.length = 65536 ∨ c.pageSize < charge c xs)

-- A singleton tail joins its predecessor, even if that exceeds the
-- byte budget. At 65536 children it must borrow one child instead.
def BranchTail (c : Config) (raw out : List (List Arm)) :=
  (out = raw ∧ ∀ ys, ys ∈ out → 2 ≤ ys.length) ∨
  ∃ pre a x, raw = pre ++ [a,[x]] ∧
    ((a.length ≤ 65535 ∧ out = pre ++ [a ++ [x]] ∧
        c.pageSize < used c (a ++ [x])) ∨
      (a.length = 65536 ∧ out = pre ++ [a.dropLast, a.drop 65535 ++ [x]] ∧
        (a.drop 65535 ++ [x]).length = 2))

def BranchRun (c : Config) (xs : List Arm) :=
  let raw := branches c [] xs
  let out := repairTail raw
  raw.flatten = xs ∧ Greedy (BranchRoom c) (BranchStop c) raw ∧
  BranchTail c raw out ∧ out.flatten = xs ∧
  (∀ ys, ys ∈ out → 2 ≤ ys.length ∧ ys.length ≤ 65536) ∧
  (∀ ys, ys ∈ out → c.pageSize < used c ys → 2 < ys.length →
    ∃ pre a x, raw = pre ++ [a,[x]] ∧ out = pre ++ [ys] ∧ ys = a ++ [x])

def Runs : Prop :=
  (∀ c xs, 1 < xs.length → xs.length ≤ 131070 →
    Cut c xs (xs.take (splitAt xs)) (xs.drop (splitAt xs))) ∧
  (∀ c xs, xs.length ≤ 131070 → PairPlan c xs (pack c xs)) ∧
  (∀ c xs, LeafRun c xs) ∧
  ∀ c xs, 2 ≤ xs.length → BranchRun c xs

end FillBounds

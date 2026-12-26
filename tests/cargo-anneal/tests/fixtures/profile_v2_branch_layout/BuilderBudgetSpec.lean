-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafBuildSpec
import BranchBuildSpec

namespace BuilderBudget
open Spec

-- Allocator guarantees about a granted writable slice. The contents
-- are arbitrary. Capacity covers the request sent by the caller.
structure Buffer (c : Config) (p : Page) (old : Bytes) (need : Nat) : Prop where
  valid : p.valid
  base : 0 < c.pageSize
  extent : old.length = c.pageSize * 2 ^ p.order
  slice : old.length < 2 ^ 63
  room : need ≤ old.length

def Width (w : Option Nat) (items : List Bytes) :=
  ∀ x, x ∈ items → ∀ n, w = some n → x.length = n

noncomputable def layout (c : Config) (xs : List Entry) : LeafBuild.Layout :=
  ⟨c, xs.length, (xs.map Prod.fst).flatten.length,
    (xs.map Prod.snd).flatten.length, false⟩

-- These conditions concern input lengths. Use a separate bound on
-- the variable columns since a valid allocation can span 2^32 bytes.
def LeafEnds (c : Config) (xs : List Entry) :=
  (c.keyWidth = none →
    keyStart c xs.length + (xs.map Prod.fst).flatten.length < 4294967296) ∧
  (c.valueWidth = none → leafSize c xs < 4294967296)

def BranchEnds (c : Config) (ks : List Bytes) :=
  c.keyWidth = none → BranchBuild.size c.keyWidth ks < 4294967296

-- Split the original budgets before asking for the two buffers.
-- Only subtractions from the running totals appear in the right request.
def LeafSplit : Prop :=
  ∀ (c : Config) (xs : List Entry), 1 < xs.length → xs.length ≤ 131070 →
    let n := xs.length
    let i := clamp n (division (Nat.div (payload xs) 2) xs)
    let a := xs.take i
    let b := xs.drop i
    let k := (a.map Prod.fst).flatten.length
    let v := (a.map Prod.snd).flatten.length
    let all := (xs.map Prod.fst).flatten.length
    0 < i ∧ i < n ∧ a.length = i ∧ b.length = n - i ∧
      a.length ≤ 65535 ∧ b.length ≤ 65535 ∧
      k ≤ all ∧ k + v ≤ payload xs ∧
      (layout c b).keyBytes = all - k ∧
      leafSize c a = keyStart c i + (k + v) ∧
      leafSize c b = keyStart c (n - i) + (payload xs - k - v) ∧
      a ++ b = xs

-- The split key goes to the parent. Neither child's budget includes it.
def BranchSplit : Prop :=
  ∀ (c : Config) (ps : List Page) (ks : List Bytes),
    ps.length = ks.length + 1 → 3 ≤ ks.length → ks.length ≤ 131071 →
    let n := ks.length
    let i := Nat.div n 2
    let a := ks.take i
    let b := ks.drop (i + 1)
    let left := ps.take (i + 1)
    let right := ps.drop (i + 1)
    let k := a.flatten.length
    let all := ks.flatten.length
    0 < i ∧ i < n ∧ a.length = i ∧ b.length = n - i - 1 ∧
      a.length ≤ 65535 ∧ 0 < b.length ∧ b.length ≤ 65535 ∧
      left.length = a.length + 1 ∧ right.length = b.length + 1 ∧
      left ++ right = ps ∧
      ∃ separator, ks[i]? = some separator ∧ ks = a ++ separator :: b ∧
        k + separator.length ≤ all ∧
        BranchBuild.size c.keyWidth b =
          branchSize (n - i - 1) (all - k - separator.length) c.keyWidth.isSome

end BuilderBudget

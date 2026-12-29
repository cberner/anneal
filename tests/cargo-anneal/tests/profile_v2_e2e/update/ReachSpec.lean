-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateSpec
import TreeEditSpec
import BuilderLimitSpec

namespace Update.Reach
open Spec TreeFlow TreeEdit PageLog BuilderBudget

-- Redb's check_entry_lengths limits both fields and their sum. Keep
-- a log of accepted writes, including keys which have since disappeared
-- from the live tree. Deletion may leave a separator behind.
def Accepted (c : Config) (k v : Bytes) :=
  Grow.Input c k v ∧ v.length ≤ fieldLimit

inductive History (c : Config) (cmp : Compare) :
    List Entry → List Entry → Prop where
  | empty : History c cmp [] []
  | write {log xs k v} (prior : History c cmp log xs) (size : Accepted c k v) :
    History c cmp ((k, v) :: log) (edit cmp k (some v) xs)
  | erase {log xs} (prior : History c cmp log xs) (k : Bytes) :
    History c cmp log (edit cmp k none xs)

-- A copied or promoted key keeps its origin. The separator callback
-- may also shorten an existing key at a legal boundary. This is an
-- explicit provenance condition on stored branches for byte keys.
inductive Origin (c : Config) (pick : Separator) (log : List Entry) :
    Bytes → Prop where
  | key {k v} (used : (k, v) ∈ log) : Origin c pick log k
  | cut {a b} (left : Origin c pick log a) (lt : c.lt a b) :
    Origin c pick log (pick a b)

def Sources (c : Config) (pick : Separator) (log : List Entry)
    (d : Directory) (t : View) :=
  ∀ p, p ∈ t.pages → ∀ ps ks, d p = some (.branch ps ks) →
    ∀ k, k ∈ ks → Origin c pick log k

def Limits (d : Directory) (t : View) :=
  ∀ p, p ∈ t.pages →
    (∀ xs, d p = some (.leaf xs) → Pairs xs) ∧
    ∀ ps ks, d p = some (.branch ps ks) → Keys ks

-- Supply the local builder budgets on any reachable page, including
-- siblings used in a merge. For u64 the page widths alone suffice.
def Law : Prop :=
  (∀ c cmp log s h before k next old db l after,
    History c cmp log (rows before) →
    Change c cmp s h before k next old db l after →
    match next with
    | some v => Accepted c k v → History c cmp ((k, v) :: log) (rows after)
    | none => History c cmp log (rows after)) ∧
  (∀ c d s h t, Starts c d s h t →
    c.keyWidth = some 8 → c.valueWidth = some 8 → Limits d t) ∧
  ∀ c cmp pick log d s h t, Starts c d s h t → Separates c pick →
    History c cmp log t.rows → Sources c pick log d t → Limits d t

end Update.Reach

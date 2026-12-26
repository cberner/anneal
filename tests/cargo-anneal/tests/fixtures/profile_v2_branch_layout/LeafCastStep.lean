-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafCastPlan
import LeafCastAbort

namespace LeafCast
open Trusted.MirSemantics Spec LeafBuild BuilderBudget LeafPlan LeafContext
open LeafExec (Encoded)
open LeafInput (inputs memory)

-- Advance the cursors by the actual lengths. In particular, reserve all
-- key bytes before the first value, even for an empty value.
noncomputable def keyPos (l : Layout) (done : List Entry) :=
  l.keys.base + (done.map Prod.fst).flatten.length

noncomputable def valuePos (l : Layout) (done : List Entry) :=
  l.values.base + (done.map Prod.snd).flatten.length

structure Succeeded (l : Layout) (old : Bytes) (done : List Entry)
    (s : LeafBuild.State) (bs : List AllocByte) (a : Entry) : Prop where
  key : l.config.keyWidth = none →
    Narrow.keyEnd.Exact (keyPos l done + a.1.length)
  value : l.config.valueWidth = none →
    Narrow.valueEnd.Exact (valuePos l done + a.2.length)
  next : Prefix l old (done ++ [a]) (l.append s a)
  call :
    let state := l.append s a
    ∃ out, Encoded l state out ∧ LeafExec.Returns 1
      "rust-path-v1::tree_store::btree_base::RawLeafBuilder::<'a>::append"
      (LeafInput.append s.page bs a) (memory state.page out (inputs a))

-- A value failure requires a successful key conversion when that site
-- is active. At either failure the builder still has its old counter.
inductive Failed (l : Layout) (done : List Entry) (s : LeafBuild.State)
    (bs : List AllocByte) (a : Entry) : Prop where
  | key (var : l.config.keyWidth = none)
      (large : 4294967296 ≤ keyPos l done + a.1.length)
      (panic : Narrow.keyEnd.Panics (keyPos l done + a.1.length))
      (abort : Aborts (LeafInput.append s.page bs a)
        (memory s.page bs (inputs a)))
  | value (checked : l.config.keyWidth = none →
        Narrow.keyEnd.Exact (keyPos l done + a.1.length))
      (var : l.config.valueWidth = none)
      (large : 4294967296 ≤ valuePos l done + a.2.length)
      (panic : Narrow.valueEnd.Panics (valuePos l done + a.2.length))
      (abort : Aborts (LeafInput.append s.page bs a)
        (memory (l.keys.emit s.page s.written (keyPos l done) a.1) bs (inputs a)))

variable {c : Config} {old : Bytes} {xs done rest : List Entry}
  {a : Entry} {s : LeafBuild.State}

-- The prefix fixes both actual cursor reads. No condition on the new
-- ends is assumed, even when both conversions would overflow.
theorem append (h : Inputs c old xs) (split : xs = done ++ a :: rest)
    (before : Prefix (layout c xs) old done s) :
    let l := layout c xs
    ∃ bs, Encoded l s bs ∧
      (Succeeded l old done s bs a ∨ Failed l done s bs a) := by
  have le : done.length ≤ xs.length := by
    rw [split, List.length_append]; exact Nat.le_add_right _ _
  let ⟨bs, stored⟩ := materialize h before le
  let l := layout c xs
  let d := data c xs s bs
  let ⟨p, advance⟩ := prepare h split before stored
  have key : keyPos l done = k d :=
    (before.keys.next ((List.length_map _).trans before.count.symm)).symm
  have value : valuePos l done = v d :=
    (before.values.next ((List.length_map _).trans before.count.symm)).symm
  have kc := Narrow.keyEndChecks.2 (k d + a.1.length) (LeafOffset.wide .key p)
  have vc := Narrow.valueEndChecks.2 (v d + a.2.length) (LeafOffset.wide .value p)
  refine ⟨bs, stored.encoded, ?_⟩
  cases Decidable.em (c.keyWidth = none ∧
      4294967296 ≤ k d + a.1.length) with
  | inl bad =>
    right
    exact .key bad.1 (key.symm ▸ bad.2) (key.symm ▸ kc.2.2 bad.2)
      (abortKey p bad.1 bad.2)
  | inr good =>
    have fitK : c.keyWidth = none → k d + a.1.length < 4294967296 :=
      fun var => Nat.lt_of_not_ge (fun big => good ⟨var, big⟩)
    have checked : c.keyWidth = none →
        Narrow.keyEnd.Exact (keyPos l done + a.1.length) := by
      rw [key]
      exact fun var => kc.2.1 (fitK var)
    cases Decidable.em (c.valueWidth = none ∧
        4294967296 ≤ v d + a.2.length) with
    | inl bad =>
      right
      refine .value checked bad.1 (value.symm ▸ bad.2)
        (value.symm ▸ vc.2.2 bad.2) ?_
      rw [key]
      exact abortValue p fitK bad.1 bad.2
    | inr goodV =>
      have fitV : c.valueWidth = none → v d + a.2.length < 4294967296 :=
        fun var => Nat.lt_of_not_ge (fun big => goodV ⟨var, big⟩)
      let ⟨plan, next⟩ := advance fitK fitV
      left
      refine ⟨checked, ?_, next, _, stored.frame (after d a)
        plan.afterLength plan.safe.1, LeafAppend.run plan⟩
      rw [value]
      exact fun var => vc.2.1 (fitV var)

end LeafCast

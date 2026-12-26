-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafAppend
import LeafDrop
import WriteInput

namespace LeafExecProof
open LeafBuild Spec PageInput Write LeafContext LeafPlan

theorem bounds {l : Layout} {old : Bytes} {xs : List Entry}
    (h : Sized l old xs) (small : old.length < 9223372036854775808) :
    fits l.config.keyWidth ∧ fits l.config.valueWidth ∧
      l.keyBytes < 18446744073709551616 := by
  have ready := LeafBuild.start_ok h
  have limit := Nat.lt_trans (Nat.lt_of_le_of_lt ready.capacity small)
    (by decide : 9223372036854775808 < 18446744073709551616)
  have values := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) limit
  have budget : l.keyBytes < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ _) values
  have k := fit_column (fun e => h.nonempty (List.map_eq_nil_iff.mp e))
    h.keyFits (h.keys ▸ budget)
  have w := fit_column (fun e => h.nonempty (List.map_eq_nil_iff.mp e))
    h.valueFits (h.values ▸ Nat.lt_of_le_of_lt (Nat.le_add_left _ _) limit)
  exact ⟨k, w, budget⟩

-- Each call receives the encoding of the current prefix. Re-encoding
-- the result changes just the counter in the builder allocation.
theorem law : LeafExec.Law := by
  intro l old xs h _ small
  let ⟨k, v, budget⟩ := bounds h small
  constructor
  · intro done e rest s split before
    let ⟨ok, next⟩ := append_prefix h split before
    have bound : s.written ≤ l.count := Nat.le_trans (Nat.le_succ _) ok.1
    have short : s.page.length < 2 ^ 63 := before.length.symm ▸ small
    let ⟨bs, encoded, stored⟩ := LeafRecord.materialize l s k v
      h.narrow bound budget short
    let d : Data := ⟨l, s, bs⟩
    have p := Plan.make (d := d) stored before ok
    exact ⟨⟨bs, _, encoded, stored.frame (l.append s e) p.afterLength ok.1,
      LeafAppend.run p⟩, next⟩
  · let state := l.build old xs
    have p := build_prefix h (List.append_nil xs).symm
    have done := LeafBuild.finish h p
    have short : state.page.length < 2 ^ 63 := p.length.symm ▸ small
    let ⟨bs, encoded, stored⟩ := LeafRecord.materialize l state k v
      h.narrow (Nat.le_of_eq done.count) budget short
    let d : Data := ⟨l, state, bs⟩
    have before : l.count - 1 < state.written := by
      rw [done.count]
      exact Nat.sub_lt done.last.1 (by decide)
    have last := LeafEnds.key (d := d) p before stored.bound
    exact ⟨⟨bs, encoded, LeafDrop.run (d := d) stored done.count done.last.1
      last done.last.2⟩, done⟩

end LeafExecProof

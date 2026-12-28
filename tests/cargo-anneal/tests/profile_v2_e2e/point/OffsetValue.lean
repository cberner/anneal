-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OffsetLeaf

namespace Point.Offset
open Spec Fields Dispatch

private theorem valueEnd {c page xs i} (f : LeafFields c page xs)
    (hi : i < xs.length) :
    let n := xs.length
    let a := leafArgs c page n
    let k := valueStart c page n
    let v := boundary page c.valueWidth (valueTable c n) k
    let count := countCall a n
    Trace GetMir.body_28 [a, .word i]
      (if c.valueWidth.isSome then [count, limitCall 30 a (n - 1) k]
       else [count]) (present (.word (v (i + 1)))) := by
  have inside : i < (xs.map Prod.snd).length := by
    rw [List.length_map]
    exact hi
  let n := xs.length
  have more := increment f.header.count.fits hi
  have times := multiply f.header.count.fits (Nat.le_of_lt hi)
  have product := multiply f.header.count.fits (Nat.le_refl n)
  cases c with
  | mk size key value lt =>
    cases value with
    | some w =>
      have ⟨prod, sum⟩ := fixed f.values f.header.length inside
      have pos : 1 ≤ n := f.header.positive
      exact .call rfl (.no rfl (Nat.not_le_of_gt hi) (.jump rfl (
        .check rfl pos (.jump rfl (.jump rfl (.call rfl (.jump rfl (
        .jump rfl (.check rfl more (.check rfl prod (.check rfl sum (
        .jump rfl (.jump rfl (.jump rfl (.done rfl rfl)))))))))))))))
    | none =>
      have h := slot f.values f.header.length inside
      cases key with
      | none =>
        -- The code adds the key table size after the value index.
        change Slot page (4 + 4 * n + 4 * i) at h
        rw [Nat.add_right_comm] at h
        have decode := h.value.trans
          (congrArg (fun pos => readNat 4 (page.drop pos))
            (Nat.add_right_comm 4 (4 * i) (4 * n)))
        have prefixFits := below (Nat.le_add_right _ _) h.start
        exact .call rfl (.no rfl (Nat.not_le_of_gt hi) (.jump rfl (.jump rfl (
          .check rfl times (.check rfl prefixFits (.jump rfl (.jump rfl (
          .jump rfl (.check rfl product (.check rfl h.start (.jump rfl (
          .jump rfl (.check rfl h.stop (.check rfl h.valid (.jump rfl (
          .jump rfl (.check rfl h.four (.jump rfl (.jump rfl (.jump rfl (
          .jump rfl (
          .done rfl
            (congrArg (fun k => present (.word k)) decode)))))))))))))))))))))))
      | some w =>
        exact .call rfl (.no rfl (Nat.not_le_of_gt hi) (.jump rfl (.jump rfl (
          .check rfl times (.check rfl h.start (.jump rfl (.jump rfl (
          .jump rfl (.jump rfl (.check rfl h.stop (.check rfl h.valid (
          .jump rfl (.jump rfl (.check rfl h.four (.jump rfl (.jump rfl (
          .jump rfl (.jump rfl (
          .done rfl
            (congrArg (fun k => present (.word k)) h.value))))))))))))))))))))

theorem leaf {c page xs} (f : LeafFields c page xs) :
    LeafOffsets c page xs.length :=
  ⟨leafBase f, fun i hi =>
    ⟨keyStartAt c page xs.length i, keyEnd f hi, startValue f i, valueEnd f hi⟩⟩

end Point.Offset

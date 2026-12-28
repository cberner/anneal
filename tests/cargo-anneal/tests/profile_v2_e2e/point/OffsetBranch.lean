-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OffsetValue

namespace Point.Offset
open Spec Fields Dispatch

private theorem layoutFits {n : Nat} (small : n < 65536) :
    Fits (24 * (n + 1)) ∧ Fits (branchTable n) := by
  have limit : n + 1 ≤ 65536 := small
  have count : Fits (branchTable n) := Nat.not_le_of_gt
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left
      (Nat.mul_le_mul_left 24 limit) 8) (by decide))
  exact ⟨below (Nat.le_add_left _ _) count, count⟩

private theorem base {c} (r : Snapshot) {used ps ks}
    (f : BranchFields c r.image used ps ks) :
    let n := ks.length
    let a := branchArgs c r.page r.image n
    let layout := branchLayout a n
    Trace GetMir.body_51 [a]
      (if c.keyWidth.isSome then layout else layout ++ [.call 42 [a] (.word n)])
      (.word (branchKeyStart c n)) := by
  have ⟨prod, sum⟩ := layoutFits f.header.count.fits
  have times := multiply f.header.count.fits (Nat.le_refl _)
  have last := startFits f.keys f.header.length
  have stride : Fits (8 + 16) := by decide
  cases c with
  | mk size key value lt =>
    cases key with
    | none =>
      exact .jump rfl (.jump rfl (.call rfl (.jump rfl (.check rfl stride (
        .call rfl (.check rfl prod (.check rfl sum (.jump rfl (.call rfl (
        .check rfl times (.check rfl last (.jump rfl (
        .done rfl rfl)))))))))))))
    | some _ =>
      exact .jump rfl (.jump rfl (.call rfl (.jump rfl (.check rfl stride (
        .call rfl (.check rfl prod (.check rfl sum (.jump rfl (
        .done rfl rfl)))))))))

private theorem keyOffset (c : Config) (r : Snapshot) (n i : Nat) :
    let a := branchArgs c r.page r.image n
    let k := boundary r.image c.keyWidth (branchTable n) (branchKeyStart c n)
    Trace GetMir.body_48 [a, .word i]
      (if i = 0 then [branchBase a (k 0)] else [limitCall 49 a (i - 1) (k i)])
      (.word (k i)) := by
  cases i with
  | zero => exact .yes rfl rfl (.call rfl (.jump rfl (.done rfl rfl)))
  | succ i =>
    exact .no rfl (Nat.succ_ne_zero i)
      (.check rfl (Nat.not_lt_of_le (Nat.succ_pos i))
      (.call rfl (.jump rfl (.jump rfl (.done rfl rfl)))))

private theorem keyLimit {c} (r : Snapshot) {used ps ks i}
    (f : BranchFields c r.image used ps ks) (hi : i < ks.length) :
    let n := ks.length
    let a := branchArgs c r.page r.image n
    let k := boundary r.image c.keyWidth (branchTable n) (branchKeyStart c n)
    Trace GetMir.body_49 [a, .word i]
      (if c.keyWidth.isSome then [branchBase a (k 0)]
       else branchLayout a n ++ [memory r])
      (present (.word (k (i + 1)))) := by
  have more := increment f.header.count.fits hi
  have times := multiply f.header.count.fits (Nat.le_of_lt hi)
  have ⟨prod, sum⟩ := layoutFits f.header.count.fits
  have stride : Fits (8 + 16) := by decide
  cases c with
  | mk size key value lt =>
    cases key with
    | some w =>
      have ⟨offset, stop⟩ := fixed f.keys f.header.length hi
      exact .jump rfl (.call rfl (.check rfl more (.check rfl offset (
        .check rfl stop (.jump rfl (.done rfl rfl))))))
    | none =>
      have h := slot f.keys f.header.length hi
      exact .jump rfl (.call rfl (.jump rfl (.check rfl stride (.call rfl (
        .check rfl prod (.check rfl sum (.jump rfl (.check rfl times (
        .check rfl h.start (.call rfl (.jump rfl (.check rfl h.stop (
        .check rfl h.valid (.jump rfl (.jump rfl (.check rfl h.four (
        .jump rfl (.jump rfl (.jump rfl (
        .done rfl
          (congrArg (fun k => present (.word k)) h.value)))))))))))))))))))))

theorem branch {c} (r : Snapshot) {used ps ks}
    (f : BranchFields c r.image used ps ks) :
    BranchOffsets c r ks.length :=
  ⟨base r f, fun i hi => ⟨keyOffset c r ks.length i, keyLimit r f hi⟩⟩

end Point.Offset

theorem Point.offsets : Point.Offsets :=
  ⟨Point.Offset.widths, fun _ _ _ f => Point.Offset.leaf f,
    fun _ r _ _ _ f => Point.Offset.branch r f⟩

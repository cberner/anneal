-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OffsetBounds

namespace Point.Offset
open Spec Fields Dispatch

theorem leafBase {c page xs} (f : LeafFields c page xs) :
    Trace GetMir.body_31 [leafArgs c page xs.length] []
      (.word (keyStart c xs.length)) := by
  let n := xs.length
  have product := multiply f.header.count.fits (Nat.le_refl n)
  have first : Fits (4 + 4 * n) :=
    Nat.not_le_of_gt (Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4
        (Nat.le_of_lt f.header.count.fits)) 4) (by decide))
  have last := startFits f.keys f.header.length
  cases c with
  | mk size key value lt =>
    cases key <;> cases value
    · exact .jump rfl (.jump rfl (.jump rfl (.check rfl product (
        .check rfl first (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .check rfl product (.check rfl last (.jump rfl (
        .done rfl rfl))))))))))))
    · exact .jump rfl (.jump rfl (.jump rfl (.check rfl product (
        .check rfl first (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .done rfl rfl)))))))))
    · exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .check rfl product (.check rfl first (.jump rfl (.done rfl rfl)))))))))
    · exact .jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .done rfl rfl))))))

theorem keyStartAt (c : Config) (page : Bytes) (n i : Nat) :
    let a := leafArgs c page n
    let k := boundary page c.keyWidth 4 (keyStart c n)
    Trace GetMir.body_41 [a, .word i]
      (if i = 0 then [keyBase a (k 0)] else [limitCall 30 a (i - 1) (k i)])
      (present (.word (k i))) := by
  cases i with
  | zero => exact .yes rfl rfl (.call rfl (.jump rfl (.done rfl rfl)))
  | succ i =>
    exact .no rfl (Nat.succ_ne_zero i)
      (.check rfl (Nat.not_lt_of_le (Nat.succ_pos i))
      (.call rfl (.jump rfl (.done rfl rfl))))

theorem keyEnd {c page xs i} (f : LeafFields c page xs) (hi : i < xs.length) :
    let a := leafArgs c page xs.length
    let k := boundary page c.keyWidth 4 (keyStart c xs.length)
    let count := countCall a xs.length
    Trace GetMir.body_30 [a, .word i]
      (if c.keyWidth.isSome then [count, keyBase a (k 0)] else [count])
      (present (.word (k (i + 1)))) := by
  have inside : i < (xs.map Prod.fst).length := by
    rw [List.length_map]
    exact hi
  have more := increment f.header.count.fits hi
  have times := multiply f.header.count.fits (Nat.le_of_lt hi)
  cases c with
  | mk size key value lt =>
    cases key with
    | some w =>
      have ⟨prod, sum⟩ := fixed f.keys f.header.length inside
      exact .call rfl (.no rfl (Nat.not_le_of_gt hi) (.jump rfl (.call rfl (
        .check rfl more (.check rfl prod (.check rfl sum (.jump rfl (
        .jump rfl (.done rfl rfl)))))))))
    | none =>
      have h := slot f.keys f.header.length inside
      exact .call rfl (.no rfl (Nat.not_le_of_gt hi) (.jump rfl (.jump rfl (
        .check rfl times (.check rfl h.start (.jump rfl (
        .check rfl h.stop (.check rfl h.valid (.jump rfl (.jump rfl (
        .check rfl h.four (.jump rfl (.jump rfl (.jump rfl (.jump rfl (
        .done rfl
          (congrArg (fun k => present (.word k)) h.value)))))))))))))))))

theorem startValue {c page xs} (f : LeafFields c page xs) (i : Nat) :
    let a := leafArgs c page xs.length
    let v := boundary page c.valueWidth (valueTable c xs.length)
      (valueStart c page xs.length)
    Trace GetMir.body_27 [a, .word i]
      (if i = 0 then [countCall a xs.length,
        limitCall 30 a (xs.length - 1) (v 0)]
       else [limitCall 28 a (i - 1) (v i)]) (present (.word (v i))) := by
  cases i with
  | zero =>
    exact .yes rfl rfl (.call rfl
      (.check rfl (Nat.not_lt_of_le f.header.positive)
      (.call rfl (.jump rfl (.done rfl rfl)))))
  | succ i =>
    exact .no rfl (Nat.succ_ne_zero i)
      (.check rfl (Nat.not_lt_of_le (Nat.succ_pos i))
      (.call rfl (.jump rfl (.done rfl rfl))))

end Point.Offset

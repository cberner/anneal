-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableBytesClient
import Decode

namespace MVCC.TableBytes
open Spec

theorem blob (xs : Blob) : decode (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem bytes (xs : Bytes) : encode (decode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem address {p : Page} (ok : p.valid) : atPage (number p) = p := by
  have pos : 0 < 2 ^ p.order := Nat.pow_pos (by decide)
  have room : p.index < 1048576 / 2 ^ p.order :=
    (Nat.le_div_iff_mul_le pos).mpr ok.2.2
  have i : p.index < 1048576 := Nat.lt_of_lt_of_le room (Nat.div_le_self _ _)
  have low : p.index + 1048576 * p.region < 576460752303423488 := by
    have next := Nat.add_lt_add_left i (1048576 * p.region)
    rw [Nat.add_comm _ p.index, ← Nat.mul_succ] at next
    exact Nat.lt_of_lt_of_le next
      (Nat.le_trans (Nat.mul_le_mul_left 1048576 ok.1) (by decide))
  have extend : number p =
      p.index + 1048576 * (p.region + 1048576 * (524288 * p.order)) := by
    rw [number, Nat.mul_add, ← Nat.mul_assoc 1048576 524288,
      ← Nat.mul_assoc, Nat.add_assoc]
  have region := Decode.split (y := 524288 * p.order) ok.1
  have index := Decode.split (y := p.region + 1048576 * (524288 * p.order)) i
  have order : number p / 576460752303423488 = p.order :=
    (Decode.split (y := p.order) low).2
  change Page.mk ((number p / 1048576) % 1048576) (number p % 1048576)
    (number p / 576460752303423488) = p
  rw [order, extend, index.1, index.2, region.1]

theorem disjoint {p q : Page} (hp : p.valid) (hq : q.valid) :
    Pages.Separate (number p) (number q) ↔ separate p q := by
  change separate (atPage (number p)) (atPage (number q)) ↔ separate p q
  rw [address hp, address hq]

theorem recordLive (n : Nat) (p : Page) (sum count : Nat)
    (ok : p.valid) (hash : sum < 2 ^ 128) (size : count < 2 ^ 64) :
    read (live n p sum count) = some (some (header p sum count)) := by
  change some (some (header
    (readNumber (p.encode ++ (little 16 sum ++ (little 8 count ++ schema))))
    (readNat 16 (little 16 sum ++ (little 8 count ++ schema)))
    (readNat 8 (little 8 count ++ schema)))) = _
  rw [Decode.page ok, Decode.number (show sum < 256 ^ 16 from hash),
    Decode.number (show count < 256 ^ 8 from size)]

theorem law : Law :=
  ⟨blob, bytes, fun _ => address, fun _ _ => disjoint, rfl, recordLive⟩

end MVCC.TableBytes

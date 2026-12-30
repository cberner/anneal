-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Pages
import Init.Data.Nat.Lemmas

namespace MVCC.GrantSize

-- Unsigned div_ceil without overflowing the numerator. Including
-- zero is important for the next_power_of_two arm of ceil_log2.
def units (size : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => n / size + 1

def ceil : Nat → Nat
  | 0 | 1 => 0
  | n + 2 => (n + 1).log2 + 1

def order (size n : Nat) := ceil (units size n)
def power (n : Nat) := 2 ^ ceil n
def exactPower (n : Nat) := n == power n

-- For a supported order the next power of two exists in usize.
-- Its single set bit is also the number of trailing zeros used by
-- the helper. Divide even requests exactly on a page boundary.
structure Rounded (size n : Nat) : Prop where
  pages : ∀ q, units size n ≤ q ↔ n ≤ size * q
  fits : n ≤ size * 2 ^ order size n
  minimal : ∀ k, n ≤ size * 2 ^ k → order size n ≤ k
  limit : power (units size n) < 18446744073709551616
  count : order size n < 256
  already : exactPower (units size n) = true ↔ ∃ k, units size n = 2 ^ k

def Law :=
  (∀ n k, ceil n ≤ k ↔ n ≤ 2 ^ k) ∧
  (∀ n, exactPower n = true ↔ ∃ k, n = 2 ^ k) ∧
  ∀ size n, 0 < size → order size n ≤ 20 → Rounded size n ∧
    ∀ p, (Pages.page p).order = order size n →
      n ≤ Pages.capacity size p ∧
      ∀ q, n ≤ Pages.capacity size q → (Pages.page p).order ≤ (Pages.page q).order

end MVCC.GrantSize

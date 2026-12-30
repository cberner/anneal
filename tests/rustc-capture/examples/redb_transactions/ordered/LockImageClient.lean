-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LockImage

namespace MVCC.LockImage.Client

theorem full (law : Law) :
    ¬∃ i : Invocation Memory, Started i .acquire 18446744073709551614 1 := by
  intro call
  have h := (law .acquire _ _ trivial).1.mp call
  exact Nat.lt_irrefl _ h

theorem cancelled (law : Law) :
    ¬∃ i : Invocation Memory, Started i .compensate 0 18446744073709551615 := by
  intro call
  have h := (law .compensate _ _ rfl).1.mp call
  exact Nat.lt_irrefl _ h

theorem last (law : Law) : ∃ i : Invocation Memory,
    Started i .release 0 18446744073709551614 :=
  (law .release _ _ trivial).1.mpr (by decide)

end MVCC.LockImage.Client

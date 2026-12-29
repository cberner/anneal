-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LivePins

namespace MVCC.LivePins.Client
open Reclaim

-- Same id in all four sources. Only the persistent pin is exempt
-- from active lock accounting. Staging its deletion does not drop it.
def s : Snapshot Nat := ⟨5, none, 42⟩
def r := Readers.empty.install s
def fresh := (Saves.empty.add s false).add s true
def staged := fresh.delete 1

theorem overlap :
    refs r staged 5 [7, 6] 5 = some 5 ∧
    (other staged 5 [7, 6]).persistent 5 = 1 ∧
    refs r (staged.settle false) 5 [7, 6] 5 = some 4 ∧
    refs r (staged.settle true) 5 [7, 6] 5 = some 4 ∧
    refs r ((staged.settle true).drop 0) 5 [] 5 = some 1 ∧
    refs Readers.empty ((staged.settle true).drop 0) 5 [] 5 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end MVCC.LivePins.Client

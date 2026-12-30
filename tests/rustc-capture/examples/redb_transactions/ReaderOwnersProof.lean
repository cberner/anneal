-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderOwners

namespace MVCC.ReaderOwners
open Readers

theorem constructors (n : Nat) (k : Kind) :
    created k = some (strong [⟨n, k⟩]) := by
  cases k <;> rfl

theorem yields (n : Nat) (op : Output) :
    produced op = some (strong (results n op.kinds)) := by
  cases op with
  | point => rfl
  | row b | group b | item b => cases b <;> rfl

open MirEvidenceTxReadMir

theorem upper : clones body_upper [0] = some 1 := rfl

theorem range : clones body_cloneRange [] = some 1 := rfl

theorem owned : plus (clones body_cloneRange []) (clones body_cloneOwned []) =
    some 2 := rfl

theorem raw : clones body_openMultiRaw [0, 0, 1] = some 1 := rfl

theorem miss : clones body_multiGet [0, 0, 0] = some 1 := rfl

theorem missOwned : plus (clones body_multiInner [0, 0, 0])
    (clones body_multiOwnedGet [0]) = some 2 := rfl

theorem law : Law :=
  ⟨constructors, yields, upper.trans (constructors 0 .cursor).symm,
    range.trans (constructors 0 .range).symm,
    owned.trans (constructors 0 .ownedRange).symm,
    raw.trans (constructors 0 .untyped).symm,
    miss.trans (constructors 0 .values).symm,
    missOwned.trans (constructors 0 .ownedValues).symm⟩

end MVCC.ReaderOwners

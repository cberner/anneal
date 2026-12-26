-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterLive

namespace TbTrace
open Trusted.MirSemantics

-- Moving the array reference and discarding its old local clears the
-- same tag twice. The destination is a separate local.
theorem castLocal {ts : Tags} {i j : Nat}
    (empty : Trusted.MirSemantics.getElem? ts i = some .none)
    (apart : j ≠ i) (v w : Nat) :
    ((((ts.set i (tag v)).set i .none).set j (tag w)).set i .none) =
      ts.set j (tag w) := by
  rw [List.set_set, unchanged empty, List.set_comm _ _ apart, unchanged empty]

-- Both moved operands and the unit destination are untagged after
-- copy_from_slice. Keep the other reference to the array.
theorem copyLocals {ts : Tags} {i j k r : Nat}
    (ie : Trusted.MirSemantics.getElem? ts i = some .none)
    (ke : Trusted.MirSemantics.getElem? ts k = some .none)
    (re : Trusted.MirSemantics.getElem? ts r = some .none)
    (ki : k ≠ i) (ji : j ≠ i) (jk : j ≠ k) (jr : j ≠ r) (u q v : Nat) :
    ((((((ts.set i (tag u)).set j (tag q)).set k (tag v)).set i .none).set k
        .none).set r .none) = ts.set j (tag q) := by
  rw [List.set_comm _ _ ki, List.set_set, List.set_comm _ _ ji, List.set_set,
    unchanged ie, List.set_comm _ _ jk, unchanged ke, List.set_comm _ _ jr,
    unchanged re]

end TbTrace

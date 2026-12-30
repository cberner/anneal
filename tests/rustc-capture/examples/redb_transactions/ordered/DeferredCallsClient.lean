-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredCalls

namespace MVCC.DeferredCalls.Client
open Outcome

theorem late (checked : Law) {batch quick restore saved} {s : Stack}
    (ok : Bound batch quick restore saved s .lookup) :
    decode s = some .lookup ∧ Flow.reply s.barrier.events = some false ∧
    ReturnCode.answer (SubmitCalls.selected s.submit) = some (some .deferred, true, true) := by
  have seen := (checked _ _ _ _ _).2 s ok
  exact ⟨seen.decoded, (seen.memory Unit (initialDB ()).header
    (latest (initialDB ()).header)).1, seen.submit.reply⟩

-- Both calls report an error to the user. Only one has released
-- a new header. Replacing its memory log must reject the stack.
theorem swapped (checked : Law) {batch quick restore saved} {s u : Stack}
    (_ok : Bound batch quick restore saved s .lookup)
    (bad : Bound batch quick restore saved u .io) :
    ¬Bound batch quick restore saved { s with barrier := u.barrier } .lookup := by
  intro wrong
  have changed := late checked wrong
  have failed := ((checked _ _ _ _ _).2 _ bad).memory Unit (initialDB ()).header
    (latest (initialDB ()).header)
  have conflict : true = false := Option.some.inj (failed.1.symm.trans changed.2.1)
  cases conflict

end MVCC.DeferredCalls.Client

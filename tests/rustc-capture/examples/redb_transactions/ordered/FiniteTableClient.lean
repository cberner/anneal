-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FiniteTable

namespace MVCC.FiniteTable.Client
open TableCaller Update.Machine

theorem old (law : Law) {f s r a} (ok : Accepted f s r a) :
    ∃ e next, Admitted f s r e ∧ finish f e = some next ∧
      next.old.map TableBytes.encode =
        Spec.lookup (TableBytes.encode a.key) (Update.rows a.before.tree) := by
  obtain ⟨q, out, n, _, _, _, _, run⟩ := (law f s r).1 a ok
  obtain ⟨admitted, _, checked⟩ := run 0
  obtain ⟨next, done, _, _, _, changed, _⟩ := checked.result
  exact ⟨_, next, admitted, done, changed.old.symm⟩

theorem badPublishCount (law : Law) {f s r a} (ok : Accepted f s r a)
    {n out} (call : Returned a n out)
    (mismatch : a.test.saved out.callerMem ≠ a.delivered.length) : False := by
  obtain ⟨_, v, _, _, _, unique, exactCount, _⟩ := (law f s r).1 a ok
  cases unique n out call
  exact mismatch exactCount

end MVCC.FiniteTable.Client

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimWithdrawClient
import FileSpaceProof
import RollbackOpsProof

namespace MVCC.TrimWithdraw
open FileSpace BitmapOps BitmapPool RollbackOps RollbackOps.SpaceProof

theorem law : Law := by
  intro s a b region lo hi xs ys run ls ok bits
  have path := run.matching ls ok bits
  exact ⟨(effect (r := 0) (i := 0) run ls ok).1, path, ok.prepare path,
    fun _ _ => (recorded bits.1).trans ((effect run ls ok).2.trans
      (and_congr (recorded ls).symm Iff.rfl))⟩

end MVCC.TrimWithdraw

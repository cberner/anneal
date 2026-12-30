-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionAcquire

namespace TransactionReplace
open Trusted.MirSemantics Update.Machine CallPause

-- The hint only chooses the complete checkpoint state. Kernel
-- comparison reruns the entire prefix, including the worker entry,
-- live references, allocation contents and the copied old value.
private def hint := redb_checkpoint (CutState.pack (start.bind reach))
noncomputable def taken := CutState.unpack input hint

theorem located : start.bind reach = some taken := by redb_kernel_refl

end TransactionReplace

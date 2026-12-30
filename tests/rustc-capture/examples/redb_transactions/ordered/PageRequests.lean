-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FiniteTable

namespace MVCC.PageRequests
open PublicMap Update.Machine

-- Use the schedule emitted by the public operation. Readiness of
-- each request concerns the directory after all earlier requests.
-- Neither the operation tag nor the lease is supplied by a delivery.
def Law :=
  ∀ (f : File) (base : Spec.Store) (s : TableCaller.Snapshot) feed k value
    (q : Schedule),
    Update.Table.Ready (PageEvents.backend base) f.format s →
    Update.Table.Space false f.format Spec.compareBytes (Spec.byteSeparator none)
      (PageEvents.backend base) s feed k value →
    Direct.Primitive.Returns
      (Update.Table.respond false f.format Spec.compareBytes (Spec.byteSeparator none)
        (PageEvents.backend base) s feed k value) q →
    PageLog.Prepared f.format s.directory q.requests

end MVCC.PageRequests

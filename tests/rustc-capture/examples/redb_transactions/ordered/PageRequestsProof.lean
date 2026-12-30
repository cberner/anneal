-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageRequestsClient

namespace MVCC.PageRequests
open Spec PageLog

theorem law (direct : Direct.Production) : Law := by
  intro f base s a k value q ready space answer
  have known := direct.2.2 f.layout
  have ins : Direct.InsertBytes Direct.Calls.insertBytes f.format (byteSeparator none) :=
    known.2.2.1
  have del : Direct.DeleteKey Direct.Calls.deleteBytes f.format (byteSeparator none) :=
    known.2.2.2
  obtain ⟨x, d, h, tree, sum⟩ := s
  cases tree with
  | none =>
    apply (answer (fun r => Prepared f.format d r.requests)).mp
    cases value with
    | none => exact trivial
    | some v =>
      obtain ⟨size, room⟩ := space
      exact (ins.1 _ _ _ _ _ _ ready.pages size room).2.1.1
  | some t =>
    cases value with
    | none => exact remove del (ByteKeys.total f.layout) ready space answer
    | some v => exact insert ins ready answer

end MVCC.PageRequests

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RangeLog

namespace MVCC.RangeLog.Client
open Isolation PublicMap
open GuardOps (State)

-- A visible row cannot be resubmitted with a stale request prefix,
-- even when the underlying point and range replies have not changed.
theorem stale {i} {h : Handle} {c d : Ledger} {p : Position}
    {lo hi rev prior back item}
    (found : c i h.name = some p) (old : prior ≠ p.prior) :
    ¬Tick c (.read (.owned i h (.row lo hi rev prior back item))) d := by
  intro op
  cases op with
  | quiet no => cases no
  | other _ no => cases no
  | row _ _ got =>
    cases Option.some.inj (found.symm.trans got)
    exact old rfl

theorem observed (law : Law) {f : File} {x y : State} {i es c d n p}
    (start : Vacant c i) (logged : Trace c es d) (runs : History (api f) x es y)
    (last : d i n = some p) (kind : p.kind = .ownedRange) :
    Followed f x i y n p := law f x i y es c d start logged runs n p last kind

end MVCC.RangeLog.Client

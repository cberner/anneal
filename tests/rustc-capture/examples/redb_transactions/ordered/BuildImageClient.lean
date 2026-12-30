-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BuildImage

namespace MVCC.BuildImage.Client

theorem necessary {x} {M N E} {i : Calls M N E} (failed : Started x false i) :
    i.cleanup ≠ none := by
  intro skipped
  have release := failed.unwind
  rw [skipped] at release
  cases release

theorem retained {x} {M N E} {i : Calls M N E} (ok : Started x true i) :
    i.cleanup = none := by
  have keep := ok.unwind
  cases h : i.cleanup with
  | none => rfl
  | some => rw [h] at keep; cases keep

end MVCC.BuildImage.Client

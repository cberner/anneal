-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyTurns

namespace MVCC.EarlyTurns.Client
open Flow ReturnCode TypedCalls

example : path 2 .off .data = [1, 0, 1, 0, 1, 1, 1] := rfl
example : path 2 .off .store = [0, 0, 1, 1, 0, 1, 0, 1] := rfl

-- Two successful stores, then an error converting the third result.
example (law : Law) {t} (h : Uses (body .immediate) (path 2 .off .data) t) :
    t.events.filter watch = previous ++ previous ++ saving ++
      [tried 9 7, arm 9 1, errorExit 12 9] :=
  ((law 2 .off .data rfl).2 t h).2.2

theorem different {t} (h : Uses (body .deferred) (path 1 .off .store) t) :
    ¬Uses (body .deferred) (path 0 .off .store) t := by
  intro wrong
  cases h.2.symm.trans wrong.2

end MVCC.EarlyTurns.Client

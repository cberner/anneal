-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueryCalls

namespace MVCC.QueryCalls.Client
open Isolation PublicMap

theorem noTable (law : Law) {f : File} {s : Store} {r : Root} {q a}
    (absent : Lookup f s r none) (reply : Reply f s r q a) : False := by
  have seen := ((law f s r).2.2.1 q a reply).1
  rw [Api.present, (law f s r).1 _ absent] at seen
  cases seen

-- The range caller cannot substitute just its prefix.
theorem short (law : Law) {f : File} {s : Store} {table : Root} {xs : Rows}
    (tree : Tree f s table xs) (lo hi : Bound) (rev : Bool) (row : Entry) (rest : List Entry)
    (notEmpty : scan xs lo hi rev = row :: rest) :
    ¬Returned f s table (.scan lo hi rev) (.rows []) := by
  intro call
  have eq : ([] : List Entry) = scan xs lo hi rev :=
    Answer.rows.inj ((law f s none).2.1 _ _ _ _ tree call)
  rw [notEmpty] at eq
  cases eq

end MVCC.QueryCalls.Client

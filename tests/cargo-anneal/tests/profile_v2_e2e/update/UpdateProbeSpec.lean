-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdatePathSpec
import LookupSpec

namespace Update
open Spec TreeFlow TreeEdit

-- Evaluate the search responses from the caller's key and the
-- actual bytes. The root and next-page reads come from Search.Open.
-- No list of keys or values is consulted by these callbacks.
def probe (c : Config) (cmp : Compare) (key page : Bytes) (branch : Bool) :=
  let n := readNat 2 (page.drop 2)
  let table := if branch then Fields.branchTable n else 4
  let start := if branch then Fields.branchKeyStart c n else keyStart c n
  let offsets := Fields.boundary page c.keyWidth table start
  Point.sample page offsets cmp key (n + 1) 0 n

def Sampled (c : Config) (cmp : Compare) (k : Bytes) (hit : Bool) :
    Driver.Search → Prop
  | .stop _ page _ i _ _ => probe c cmp k page false = some (i, hit)
  | .frame _ page _ _ i t _ =>
    (∃ eq, probe c cmp k page true = some (i, eq)) ∧ Sampled c cmp k hit t

def ProbeLaw (c : Config) (cmp : Compare) :=
  ∀ d s h v (t : Driver.Search) k hit, Starts c d s h v → t.p = v.root →
    t.Open d s hit → (Sampled c cmp k hit t ↔ Selected cmp k hit t)

end Update

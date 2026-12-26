-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditRouteSpec
import SpaceSpec
import LeafHeaderSpec

namespace EditViews
open Spec Dispatch LeafEdit EditRoute Trusted.MirAst PageInput

def toEdit : DefId → DefId
  | 0 => 2
  | 1 => 10
  | 2 => 4
  | 3 => 3
  | 4 => 6
  | 7 => 13
  | 8 => 5
  | 9 => 11
  | i => i

def ToEdit : Prop :=
  EditMir.body_2 = renumber toEdit ReadMir.body_0 ∧
  EditMir.body_10 = renumber toEdit ReadMir.body_1 ∧
  EditMir.body_4 = renumber toEdit ReadMir.body_2 ∧
  EditMir.body_3 = renumber toEdit ReadMir.body_3 ∧
  EditMir.body_6 = renumber toEdit ReadMir.body_4 ∧
  EditMir.body_13 = renumber toEdit ReadMir.body_7 ∧
  EditMir.body_5 = renumber toEdit ReadMir.body_8 ∧
  EditMir.body_11 = renumber toEdit ReadMir.body_9

def toSpace : DefId → DefId
  | 2 => 3
  | 3 => 4
  | 4 => 9
  | 5 => 10
  | 6 => 7
  | 8 => 6
  | 10 => 11
  | 13 => 12
  | i => i

def ToSpace : Prop :=
  SpaceMir.body_3 = renumber toSpace EditMir.body_2 ∧
  SpaceMir.body_4 = renumber toSpace EditMir.body_3 ∧
  SpaceMir.body_9 = renumber toSpace EditMir.body_4 ∧
  SpaceMir.body_10 = renumber toSpace EditMir.body_5 ∧
  SpaceMir.body_7 = renumber toSpace EditMir.body_6 ∧
  SpaceMir.body_6 = renumber toSpace EditMir.body_8 ∧
  SpaceMir.body_11 = renumber toSpace EditMir.body_10 ∧
  SpaceMir.body_12 = renumber toSpace EditMir.body_13

-- Entry readers cover indices below n. An append, or replacement of the
-- last row, also asks for the start at n. Both calls return the last
-- end. The length query unwraps the same value end.
def Law : Prop :=
  ToEdit ∧ ToSpace ∧
  ∀ c s p xs page, leaf c s p xs → s p = some page →
    page.length < 2 ^ 63 → fits c.keyWidth → fits c.valueWidth →
    let n := count page
    let a := reader c page
    let k := keyAt c page n
    let v := total c page
    0 < n ∧
    Trace EditMir.body_8 [a]
      [.call 3 [a] (.word n), .call 4 [a, .word (n - 1)] (someWord v)] (.word v) ∧
    Trace EditMir.body_11 [a, .word n]
      [.call 10 [a, .word (n - 1)] (someWord k)] (someWord k) ∧
    Trace EditMir.body_5 [a, .word n]
      [.call 4 [a, .word (n - 1)] (someWord v)] (someWord v) ∧
    ∃ bs, Reader.Leaf c page xs bs ∧
      ∀ i, i < n → Reader.Row (Reader.query page bs (some i))
        (keyAt c page i) (keyAt c page (i + 1))
        (valueAt c page i) (valueAt c page (i + 1))

end EditViews

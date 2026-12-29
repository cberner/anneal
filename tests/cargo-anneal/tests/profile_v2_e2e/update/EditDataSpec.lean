-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchDataSpec

namespace EditCheck
open Dispatch

-- Recurse over the represented values. A partial branch can have
-- thousands of children even when it fits on one page. Reject any
-- proposition as before, including one compared with itself.
mutual
def sameValue : Data → Data → Bool
  | .word i, .word j
  | .token i, .token j
  | .alias i, .alias j
  | .emptyVec i, .emptyVec j => Nat.beq i j
  | .signed i, .signed j => decide (i = j)
  | .vector xs, .vector ys
  | .windows xs, .windows ys
  | .fields xs, .fields ys => compare xs ys
  | .range lo hi, .range l r
  | .filled lo hi, .filled l r => Nat.beq lo l && Nat.beq hi r
  | .buffer i xs, .buffer j ys
  | .tagged i xs, .tagged j ys => Nat.beq i j && compare xs ys
  | .bytes xs, .bytes ys
  | .page xs, .page ys => decide (xs = ys)
  | .column i, .column j => decide (i = j)
  | _, _ => false

def compare : List Data → List Data → Bool
  | [], [] => true
  | x :: xs, y :: ys => sameValue x y && compare xs ys
  | _, _ => false
end

def matchesData (v : Option Data) (d : Data) :=
  match v with
  | some w => sameValue w d
  | none => false

def agreeReads (left right : Option Data) :=
  match right with
  | some v => matchesData left v
  | none => false

end EditCheck

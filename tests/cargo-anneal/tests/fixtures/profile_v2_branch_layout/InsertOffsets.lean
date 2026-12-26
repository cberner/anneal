-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertHeld

namespace InsertTail
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open Anneal.MirWp EditMir EditContext EditState WriterHeap
open PageInput SharedArith
open EditTail (idle blank)

variable {d : Data} {a : Plan}

-- Inputs to the two address calculations. Both products are bounded
-- by the end of the relevant table, including when the stride is zero.
structure Offsets (a : Plan) : Prop where
  count : a.n < 2 ^ 64
  index : a.i < 2 ^ 64
  key : a.keySlot < 2 ^ 64
  val : a.valSlot < 2 ^ 64
  first : a.keyCell < 2 ^ 64
  second : a.valCell < 2 ^ 64

namespace Offsets
theorem keyBase (h : Offsets a) : a.keySlot * a.i < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h.first

theorem header (h : Offsets a) : 4 + a.keySlot * a.n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h.second

theorem keySize (h : Offsets a) : a.keySlot * a.n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h.header

theorem valBase (h : Offsets a) : a.valSlot * a.i < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h.second

end Offsets

abbrev startTables (a : Plan) (d : Data) :=
  afterValTable a (a.valTarget - a.valSlot)
    (idle 4 (blank :: blank :: at365 (heldViews d 0)))

end InsertTail

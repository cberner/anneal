-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafLocals
import WriterSliceOffset
import LeafTemp

namespace LeafOffset
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart
open LeafSlots (head checks tags dead blank plain tail)
open LeafWidth (Field)
open LeafPlan
open LeafLocals
open WriterSlice (pick)
open LeafArgument (input)

-- Both offset stores have the same sequence of operations. The value
-- offset includes the key table and follows the key payload write.
abbrev column (c : Field) (d : Data) := pick c d.layout.keys d.layout.values
abbrev page (c : Field) (d : Data) (a : Entry) := pick c d.page (mid d a)
abbrev pos (c : Field) (d : Data) := pick c (k d) (v d)
abbrev stop (c : Field) (d : Data) (a : Entry) :=
  pos c d + (input c a).length
abbrev off (c : Field) (d : Data) := (column c d).slot d.index
abbrev output (c : Field) (d : Data) (a : Entry) :=
  LeafBuild.write (page c d a) (off c d) (little 4 (stop c d a))

abbrev beforeTable (c : Field) (d : Data) (a : Entry) :=
  pick c (frontOf d a) (valuePart d a)
abbrev more (c : Field) (d : Data) (ptr : LocalSlot) :=
  pick c (assertion .dead ++ trailing [ptr, blank, blank, blank])
    ([blank, keyPtr d, pointer d, ptr, blank] ++ List.replicate 4 blank)
abbrev suffix (c : Field) (d : Data) (ptr : LocalSlot) :=
  LeafLocals.payload ++ more c d ptr
abbrev tagList (c : Field) (d : Data) (tv : TbTagVal) :=
  lead ++ pick c [tv, .none, .none, .none] [keyTag d, tag 2, tv, .none] ++
    plain 4

abbrev tableAt (c : Field) (d : Data) (a : Entry) (i : Nat) (ls : Slots) :=
  beforeTable c d a ([slot .unit, blank, .dead, slot (word i),
    .dead, .dead, .dead, blank, blank] ++ ls)

abbrev address (c : Field) (d : Data) (a : Entry) (ls : Slots) :=
  tableAt c d a (off c d) (pick c [] skip ++ ls)

abbrev prepared (c : Field) (d : Data) (a : Entry) :=
  address c d a (LeafLocals.offset ++ suffix c d blank)
abbrev markedSlots (c : Field) (d : Data) (a : Entry) :=
  beforeTable c d a (table ++ (pick c [] skip ++
    (LeafLocals.offset ++ suffix c d (pointer d))))

abbrev loaded (c : Field) (d : Data) (a : Entry) (s : StateTb) (x : Heap) :=
  LeafPlan.run d a s x (pick c 30 63) 2 (prepared c d a) (tagList c d .none)

abbrev stored (c : Field) (d : Data) (a : Entry) (s : StateTb) (x : Heap) :=
  LeafPlan.run d a s x (pick c 41 74) 2 (markedSlots c d a) (tagList c d (tag 2))

variable {d : Data} {a : Entry}

theorem tableBound (c : Field) (p : Attempt d a) (var : c.width d = none) :
    off c d + 4 ≤ (page c d a).length := by
  have fit : WriteOK (page c d a) (off c d) (little 4 (stop c d a)) := by
    cases c with
    | key => exact p.keyEmit.1 var
    | value => exact p.valueEmit.1 var
  have bound := fit.bound
  rw [Tree.little_length] at bound
  exact bound

-- The checked sum itself is a usize even on the Err path of TryFrom.
theorem wide (c : Field) (p : Attempt d a) : stop c d a < 2 ^ 64 := by
  have bound : stop c d a ≤ d.page.length := by
    cases c with
    | key => exact p.keyBound
    | value => exact p.valueBound
  exact Nat.lt_trans (Nat.lt_of_le_of_lt bound p.stored.small) (by decide)

theorem narrow (c : Field) (p : Plan d a) (var : c.width d = none) :
    stop c d a < 4294967296 := by
  have room : Room (column c d) d.count d.index (pos c d) (input c a) := by
    cases c with
    | key => exact p.key
    | value => exact p.value
  have fit := room.2.2
  rw [show (column c d).width = none by cases c <;> exact var] at fit
  exact fit.2.2

theorem small (c : Field) (p : Attempt d a) :
    (input c a).length < 9223372036854775808 := by
  cases c with
  | key => exact p.keySmall
  | value => exact p.valueSmall

end LeafOffset

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafPlan

namespace LeafLocals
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

-- Local 50 holds the key start, 58 the value start and 69 the index.
-- The local ranges for both offset copies have the same layout.
abbrev starts (a : Entry) (key value : Nat) (ls : Slots) :=
  head a ++ (checks ++ (checks ++ (slot (word key) ::
    (dead 6 ++ (blank :: slot (word value) ::
    (dead 5 ++ (blank :: (dead 3 ++ (blank :: ls)))))))))

abbrev cursors (a : Entry) (key value : Nat) := starts a key value []
abbrev frontOf (d : Data) (a : Entry) (ls : Slots) :=
  starts a (k d) (v d) (slot (word d.index) :: ls)
abbrev front (d : Data) (a : Entry) := frontOf d a []

abbrev table := dead 7 ++ [blank, blank]
abbrev offset := dead 9 ++ (blank :: (dead 10 ++ [blank]))
abbrev payload := dead 10 ++ [blank, .dead]
abbrev assertion (used : LocalSlot) :=
  used :: (dead 4 ++ (blank :: (dead 2 ++ (blank :: dead 5))))
abbrev skip := dead 6 ++ [blank, blank]
-- The last four locals hold operands on the assertion failure paths.
abbrev trailing (ls : Slots) :=
  table ++ (skip ++ (offset ++ (payload ++ (blank :: ls ++
    List.replicate 4 blank))))
abbrev rest := trailing []

abbrev usage (d : Data) (a : Entry) :=
  (k d + a.1.length) - d.layout.keys.base

abbrev keyPart (d : Data) (a : Entry) (ls : Slots) :=
  frontOf d a (table ++ (offset ++ (payload ++ ls)))

abbrev throughKey (d : Data) (a : Entry) := keyPart d a []
abbrev valuePart (d : Data) (a : Entry) (ls : Slots) :=
  keyPart d a (assertion (slot (word (usage d a))) ++ ls)
abbrev throughBudget (d : Data) (a : Entry) := valuePart d a []

-- The four scratch pointers 177..180 survive until return. The
-- builder sets 177 and 179 only for variable-width columns.
abbrev pointer (d : Data) := slot (view d.page)
abbrev optional (d : Data) (w : Option Nat) :=
  LocalSlot.immediate (if w.isSome then none else some (view d.page))
abbrev optionalTag (w : Option Nat) :=
  if w.isSome then TbTagVal.none else tag 2

abbrev keyPtr (d : Data) := optional d d.c.keyWidth
abbrev valPtr (d : Data) := optional d d.c.valueWidth
abbrev keyTag (d : Data) := optionalTag d.c.keyWidth
abbrev valTag (d : Data) := optionalTag d.c.valueWidth
abbrev lead := [TbTagVal.none, tag 5, tag 6, tag 7] ++ plain 173

abbrev keyData (d : Data) (a : Entry) :=
  keyPart d a (assertion .dead ++
    trailing [keyPtr d, blank, blank, blank])
abbrev keyTags (d : Data) :=
  lead ++ [keyTag d, .none, .none, .none] ++ plain 4

abbrev budget (d : Data) (a : Entry) :=
  keyPart d a (assertion .dead ++
    trailing [keyPtr d, pointer d, blank, blank])
abbrev budgetTags (d : Data) :=
  lead ++ [keyTag d, tag 2, .none, .none] ++ plain 4

abbrev valueTable (d : Data) (a : Entry) :=
  valuePart d a (trailing [keyPtr d, pointer d, blank, blank])

abbrev valueData (d : Data) (a : Entry) :=
  valuePart d a (trailing [keyPtr d, pointer d, valPtr d, blank])
abbrev valueTags (d : Data) :=
  lead ++ [keyTag d, tag 2, valTag d, .none] ++ plain 4

abbrev finish (d : Data) (a : Entry) :=
  valuePart d a (trailing [keyPtr d, pointer d, valPtr d, pointer d])
abbrev finalTags (d : Data) :=
  lead ++ [keyTag d, tag 2, valTag d, tag 2] ++ plain 4

abbrev markedKey (d : Data) (a : Entry) :=
  d.layout.keys.mark d.page d.index (k d + a.1.length)
abbrev markedValue (d : Data) (a : Entry) :=
  d.layout.values.mark (mid d a) d.index (v d + a.2.length)

end LeafLocals

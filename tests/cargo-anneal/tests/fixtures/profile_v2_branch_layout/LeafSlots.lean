-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafStart

namespace LeafSlots
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart

abbrev dead (n : Nat) := List.replicate n LocalSlot.dead
abbrev blank := LocalSlot.immediate none
abbrev plain (n : Nat) := List.replicate n TbTagVal.none

-- Each successful assert leaves a live unit local. The cold branches
-- have two never-typed slots and seven unit slots with no storage markers.
abbrev checks :=
  [.dead, blank] ++ dead 12 ++
    [blank, slot .unit, blank] ++ List.replicate 6 (slot .unit)

abbrev head (a : Entry) :=
  [slot .unit, slot (.ptr builder), slot (arg 3 a.1), slot (arg 4 a.2)]

abbrev tags := ([.none, tag 5, tag 6, tag 7] ++ plain 92) ++ plain 89

abbrev middle :=
  dead 7 ++ [blank] ++ dead 6 ++ [blank] ++ dead 3 ++ [blank] ++
  dead 8 ++ [blank, blank] ++ dead 9 ++ [blank] ++ dead 7

abbrev last :=
  dead 3 ++ [blank] ++ dead 10 ++ [blank] ++ dead 6 ++ [blank] ++
  dead 2 ++ [blank] ++ dead 12 ++ [blank, blank] ++ dead 6 ++
  [blank, blank] ++ dead 9 ++ [blank] ++ dead 10 ++ [blank] ++
  dead 10 ++ [blank, .dead] ++ List.replicate 9 blank

abbrev tail := middle ++ last

abbrev initial (a : Entry) :=
  (head a ++ checks ++ checks ++ middle) ++ last

private theorem initSplit {xs ys : List MirTy} {ls rs : Slots}
    {a : Entry} {i n : Nat}
    (len : i + xs.length = n)
    (left : initLocalsLoop body_1 (values (some a)) i xs = ls)
    (right : initLocalsLoop body_1 (values (some a)) n ys = rs) :
    initLocalsLoop body_1 (values (some a)) i (xs ++ ys) = ls ++ rs := by
  subst n ls rs
  induction xs generalizing i with
  | nil => rfl
  | cons t ts ih =>
    rw [List.cons_append, initLocalsLoop, initLocalsLoop,
      List.cons_append, ih, List.length_cons, Nat.add_right_comm i 1]
    rfl

private theorem tagSplit {xs ys : List MirTy} {ls rs : TbTrace.Tags}
    {i n : Nat} (len : i + xs.length = n)
    (left : tbInitCallLocalTags body_1.argumentCount [tag 5, tag 6, tag 7]
      i xs = ls)
    (right : tbInitCallLocalTags body_1.argumentCount [tag 5, tag 6, tag 7]
      n ys = rs) :
    tbInitCallLocalTags body_1.argumentCount [tag 5, tag 6, tag 7]
      i (xs ++ ys) = ls ++ rs := by
  subst n ls rs
  induction xs generalizing i with
  | nil => rfl
  | cons t ts ih =>
    rw [List.cons_append, tbInitCallLocalTags, tbInitCallLocalTags,
      List.cons_append, ih, List.length_cons, Nat.add_right_comm i 1]
    rfl

theorem init (a : Entry) :
    initLocalsLoop body_1 (values (some a)) 0 body_1.locals = initial a :=
  initSplit (n := 96) rfl
    (initSplit (n := 48)
      (ls := head a ++ checks ++ [.dead, blank] ++ dead 12 ++
        [blank, slot .unit, blank] ++ List.replicate 4 (slot .unit))
      (rs := [slot .unit, slot .unit] ++ middle) rfl rfl rfl)
    (initSplit (n := 144)
      (ls := dead 3 ++ [blank] ++ dead 10 ++ [blank] ++ dead 6 ++ [blank] ++
        dead 2 ++ [blank] ++ dead 12 ++ [blank, blank] ++ dead 6 ++
        [blank, blank, .dead])
      (rs := dead 8 ++ [blank] ++ dead 10 ++ [blank] ++ dead 10 ++
        [blank, .dead] ++ List.replicate 9 blank) rfl rfl rfl)

theorem initTags :
    tbInitCallLocalTags body_1.argumentCount [tag 5, tag 6, tag 7] 0
      body_1.locals = tags := tagSplit (n := 96) rfl rfl rfl

end LeafSlots

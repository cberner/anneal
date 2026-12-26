-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditTemp
import EditSlice
import EditSigned
import WriterArray

namespace EditCell
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafInput (builder arg)
open EditContext EditState
open WriterEntry (byte slice)

-- The two offset updates have the same read, adjustment and write.
-- Updating a value also needs the count from a stack-resident accessor.
inductive Site where
  | key
  | value

structure Args where
  i : Nat
  delta : Int
  count : Nat
  id : Nat
  off : Nat

abbrev fn : Site → Nat
  | .key => 12
  | .value => 9

abbrev pc : Site → Nat
  | .key => 6
  | .value => 15

abbrev off (c : Site) (a : Args) :=
  match c with
  | .key => 4 + 4 * a.i
  | .value => a.off

abbrev dst : Site → Nat
  | .key => 34
  | .value => 48

abbrev blank := LocalSlot.immediate none
abbrev dead (n : Nat) := List.replicate n LocalSlot.dead

noncomputable abbrev start (a : Args) :=
  [slot .unit, slot (.ptr builder), slot (word a.i), slot (delta a.delta),
    .dead, .dead, .dead, blank]

noncomputable abbrev firstSlots (c : Site) (a : Args) :=
  start a ++
    match c with
    | .key => [slot (word (off c a)), .dead, .dead, .dead, blank, blank]
    | .value =>
      [.indirect ⟨a.id, 0⟩, .dead, .dead, .dead, slot (word a.count), .dead,
        slot (word (off c a)), .dead, .dead, .dead, blank, blank] ++
      dead 6 ++ [blank, blank]

abbrev page (d : Data) := slot (view d.page)

abbrev tail (c : Site) (d : Data) (read write : LocalSlot) : Slots :=
  match c with
  | .key => [read, write]
  | .value => [page d, read, write]

abbrev tags (c : Site) (read write : TbTagVal) : TbTrace.Tags :=
  [.none, tag 3] ++
    match c with
    | .key => List.replicate 47 .none ++ [read, write]
    | .value => List.replicate 61 .none ++ [tag 2, read, write]

noncomputable abbrev slots (c : Site) (a : Args) (n : Nat)
    (ls : Slots) :=
  firstSlots c a ++ [slot (EditSigned.u32 n)] ++
    (dead 10 ++ [blank] ++ (dead 7 ++ [blank] ++ ls))

noncomputable abbrev adjusted (c : Site) (a : Args) (d : Data) (n : Nat) :=
  slots c a n ([slot .unit, blank, blank, blank] ++ dead 5 ++ [blank] ++ dead 5 ++
    tail c d (page d) blank)

abbrev target (c : Site) (a : Args) := slot (part (off c a) 4)

noncomputable abbrev ready (c : Site) (a : Args) (d : Data) (n : Nat)
    (src : Slots) :=
  slots c a n ([slot .unit, target c a, target c a] ++ dead 6 ++ [blank] ++
    src ++ [.dead] ++ tail c d (page d) (page d))

noncomputable abbrev encoded (c : Site) (a : Args) (d : Data) (n : Nat) :=
  ready c a d n [blank, blank, blank, slot (arrayVal (little 4 n))]

abbrev rangeTags (c : Site) (v : Nat) :=
  (tags c (tag 2) (tag 2)).set (dst c + 2) (tag v)
abbrev both (c : Site) (t u : Nat) :=
  (rangeTags c t).set (dst c + 1) (tag u)

noncomputable abbrev run (c : Site) (post : TerminalOut → Prop)
    (s : StateTb) (x : Heap) (bb stmt : Nat) (ls : Slots) (ts : TbTrace.Tags) :=
  Runs (api (fn c)) tbProgramMeta post
    (atFrame s {id := 1} x (fn c) bb stmt ls ts)

noncomputable abbrev after (c : Site) (a : Args) (d : Data) (n : Nat)
    (post : TerminalOut → Prop) (s : StateTb) (x : Heap) :=
  run c post s x (pc c + 16) 6
    (slots c a n (dead 9 ++ [blank] ++ dead 5 ++ tail c d (page d) (page d)))
    (tags c (tag 2) (tag 2))

end EditCell

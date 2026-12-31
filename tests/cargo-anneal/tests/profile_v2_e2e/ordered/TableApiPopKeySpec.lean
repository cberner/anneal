-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GuardRemoveSpec

namespace TableApi.Pop
open Spec Dispatch Point

-- On the in-place path the value, not the key, owns the erase on
-- drop. Otherwise the two guards retain the page or share its Arc.
-- Read the key from the old page at the selected *key* boundaries.
def keyGuard (j : TreeFlow.RemovePath.Job) (i : Nat) (k : Bytes) :=
  let a := j.a
  let start := Fields.boundary a.page a.c.keyWidth 4 (keyStart a.c j.xs.length)
  let size := start (i + 1) - start i
  if j.delayed then Update.oldGuard (.tagged 2 [.page k]) 0 k.length absent
  else if j.own then Update.oldGuard (.tagged 3 [.page a.page]) (start i) size absent
  else Update.oldGuard (.tagged 0 [immutable a.p a.page]) (start i) size absent

def KeyBuilt (f : Bool) (j : TreeFlow.RemovePath.Job) (i : Nat) (k : Bytes) :=
  let a := j.a
  let start := Fields.boundary a.page a.c.keyWidth 4 (keyStart a.c j.xs.length)
  let guard := keyGuard j i k
  let span := Data.range (start i) (start (i + 1))
  (if j.delayed then
      Dispatch.Trace (if f then WriteMir.body_169 else WriteMir.body_158) [.page k] [] guard
    else if j.own then
      Dispatch.Trace (if f then WriteMir.body_171 else WriteMir.body_160)
        [.page a.page, span] [] guard
    else Dispatch.Trace (if f then WriteMir.body_153 else WriteMir.body_147)
        [immutable a.p a.page, span] [] guard) ∧
  Update.Guard.Reads f guard k ∧ Update.Guard.Quiet f guard ∧
  ∀ store, Update.Guard.value store guard = some k

-- Only the two constructor results vary. Specializing to guards 10 and
-- 11 must recover Single.rest exactly, including the ownership-specific
-- clone/free/defer calls. The concrete specialization runs the same MIR.
open TreeFlow PlanDelete

def slotMove (s : Single) (own : Bool) (k v : Data) : List Dispatch.Event :=
  let args := [s.a.rd, Data.word s.i]
  let page := Data.bytes s.page
  .call TreeFlow.Site.entryRanges args (TreeFlow.present (.fields [s.keySpan, s.valueSpan])) ::
  if own then
    [s.a.readNumber, s.a.shared,
     .call TreeFlow.Site.free [PlanDelete.allocator s.c, num s.p, tracking] unit,
     .call TreeFlow.Site.ownBytes [page] page,
     .call TreeFlow.Site.sharedKey [page, s.keySpan] k,
     .call TreeFlow.Site.sharedValue [page, s.valueSpan] v]
  else
    [.call TreeFlow.Site.clonePage [s.a.old] s.a.old,
     .call TreeFlow.Site.keyGuard [s.a.old, s.keySpan] k, s.a.readNumber,
     .call TreeFlow.Site.defer [.token 5, num s.p] unit,
     .call TreeFlow.Site.valueGuard [s.a.old, s.valueSpan] v]

def slotEvents (s : Single) (own : Bool) (d : PageLog.Disposition) (k v : Data) :
    List Dispatch.Event :=
  let args := [s.a.rd, Data.word s.i]
  let key := Data.bytes s.kv.1
  (if own then [Cut.compare d] else []) ++
  if Cut.fast true own d then
    [.call TreeFlow.Site.valueRange args
       (TreeFlow.present (.fields [.word s.start, .word s.stop])),
     .call TreeFlow.Site.entry args (TreeFlow.present (entryPair s.kv)),
     .call TreeFlow.Site.entryKey [entryPair s.kv] key,
     .call TreeFlow.Site.ownBytes [key] key, .call TreeFlow.Site.savedKey [key] k,
     s.a.readNumber, s.a.prepare, .call TreeFlow.Site.keyWidth [] (width s.c.keyWidth),
     .call TreeFlow.Site.removeLater [writable s.p, .word s.start, .word (s.stop - s.start),
       .word s.i, width s.c.keyWidth] v]
  else
    (match d with
      | .delete => []
      | .merge => [s.a.shared]
      | .rebuild => [s.a.rebuild]) ++
    slotMove s own k v

-- The Flow capture implements guards as handles. Execute both selected
-- wrappers down to their external handle factories, using the same
-- source and ranges as the remove_at events, before lifting the pair.
def NativeGuards (s : Single) (own : Bool) :=
  if Cut.fast true own s.a.choice then
    Dispatch.Trace FlowMir.body_128 [.bytes s.kv.1]
      [.call TreeFlow.Site.ownedGuard [.bytes s.kv.1] (.token 10)] (guard 10) ∧
    s.Deferred
  else if own then
    let page := Data.bytes s.page
    Dispatch.Trace FlowMir.body_132 [page, s.keySpan]
      [.call TreeFlow.Site.sharedGuard [page, s.keySpan] (.token 10)] (guard 10) ∧
    Dispatch.Trace FlowMir.body_134 [page, s.valueSpan]
      [.call TreeFlow.Site.sharedGuard [page, s.valueSpan] (.token 11)] (guard 11)
  else
    Dispatch.Trace FlowMir.body_135 [s.a.old, s.keySpan]
      [.call TreeFlow.Site.pageGuard [s.a.old, s.keySpan] (.token 10)] (guard 10) ∧
    Dispatch.Trace FlowMir.body_137 [s.a.old, s.valueSpan]
      [.call TreeFlow.Site.pageGuard [s.a.old, s.valueSpan] (.token 11)] (guard 11)

-- Flow models owned byte arguments as bytes; the constructor capture
-- passes their page representation. Neither span comes from the caller.
def Constructors (f : Bool) (s : Single) (own : Bool) (k v : Data) :=
  if Cut.fast true own s.a.choice then
    Dispatch.Trace (if f then WriteMir.body_169 else WriteMir.body_158)
      [.page s.kv.1] [] k ∧
    Dispatch.Trace (if f then WriteMir.body_218 else WriteMir.body_211)
      [writable s.p, .word s.start, .word (s.stop - s.start), .word s.i,
       width s.c.keyWidth] [] v
  else
    let make := if own then (if f then WriteMir.body_171 else WriteMir.body_160)
      else (if f then WriteMir.body_153 else WriteMir.body_147)
    let page := if own then Data.page s.page else s.a.old
    Dispatch.Trace make [page, s.keySpan] [] k ∧
    Dispatch.Trace make [page, s.valueSpan] [] v

-- The job, not an independent constructor or service oracle, fixes
-- both guard sources. Replay body 91 with their concrete results and
-- require the complete reply consumed at the projected eraseSlot call.
structure Slot (f : Bool) (s : Single) (j : RemovePath.Job) (e : Entry)
    (k v reply : Data) : Prop where
  cut : s.a = j.a
  single : j.single = true
  allow : j.allow = true
  entry : s.kv = e
  execution : s.Execution
  deletion : s.Deletion true j.own true s.a.choice
  events : s.rest true j.own true s.a.choice =
    slotEvents s j.own s.a.choice (guard 10) (guard 11)
  output : s.output true j.own true s.a.choice =
    success (.fields [j.reply.arg, TreeFlow.present (guard 10), guard 11])
  delay : j.delayed = Cut.fast true j.own s.a.choice
  native : NativeGuards s j.own
  key : k = keyGuard j s.i e.1
  value : v = Update.Guard.payload s.c s.p s.page s.i e.2 (Update.Guard.source j)
  built : Constructors f s j.own k v
  quiet : Update.Guard.Quiet f k
  drops : Update.Guard.Drops f s.c v j s.i
  concrete : Dispatch.Trace FlowMir.body_91 (s.input true true)
    (opened s.c s.p s.page ++ [.call TreeFlow.Site.pairCount [s.a.rd] (.word s.a.n),
      s.a.decideCall s.a.choice, s.a.readNumber, s.a.permission j.own] ++
      slotEvents s j.own s.a.choice k v) reply
  result : reply = success (.fields [j.reply.arg, TreeFlow.present k, v])

end TableApi.Pop

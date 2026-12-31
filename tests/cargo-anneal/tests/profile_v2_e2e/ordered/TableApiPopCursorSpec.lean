-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopLoopSpec

namespace TableApi.Pop
open Spec Dispatch Point

-- A fresh cursor owns an empty removal buffer. The path is a mutable
-- vector handle: descend fills it and mapParts consumes it, once.
def pathRef := Data.token 12
def handle := Data.token 13

def state (slot : Data) := Data.fields [slot, .vector [], .word 0, .word 0, absent, absent]

def cursor (c : Config) (root slot : Data) :=
  Data.fields [root, PlanDelete.allocator c, .token 5, .token 6, state slot, unit, unit, unit]

def tip (page : Data) (i n : Nat) := Data.fields [page, .word i, .word n]
def atLeaf (leaf : Data) := Data.fields [pathRef, leaf]

def fetch (c : Config) (p : Page) (out : Data) : Event :=
  ⟨.getPage, [PlanDelete.allocator c, number p, .tagged 0 []], out⟩

def toward (last : Bool) := Data.tagged (if last then 1 else 0) []

def descend (c : Config) (page : Data) (last : Bool) (out : Data) : List Event :=
  [⟨.makePath, [], pathRef⟩, ⟨.descend, [page, toward last, pathRef,
    .fields [PlanDelete.allocator c]], out⟩]

-- Check the actual assignment to state.position in the returning frame.
def Seek (c : Config) (root : Data) (last : Bool) (es : List Event) (out slot : Data) :=
  let initial : State := ⟨es.map Event.result, []⟩
  ∃ mid r, part .seekTo 11 0 (init [cursor c root absent, toward last]) initial =
      some (.pause 16 mid initial) ∧
    part .seekTo (Mir.code .seekTo).length 16 mid initial =
      some (.exit out r ⟨[], es.reverse⟩) ∧ r 1 = some (cursor c root slot)

def Starts (c : Config) (root : Data) :=
  Run .startMut (Update.loans c root) [] (cursor c root absent)

def Ready (c : Config) (p : Page) (sum n : Nat) (last : Bool) (page leaf : Data) :=
  let root := present (TreeFlow.header p sum n)
  Starts c root ∧
  Seek c root last (fetch c p (ok page) :: descend c page last (ok leaf))
    (ok unit) (present (atLeaf leaf)) ∧
  ∀ e, Seek c root last [fetch c p (err e)] (err e) absent ∧
    Seek c root last (fetch c p (ok page) :: descend c page last (err e)) (err e) absent

def pending (cur : Data) (last : Bool) : Event := ⟨.pending, [cur, toward last], unit⟩

def checked (cur : Data) (last found : Bool) : Event :=
  ⟨.ensureRow, [cur, toward last], ok (TreeFlow.boolean found)⟩

def select (last : Bool) := if last then Method.cutPrev else Method.cutNext

def Empty (c : Config) (last : Bool) :=
  let cur := cursor c absent absent
  Starts c absent ∧ Seek c absent last [] (ok unit) absent ∧
  Run .ensureRow [cur, toward last] [pending cur last] (ok (.word 0)) ∧
  Run (select last) [cur] [checked cur last false] (ok absent)

def inBounds (last : Bool) (i n : Nat) := if last then 0 < i else i < n

def Index (last : Bool) (i : Nat) := if last then i - 1 else i

def Taken (c : Config) (root : Data) (last : Bool) (page : Data) (i n : Nat)
    (hs : List Hop) :=
  let pos := atLeaf (tip page i n)
  let cur := cursor c root (present pos)
  let path := TreeFlow.Driver.path hs
  let events := fun out =>
    [checked cur last true, ⟨Service.mapParts, [pathRef, unit], path⟩, setup c root,
     ⟨Service.popLeaf, [Update.operation c root, page, path, .word (Index last i)], out⟩]
  Run .hasEntry [pos, toward last] [] (.test (inBounds last i n)) ∧
  Run .ensureRow [cur, toward last]
    [pending cur last, ⟨.hasEntry, [pos, toward last], .word 1⟩] (ok (.word 1)) ∧
  (∀ pair, Returns (select last) [cur] (events (ok pair)) (ok (present pair))) ∧
  (∀ e, Returns (select last) [cur] (events (err e)) (err e))

def pop (last : Bool) := if last then Method.writePopLast else Method.writePopFirst

def outer (name : Data) (c : Config) (root : Data) (last : Bool) :=
  let table := writeTable name c root
  let enter : Event := ⟨.newMut, Update.loans c root, handle⟩
  let seek := fun result => Event.mk .seek [handle, toward last] result
  let remove := if last then Service.removePrev else Service.removeNext
  (∀ out, Run (pop last) [table]
    [enter, seek (ok unit), ⟨remove, [handle], out⟩, merge] out) ∧
  (∀ e, Run (pop last) [table] [enter, seek (err e), merge] (err e))

def CursorLaw :=
  (∀ c p out, Run .seekFetch [.fields [PlanDelete.allocator c], number p] [fetch c p out] out) ∧
  (∀ h : Hop, Run .intoParts [h.entry] [] h.entry) ∧
  (∀ name c root last, outer name c root last) ∧
  (∀ c last, Empty c last) ∧
  (∀ c p sum n last page leaf, Ready c p sum n last page leaf) ∧
  ∀ c root last page i n hs, inBounds last i n → Taken c root last page i n hs

end TableApi.Pop

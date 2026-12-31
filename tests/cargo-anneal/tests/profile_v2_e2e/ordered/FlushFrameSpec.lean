-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BufferProgressSpec
import MultiFreeSpec
import TableApiBoundSpec

namespace TableProgress.Flush
open Spec Point TableApi
open Dispatch (Data unit width)
open TreeFlow (boolean num entryPair)
open TreeFlow.SpliceRun (Old path)

structure Owner where
  pool : Multi.Pool
  root : Data

def state (pos buffer : Data) (poison : Bool) := Data.fields
  [pos, .vector [], .word 0, boolean poison, absent, buffer]

def Owner.editor (a : Owner) (s : Data) := Data.fields
  [a.root, a.pool.allocator, .vector a.pool.retired, a.pool.tracker, s, unit, unit, unit]

def Owner.setup (a : Owner) (c : Config) : Event :=
  ⟨.newEdit, [a.root, a.pool.allocator, .vector a.pool.retired, a.pool.tracker],
    PlanDelete.helper c⟩

-- The old leaf is split at the gap. Moving a position out of the
-- cursor consumes the path and leaf, even if a later allocation fails.
structure Place where
  old : Old
  page : Bytes
  lo : Nat
  hi : Nat

def Place.leaf (p : Place) := Pop.tip (TreeFlow.immutable p.old.leaf p.page) p.lo p.hi
def Place.pos (p : Place) := present (.fields [Pop.pathRef, p.leaf])
def position : Option Place → Data
  | none => absent
  | some p => p.pos

def prior : Option Place → Data
  | none => absent
  | some p => present (.fields [path p.old.frames, num p.old.leaf])

def appendRows (a : Data) (i j : Nat) (back : Bool) : Event :=
  ⟨.extendLeaf, [Buffer.handle, a, Buffer.span i j, boolean back], unit⟩

def load (c : Config) (descending : Bool) : Option Place → List Event
  | none => []
  | some p =>
    let page := TreeFlow.immutable p.old.leaf p.page
    let a := PlanDelete.view c p.page
    let tail := [appendRows a p.lo p.hi true,
      ⟨.number, [page], num p.old.leaf⟩, ⟨.dropValue, [p.leaf], unit⟩,
      ⟨.mapParts, [Pop.pathRef, unit], path p.old.frames⟩]
    ⟨.pageBytes, [page], .page p.page⟩ :: ⟨.fixed, [], width c.keyWidth⟩ ::
    ⟨.fixed, [], width c.valueWidth⟩ ::
    ⟨.accessor, [.page p.page, width c.keyWidth, width c.valueWidth], a⟩ ::
    if descending then appendRows a 0 p.lo false :: tail else tail

structure Pending where
  descending : Bool
  opening : Data
  previous : Data
  edge : Entry
  count : Nat

def Pending.resume (r : Pending) :=
  if r.descending then r.previous else present (.bytes r.edge.1)

def Pending.body (r : Pending) := Data.fields
  [.tagged (if r.descending then 1 else 0) [], r.opening, r.resume, Buffer.handle, .word r.count]

def Pending.box (r : Pending) := Data.fields [.fields [r.body]]

def Pending.peek (r : Pending) := if r.descending then present (entryPair r.edge) else absent

def Pending.gap (r : Pending) : Gap Bytes :=
  if r.descending then .before r.edge.1 else .afterKey r.edge.1

def Ready (r : Pending) :=
  Run .buffered [r.body]
    (if r.descending then [⟨.bufferFront, [Buffer.handle], r.peek⟩] else []) r.peek

-- The helper holds two loans into the cursor. Preserve allocator and
-- tracker identity while writing back both the header and the free list.
structure Install where
  root : Data
  pages : List Data

def Owner.unchanged (a : Owner) : Install := ⟨a.root, a.pool.retired⟩

def Install.apply (u : Install) (a : Owner) : Owner :=
  ⟨{a.pool with retired := u.pages}, u.root⟩

inductive End where
  | rejected (reseek : Bool) (e : Data)
  | finished
  | moved (pos : Data)
  | denied (e : Data)

def End.reseek : End → Bool
  | .rejected q _ => q
  | .finished => false
  | _ => true

def End.install : End → Data
  | .rejected _ e => err e
  | _ => ok unit

def End.result : End → Data
  | .rejected _ e | .denied e => err e
  | _ => ok unit

def End.post (a : Owner) : End → Data
  | .rejected _ _ => a.editor (state absent absent true)
  | .moved pos => a.editor (state (present pos) absent false)
  | _ => a.editor (state absent absent false)

def End.after (a : Owner) (gap : Gap Bytes) (z : End) : List Event :=
  let cur := a.editor (state absent absent false)
  let reply := fun v => Data.fields [v, z.post a]
  match z with
  | .rejected _ _ => [⟨.taint, [cur], reply unit⟩]
  | .finished => []
  | .moved _ | .denied _ => [⟨.seek, [cur, offset gap], reply z.result⟩]

def dropBox (r : Pending) : Event := ⟨.dropBox, [r.box], unit⟩

def splice (c : Config) (p : Option Place) (n : Nat) (out : Data) (u : Install) : Event :=
  ⟨.spliceRun, [PlanDelete.helper c, prior p, Buffer.handle, .word n],
    .fields [out, u.root, .vector u.pages]⟩

def Applied (a : Owner) (u : Install) (c : Config) (p : Option Place) (r : Pending) (z : End) :=
  let frame := a.editor (state (position p) (present r.box) false)
  let next := u.apply a
  let tail := a.setup c :: splice c p r.count z.install u :: (z.after next r.gap ++ [dropBox r])
  Writes .flushInsert [frame, boolean z.reseek]
    (⟨.buffered, [r.body], r.peek⟩ :: (load c r.descending p ++ tail)) z.result (z.post next)

-- Neither path invokes a splice or consumes the current position.
def Idle (a : Owner) (pos : Data) (r : Pending) (reseek : Bool) :=
  let cur := a.editor (state pos absent false)
  let empty := { r with count := 0 }
  Writes .flushInsert [cur, boolean reseek] [] (ok unit) cur ∧
  Writes .flushInsert [a.editor (state pos (present empty.box) false), boolean reseek]
    [dropBox empty] (ok unit) cur ∧
  ∀ buffer, let old := a.editor (state pos buffer true)
            Writes .flushInsert [old, boolean reseek] [] (err (.tagged 4 [])) old

end TableProgress.Flush

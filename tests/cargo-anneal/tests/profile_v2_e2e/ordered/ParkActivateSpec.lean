-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkEndSpec
import FlushSeekSpec

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data unit)
open TreeFlow (boolean)
open Filter (side answer returned)

def flip : Scan.Side → Scan.Side
  | .front => .back
  | .back => .front

def gap (k : Endpoint Bytes) : Scan.Side → Gap Bytes
  | .front => lower k
  | .back => upper k

def stopped (b : Batch) (pending : Bool) := if pending then waiting b else idle b.bound

def land (pos : Data) := Flush.state pos absent false

def report (pos : Data) : Option Data → Data
  | none => ok (land pos)
  | some e => err e

-- The editor consumed by into_state is the one returned by the seek.
-- An error discards it without disturbing the parked end or its batch.
def Seek (a : Flush.Owner) (d : Scan.Side) (b : Batch) (pending : Bool)
    (other pos : Data) (failure : Option Data) :=
  let cur := stopped b pending
  let s := ends a d cur other absent false
  let g := gap b.bound d
  let v := land pos
  let fresh := a.editor (land absent)
  let after := a.editor v
  Run .intoState [after] [] v ∧
  Writes .seekEnd [s, side d] [grab .endRef s d cur,
    ⟨.seek, [fresh, offset g], returned (answer failure) after⟩,
    ⟨.intoState, [after], v⟩] (report pos failure) s

def opening (a after : Flush.Owner) (d : Scan.Side) (cur other saved settled : Data)
    (failure : Option Data) :=
  let s := ends a d cur other settled false
  let parked := ends after d cur saved absent failure.isSome
  [grab .endRef s d cur, grab .park s (flip d) (returned (answer failure) parked)]

def Activate (a after : Flush.Owner) (d : Scan.Side) (b : Batch) (other saved settled pos : Data) :=
  let cur := idle b.bound
  let old := ends a d cur other settled false
  let s := ends after d cur saved absent false
  let ready := ends a d (live (land pos)) other settled false
  Writes .activate [ready, side d] [grab .endRef ready d (live (land pos))] (ok unit) ready ∧
  Writes .activate [old, side d] (opening a after d cur other saved settled none ++
    [grab .seekEnd s d (ok (land pos)), grab .endRef s d cur, grab .endMut s d cur])
    (ok unit) (ends after d (live (land pos)) saved absent false) ∧
  ∀ pending e,
    let v := stopped b pending
    let old := ends a d v other settled false
    let fresh := ends after d v saved absent false
    Writes .activate [old, side d] (opening a after d v other saved settled (some e))
      (err e) (ends after d v saved absent true) ∧
    Writes .activate [old, side d] (opening a after d v other saved settled none ++
      [grab .seekEnd fresh d (err e)]) (err e) fresh

-- A byte match reattaches the indexes, marking guards detached. A
-- mismatch must drop the path, install the original bound and resolve
-- the stale image before seeking a second time. No third try is needed.
def compare (a after : Flush.Owner) (d : Scan.Side) (b : Batch) (other saved settled pos : Data)
    (same : Bool) :=
  let v := waiting b
  let s := ends after d v saved absent false
  opening a after d v other saved settled none ++ [grab .seekEnd s d (ok (land pos)),
    grab .endRef s d v, grab .endMut s d v, ⟨.matchesPage, [land pos, .page b.page], boolean same⟩]

def Repair (a after final : Flush.Owner) (d : Scan.Side) (b : Batch) (other saved settled pos : Data) :=
  let old := ends a d (waiting b) other settled false
  let temp := ends after d (idle .unbounded) saved absent false
  let reset := ends after d (idle b.bound) saved absent false
  let fresh := ends final d (idle b.bound) saved absent false
  let poisoned := ends final d (idle b.bound) saved absent true
  let restored := state pos b.indexes true false none
  let replace := grab .endMut temp d (idle .unbounded)
  let stale := compare a after d b other saved settled pos false ++
    [⟨.dropValue, [land pos], unit⟩, replace]
  let erase := fun v r => Event.mk .resolveBatch [reset, b.data] (returned v r)
  let retry := stale ++ [erase (ok unit) fresh]
  Writes .activate [old, side d] (compare a after d b other saved settled pos true ++ [replace])
    (ok unit) (ends after d (live restored) saved absent false) ∧
  (∀ e, Writes .activate [old, side d] (stale ++ [erase (err e) poisoned]) (err e) poisoned ∧
    Writes .activate [old, side d] (retry ++ [grab .seekEnd fresh d (err e)]) (err e) fresh) ∧
  ∀ next, Writes .activate [old, side d] (retry ++ [grab .seekEnd fresh d (ok (land next)),
      grab .endMut fresh d (idle b.bound)]) (ok unit) (ends final d (live (land next)) saved absent false)

-- Existence at either seek site, not an assumed returning recursive call.
def Resume (w : Scan.World) (pool : Multi.Pool) (h : Nat) (t : Option View) (sum : Nat)
    (b : Batch) (d : Scan.Side) (fault : Page → Data) :=
  let g := gap b.bound d
  let root := t.elim absent (fun tree => Flush.rootAt tree sum)
  let a : Flush.Owner := ⟨pool, root⟩
  ∃ es pos failure, Flush.Seek pool root g es (answer failure) pos ∧
    (∀ pending other, Seek a d b pending other pos failure) ∧
    match t with
    | none => es = [] ∧ pos = absent ∧ failure = none
    | some tree => ∃ z, Flush.Refocus w pool h tree sum g fault z ∧ z.result = answer failure

end TableProgress.Park

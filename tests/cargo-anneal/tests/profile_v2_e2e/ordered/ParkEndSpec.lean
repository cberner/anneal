-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkResolveSpec

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data unit)
open TreeFlow (boolean)
open Filter (side answer)

def ends (a : Flush.Owner) (d : Scan.Side) (cur other settled : Data) (lost : Bool) :=
  match d with
  | .front => range a cur other settled lost
  | .back => range a other cur settled lost

def grab (op : Service) (s : Data) (d : Scan.Side) (v : Data) : Event :=
  ⟨op, [s, side d], v⟩

def idle (k : Endpoint Bytes) := Data.tagged 0 [input false k]
def waiting (b : Batch) := Data.tagged 1 [b.data]
def live (v : Data) := Data.tagged 2 [v]

def Ends (a : Flush.Owner) (d : Scan.Side) (v other settled : Data) (lost : Bool) :=
  let s := ends a d v other settled lost
  Run .endRef [s, side d] [] v ∧ Run .endMut [s, side d] [] v ∧
    Run .rangePoisoned [s] [] (boolean lost) ∧
    Run .sound [s] [] (if lost then err Filter.previous else ok unit)

-- A cursor position is the gap before index i. At a leaf edge the
-- boundary is exclusive. Subtract one only at a nonzero back position.
structure Focus where
  path : Data
  pageId : Page
  image : Bytes
  i : Nat
  n : Nat
  key : Nat → Bytes
  boundary : Scan.Side → Bytes

-- The immutable reader contains the same bytes used for snapshots
-- and comparison. A different image changes the projected position.
def Focus.page (p : Focus) := TreeFlow.immutable p.pageId p.image

def Focus.leaf (p : Focus) := Pop.tip p.page p.i p.n

def Focus.pos (p : Focus) := present (.fields [p.path, p.leaf])

def Focus.included (p : Focus) : Scan.Side → Bool
  | .front => decide (p.i < p.n)
  | .back => decide (0 < p.i)

def Focus.index (p : Focus) : Scan.Side → Nat
  | .front => p.i
  | .back => p.i - 1

def Focus.bound (p : Focus) (d : Scan.Side) : Endpoint Bytes :=
  if p.included d then .included (p.key (p.index d)) else .excluded (p.boundary d)

def Focus.access (p : Focus) (d : Scan.Side) : Event :=
  if p.included d then ⟨.keyData, [p.leaf, .word (p.index d)], .bytes (p.key (p.index d))⟩
  else ⟨.boundaryKey, [p.leaf, side d], .bytes (p.boundary d)⟩

def state (pos : Data) (ids : List Nat) (detached lost : Bool) (rewrite : Option Data) :=
  Data.fields [pos, .vector (ids.map Data.word), boolean detached, boolean lost,
    rewrite.elim absent present, absent]

def Bound (p : Focus) (d : Scan.Side) := ∀ ids detached lost rewrite,
  Returns .parkBound [state p.pos ids detached lost rewrite, side d] [p.access d]
    (input false (p.bound d))

def Parked (a : Flush.Owner) (d : Scan.Side) (other settled : Data) (lost : Bool) :=
  (∀ r : Rest, let s := ends a d r.data other absent lost
               Writes .park [ends a d r.data other settled lost, side d]
                 [grab .endMut s d r.data] (ok unit) s) ∧
  ∀ detached poison,
  let v := state absent [] detached poison none
  let edge := input false .unbounded
  let s := ends a d (live v) other absent lost
  Run .parkBound [v, side d] [] edge ∧
  Writes .park [ends a d (live v) other settled lost, side d]
    [grab .endMut s d (live v), grab .parkBound v d edge, grab .endMut s d (live v),
      ⟨.drainFreed, [Flush.tree a], unit⟩] (ok unit)
      (ends (drained a) d (idle .unbounded) other absent lost)

-- with_live_cursor replaces the end with an empty parked placeholder.
-- Its callback can poison the range. Reinstall the returned state and
-- drain the release queue even when the callback fails.
def work (a : Flush.Owner) (u : Flush.Install) (d : Scan.Side) (v other : Data) (op : Service)
    (out next : Data) (lost : Bool) (settled : Data := absent) : List Event :=
  let s := ends a d (live v) other settled false
  let empty := idle .unbounded
  let b := u.apply a
  let temp := ends b d empty other settled lost
  [grab .endMut s d (live v), ⟨op, [a.editor v], Filter.returned out (b.editor next)⟩,
    ⟨.intoState, [b.editor next], next⟩,
    grab .endMut temp d empty, ⟨.drainFreed, [Flush.tree b], unit⟩]

def savedEnd (p : Focus) (d : Scan.Side) (ids : List Nat) :=
  if ids.isEmpty then idle (p.bound d) else waiting ⟨p.bound d, p.image, ids⟩

def Saved (a : Flush.Owner) (p : Focus) (d : Scan.Side) (ids : List Nat)
    (detached : Bool) (other settled : Data) (rewrite : Option Data) (failure : Option Data)
    (u : Flush.Install) :=
  let v := state p.pos ids detached false rewrite
  let moved := state p.pos [] detached false rewrite
  let s := ends a d (live v) other absent false
  let take := if ids.isEmpty then [] else [Event.mk .toArc [p.page] (.page p.image)]
  let stop := if rewrite.isSome then answer failure else ok unit
  let closed := state absent [] detached failure.isSome none
  let splice := if rewrite.isSome then
      work a u d moved other .splice stop closed failure.isSome else []
  let b := if rewrite.isSome then drained (u.apply a) else a
  let slot := if rewrite.isSome then live closed else live moved
  let es := [grab .endMut s d (live v), grab .parkBound v d (input false (p.bound d))] ++
    take ++ splice ++ [grab .endMut (ends b d slot other absent (rewrite.isSome &&
      failure.isSome)) d slot, ⟨.drainFreed, [Flush.tree b], unit⟩]
  Writes .park [ends a d (live v) other settled false, side d] es stop
    (ends (drained b) d (savedEnd p d ids) other absent (rewrite.isSome && failure.isSome))

end TableProgress.Park

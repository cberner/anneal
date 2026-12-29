-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanStateSpec

namespace Scan
open Spec

variable {w : World} {log : History}

-- Inspect the call boundary before running its callee. An empty root
-- would hide a bound swap in the final result. A failed seek would also
-- hide a missing reset, since the error path sets the flag again.
def firstCall (w : World) (m : Method) (args : List Data) :
    Option (Method × List Data × List Data) := do
  let (s, .invoke f) ← step w m 0 (start m args) | none
  some (f.method, f.args, ← outputs s (observe 1 args))

theorem pass_bounds (w : World) (a b : Endpoint Bytes) :
    firstCall w .rangeBounds [table none, bound a, bound b] =
      some (.fromBounds, [bound a, bound b, absent, .resolver, .hint], []) :=
  rfl

def seekArgs (p : Page) (old : Data) (g : Gap Bytes) :=
  [Data.shared (.number p), .mutable (.frames []), .mutable old,
    .mutable .resolver, .mutable .hint, .shared (gap g)]

theorem reset_before_read (w : World) (p : Page) (path : List Frame)
    (old : Data) (failed : Bool) (g : Gap Bytes) :
    firstCall w .seek [.mutable (cursorValue p path old failed), gap g] =
      some (.seekBody, seekArgs p old g, [cursorValue p [] old false]) :=
  rfl

theorem new_cursor (p : Page) :
    Trace w .newCursor [.number p, .resolver, .hint] log log (fresh p) [] :=
  .done rfl

theorem branch (f : Frame) :
    Trace w .branch [.page f.page, .bits f.child] log log (frame f) [] :=
  .done rfl

theorem is_next (d : Side) :
    Trace w .isNext [side d] log log (match d with
      | .front => .bits 1
      | .back => .bits 0) [] := by
  cases d <;> exact .done rfl

theorem check_cursor (root : Page) (x : Focus) :
    Trace w .check [.shared (cursor root x)] log log (ok unit) [] :=
  .done rfl

theorem latch_ok (cur out : Data) :
    Trace w .latch [.mutable cur, ok out] log log (ok out) [cur] :=
  .done rfl

theorem latch_failure (root p : Page) (path : List Frame) (leaf : Data) :
    Trace w .latch [.mutable (cursorValue root path leaf false), err (.failure p)]
      log log (err (.failure p)) [cursorValue root path leaf true] :=
  .done rfl

theorem empty_range :
    Trace w .empty [.resolver, .hint] log log empty [] :=
  .done rfl

theorem close (root a b left right : Data) :
    Trace w .close [.mutable (range root a b left right false)] log log
      unit [closed a b] :=
  .done rfl

theorem number (p : Page) (x : Focus) :
    Trace w .number [.shared (cursor p x)] log log (.number x.tip.page) [] :=
  .done rfl

theorem cursor_position (p : Page) (x : Focus) :
    Trace w .position [.shared (cursor p x)] log log (.bits x.tip.pos) [] :=
  .done rfl

def selected : Side → Data → Data → Data
  | .front, a, _ => a
  | .back, _, b => b

def slotField : Side → Nat
  | .front => 5
  | .back => 6

theorem read_slot (d : Side) (p a b left right : Data) :
    Trace w .slot [.shared (range p a b left right false), side d] log log
      (.shared (selected d left right)) [] := by
  cases d <;> exact .done rfl

theorem opposite (d : Side) (p a b left right : Data) :
    Trace w .opposite [.shared (range p a b left right false), side d] log log
      (.shared (selected d right left)) [] := by
  cases d <;> exact .done rfl

theorem slot_mut (d : Side) (p a b left right : Data) :
    let v := range p a b left right false
    Trace w .slotMut [.mutable v, side d] log log
      (.alias ⟨1001, [slotField d]⟩) [v] := by
  cases d <;> exact .done rfl

theorem active_mut (cur : Data) :
    Trace w .activeMut [.mutable (active cur)] log log
      (present (.alias ⟨1001, [0]⟩)) [active cur] :=
  .done rfl

theorem cursor_mut_front (p a b cur right : Data) :
    let v := range p a b (active cur) right false
    Trace w .cursorMut [.mutable v, side .front] log log
      (.alias ⟨1001, [5, 0]⟩) [v] :=
  .call (slot_mut .front p a b (active cur) right) rfl
    (.call (active_mut cur) rfl (.done rfl))

theorem cursor_mut_back (p a b left cur : Data) :
    let v := range p a b left (active cur) false
    Trace w .cursorMut [.mutable v, side .back] log log
      (.alias ⟨1001, [6, 0]⟩) [v] :=
  .call (slot_mut .back p a b left (active cur)) rfl
    (.call (active_mut cur) rfl (.done rfl))

theorem read_active (cur : Data) :
    Trace w .active [.shared (active cur)] log log (present (.shared cur)) [] :=
  .done rfl

theorem read_exhausted :
    Trace w .active [.shared exhausted] log log absent [] :=
  .done rfl

theorem read_pending :
    Trace w .pending [.shared pending] log log (.bits 1) [] :=
  .done rfl

theorem not_pending (cur : Data) :
    Trace w .pending [.shared (active cur)] log log (.bits 0) [] :=
  .done rfl

-- Inspect both sides at their first seek. Supply the proved outputs of
-- slot and new_cursor but leave the branch on the endpoint to initSide.
-- ScanInit proves the complete calls with their actual return states.
def initialSeek (w : World) (p : Page) (a b : Endpoint Bytes) (d : Side) :
    Option (Method × List Data) := do
  let input := opened p a b .pending .pending
  let args := [Data.mutable input, side d]
  let (s, .invoke read) ← step w .initSide 0 (start .initSide args) | none
  let .slot := read.method | none
  let t ← resume s read (.shared pending) []
  let (u, .invoke make) ← step w .initSide read.pc t | none
  let .newCursor := make.method | none
  let v ← resume u make (fresh p) []
  let (_, .invoke seek) ← step w .initSide make.pc v | none
  some (seek.method, seek.args)

theorem initial_front (w : World) (p : Page) (a b : Endpoint Bytes) :
    initialSeek w p a b .front = some (.seek, [.mutable (fresh p), gap (lower a)]) := by
  cases a <;> rfl

theorem initial_back (w : World) (p : Page) (a b : Endpoint Bytes) :
    initialSeek w p a b .back = some (.seek, [.mutable (fresh p), gap (upper b)]) := by
  cases b <;> rfl

end Scan

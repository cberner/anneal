-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplayDevice
import TakePlan
import MirEvidenceBuddyMir

namespace MVCC.BitRun
open MirEvidenceBuddyMir BitmapOps TakePlan TypedCalls
open ControllerPath (Instruction Run decisions)

-- The search returns an Option index. Follow the actual copies of
-- its payload, including the separate local passed to set and the
-- local packed into the return. A set records the index it received.
structure State where
  found : Option (Option Nat)
  tried : Option (Option Nat)
  tag : Option Nat
  index : Nat → Option Nat
  written : Option Nat
  reply : Option (Option Nat)

def begin : State := ⟨none, none, none, fun _ => none, none, none⟩

def State.copy (s : State) (i : Nat) (v : Option Nat) : Option State :=
  v.map fun k => { s with index := fun j => if j = i then some k else s.index j }

def scalar (s : State) : MirView.Input → Option Nat
  | .move ⟨6, []⟩ => s.tag
  | _ => none

def step (result : Option Nat) (s : State) : Instruction → Option State
  | .edge (.call ⟨"tree_store::page_store::bitmap::BtreeBitmap::find_first_unset", _⟩
      [.move ⟨5, []⟩] 4 _) => some { s with found := some result }
  | .edge (.call ⟨"core::ops::Try::branch", _⟩ [.move ⟨4, []⟩] 3 _) =>
    s.found.map fun v => { s with found := none, tried := some v }
  | .statement (.assign ⟨6, []⟩ (.tag ⟨3, []⟩)) =>
    s.tried.map fun v => { s with tag := some (if v.isSome then 0 else 1) }
  | .statement (.assign ⟨10, []⟩ (.use (.copy ⟨3, [.variant 0, .field 0 _]⟩) true)) =>
    s.copy 10 s.tried.join
  | .statement (.assign ⟨2, []⟩ (.use (.copy ⟨10, []⟩) true)) => s.copy 2 (s.index 10)
  | .statement (.assign ⟨13, []⟩ (.use (.copy ⟨2, []⟩) true)) => s.copy 13 (s.index 2)
  | .statement (.assign ⟨14, []⟩ (.use (.copy ⟨2, []⟩) true)) => s.copy 14 (s.index 2)
  | .edge (.call ⟨"tree_store::page_store::bitmap::BtreeBitmap::set", _⟩
      [.move ⟨12, []⟩, .move ⟨13, []⟩] 11 _) =>
    (s.index 13).map fun i => { s with written := some i }
  | .statement (.assign ⟨0, []⟩ (.aggregate "core::prelude::v1::Some" _ [.move ⟨14, []⟩])) =>
    (s.index 14).map fun i => { s with reply := some (some i) }
  | .edge (.call ⟨"core::ops::FromResidual::from_residual", _⟩ [.move ⟨9, []⟩] 0 _) =>
    match s.tried with
    | some none => some { s with reply := some none }
    | _ => none
  | .edge (.call ..) | .statement (.assign ⟨_, _ :: _⟩ _) => none
  | _ => some s

def device (result : Option Nat) : MirEval.Device State :=
  ⟨scalar, fun _ op s => step result s op⟩

def phase (s : State) :=
  if s.written.isSome then 2 else if s.found.isSome || s.tried.isSome then 1 else 0

inductive Op where
  | search
  | mark
  | mismatch
  | other

def classify : Flow.Event → Op
  | .call 0 _ [.input 1] => .search
  | .call 4 _ [.input 1, .field (.result 1) 0] => .mark
  | .call 0 _ _ | .call 4 _ _ => .mismatch
  | _ => .other

def monitor (result : Option Nat) (s : Nat) (e : Flow.Event) : Option Nat :=
  match classify e with
  | .search => if s = 0 then some 1 else none
  | .mark => if s = 1 ∧ result.isSome then some 2 else none
  | .mismatch => none
  | .other => some s

def input (result : Option Nat) :=
  ReplayDevice.actual (device result) phase (monitor result) begin

def path (result : Option Nat) : List Nat := [if result.isSome then 0 else 1]

abbrev Answer := Grid × Option Nat

def output (a : Grid) (z d : Nat) : Option Nat → Answer
  | none => (a, none)
  | some i => (BitmapOps.put a ⟨z, i, d⟩ true, some i)

def display (a : Grid) (z d : Nat) (levels : Levels) : Nat → Answer
  | 1 => (a, probe a z d levels)
  | 2 => output a z d (probe a z d levels)
  | _ => (a, none)

def bit (z d : Nat) (levels : Levels) (s : Answer) (e : Flow.Event) :=
  match classify e with
  | .search => some (s.1, probe s.1 z d levels)
  | .mark => s.2.map fun i => output s.1 z d (some i)
  | .mismatch => none
  | .other => some s

-- A log must agree with the search on this particular grid. In
-- particular, an index copied to the caller also names the updated
-- bit, and a miss executes without any write.
structure Observed (a : Grid) (z d : Nat) (levels : Levels) (t : Call)
    (result : Option Nat) (vs : List ControllerPath.Visit) (s : ReplayDevice.Tracked State) :
    Prop where
  searched : result = probe a z d levels
  checked : TypedPath.Checked body_takeBit BuddyMir.takeBit (input result vs s) t
  raw : Run body_takeBit (device result).machine (some 0) begin vs s.data
  only : ∀ ws y, Run body_takeBit (device result).machine (some 0) begin ws y →
    ws = vs ∧ y = s.data
  choices : decisions vs = path result
  reply : s.data.reply = some result
  written : s.data.written = result
  frame : MirView.Frame (input result vs s).op (fun x => display a z d levels (phase x.data))
    (bit z d levels)
  final : display a z d levels (phase s.data) = output a z d result

def Seen (a : Grid) (z d : Nat) (levels : Levels) (t : Call) :=
  ∃ vs s, Observed a z d levels t (probe a z d levels) vs s

def Law :=
  ∀ a z d levels,
    let result := probe a z d levels
    (∃ t, Uses body_takeBit (path result) t) ∧
    ∀ t, Uses body_takeBit (path result) t ↔
      Seen a z d levels t ∧
      ReaderFrames.Completed t (bit z d levels) (a, none) (output a z d result)

end MVCC.BitRun

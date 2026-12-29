-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditLayerSpec

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
namespace Case

variable {σ : Type}

-- Compare the register after each core call with the projection.
noncomputable def core (w : Case σ) (x y : σ) (t : Regs) :=
  match w.e.active x with
  | some f =>
    match activeFrameBody w.e.program f with
    | some b =>
      match b.basicBlocks[f.blockIdx]? with
      | some bb =>
        match bb.terminator with
        | .coreCall _ _ ⟨dst, []⟩ (some _) .unreachable =>
          match t dst with
          | some v => matchesData (w.view.abi.reg y dst) v
          | none => false
        | .coreCall .. => false
        | _ => true
      | _ => false
    | _ => false
  | _ => false

-- Keep the physical transitions. Use them for both the transaction
-- and the constructor logs, never separate paths for each.
noncomputable def trail (w : Case σ) (d : Nat) :
    Nat → σ → Option (σ × List (σ × σ))
  | 0, _ => none
  | n + 1, x =>
    match EditCheck.proceed w.e w.f x with
    | none => none
    | some y =>
      if Nat.beq (w.e.depth y) d then some (y, [(x, y)])
      else if d < w.e.depth y then
        match trail w d n y with
        | some (z, path) => some (z, (x, y) :: path)
        | none => none
      else none

-- A move into a call counts as a drop only for an actual release
-- service. Use the same renumbering and link table as the controller.
def isRelease (fixed : Bool) (raw : Nat) :=
  let i := port raw (if fixed then wordPorts else bytePorts)
  match Direct.Calls.lookup i (Direct.Calls.links (!fixed)) with
  | some .release => true
  | _ => false

-- Inspect the place before moving it into a release call or
-- dropping it at the terminator.
noncomputable def discards (w : Case σ) (z : σ) (v : Data) :=
  match w.e.active z with
  | some f =>
    match f.sysrootOp?, activeFrameBody w.e.program f with
    | none, some b =>
      match b.basicBlocks[f.blockIdx]? with
      | some bb =>
        match bb.terminator with
        | .call raw [.move p] ⟨_, []⟩ (some _) .unreachable =>
          match w.view.abi.args z [.move p] with
          | some values =>
            isRelease w.fixed raw &&
              Nat.beq f.stmtIdx bb.statements.length && compare values [v]
          | none => false
        | .drop p _ .unreachable =>
          match w.view.abi.args z [.move p] with
          | some values =>
            Nat.beq f.stmtIdx bb.statements.length && compare values [v]
          | none => false
        | _ => false
      | none => false
    | _, _ => false
  | none => false

end Case

namespace Worker

-- The controller law consumes events via Take. Also reject a
-- mismatched schedule in the execution check itself.
def expected (id : Nat) (inputs : List Data) (label : Nat) (xs : List Data) :=
  Nat.beq id label && compare inputs xs

-- A raw MIR call uses the numbering of the combined capture.
-- Follow the same checked table used to decode the controller.
def invokes (fixed : Bool) (label raw : Nat) :=
  let i := port raw (if fixed then wordPorts else bytePorts)
  match Direct.Calls.lookup i (Direct.Calls.links (!fixed)) with
  | some .finish => Nat.beq label Site.finish
  | some target =>
    match Direct.site target with
    | some id => Nat.beq label id
    | none => false
  | none => false

-- Both finish logs consist only of calls. Reject every unknown
-- event, even when it occurs at the same point in both lists.
def events : List Event → List Event → Bool
  | [], [] => true
  | .call i xs v :: es, .call j ys u :: fs =>
    expected i (v :: xs) j (u :: ys) && events es fs
  | _, _ => false

end Worker
end EditCheck

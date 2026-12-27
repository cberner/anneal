-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.Framework.Instances

namespace BuildServices
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩
def zero := AllocByte.init 0 none
def blank (n : Nat) := List.replicate n zero

noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | _ => []

noncomputable def item (b : Body) (slot : Nat) (v : Val) :=
  match Trusted.MirSemantics.getElem? b.locals 1 with
  | some (.struct_ _ fields) =>
    match Trusted.MirSemantics.getElem? fields slot with
    | some (.vec ty) => encode ty v
    | _ => []
  | _ => []

noncomputable def child (i : Nat) : Val :=
  .tuple [.tuple [.scalar ⟨.i32, false, 0⟩, .scalar ⟨.i32, false, BitVec.ofNat 128 i⟩,
    .scalar ⟨.i8, false, 0⟩], .scalar ⟨.i128, false, BitVec.ofNat 128 (i + 8)⟩]

def token (i : Nat) := Val.bytes (AllocByte.init (UInt8.ofNat i) none :: blank 47)

-- Match the full image, including length and absence of provenance.
def sameBytes : List AllocByte → List AllocByte → Bool
  | [], [] => true
  | .init x none :: xs, .init y none :: ys => x == y && sameBytes xs ys
  | _, _ => false

noncomputable def image (m : MemoryState) (id : Nat) (expected : List AllocByte) : Bool :=
  match findAllocation id m.allocations with
  | some a => a.live && sameBytes a.bytes expected
  | none => false

abbrev Reply := Body → MemoryState → Nat → Nat → List Val → Option Val

-- Supply the checked service identity and the number of earlier
-- successful service calls. A normal return must consume the entire
-- script. No ordinary step advances the service counter.
private noncomputable def serve (reply : Reply) (p : Program) (b : Body)
    (s next : State) (issued : Nat) : StepResult State TerminalOut :=
  match next.frames with
  | f :: caller :: rest =>
    match extractImmediateArgs ((f.locals.drop 1).take b.argumentCount) with
    | some vs =>
      match reply b next.mem issued f.defId vs with
      | some v =>
        evalReturnToCallerV2 p b ⟨[], .return_, false⟩
          { f with locals := [.immediate (some v)] } caller rest next.mem s.callerMem
      | none => .fault .unsupported
    | none => .fault .unsupported
  | _ => .fault .unsupported

noncomputable def run (reply : Reply) (count : Nat) (p : Program) :
    Nat → State → Nat → StepResult State TerminalOut
  | 0, s, _ => .step s
  | n + 1, s, issued =>
    match startStubCallV2 p s with
    | none =>
      match evalStepV2 p s with
      | .step t => run reply count p n t issued
      | .done out => if Nat.beq issued count then .done out else .fault .unsupported
      | .fault k => .fault k
    | some (b, .step next) =>
      match serve reply p b s next issued with
      | .step t => run reply count p n t (issued + 1)
      | _ => .fault .unsupported
    | _ => .fault .unsupported

end BuildServices

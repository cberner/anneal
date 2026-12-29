-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnFrameSpec

namespace Update.Machine.Caller.ReturnSlot
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow Public PageLog

-- Read the register before any attempt to return from this frame.
-- Failure to fetch its type or value supplies no return observation.
noncomputable def localZero (f : FrameState) (m : MemoryState)
    (ty : MirTy) : Except FaultKind Val :=
  match Trusted.MirSemantics.getElem? f.locals 0 with
  | some (.immediate (some v)) => .ok v
  | some (.immediate none) | some .dead | some (.partialTuple _)
  | some (.movedEnumDiscr _) => .error .undefined
  | some (.indirect p) =>
    match loadIndirectV2 m ty p with
    | .ok (some v) => .ok v
    | .ok none => .error .undefined
    | .error k => .error k
  | none => .error .unsupported

noncomputable def read (f : FrameState) (m : MemoryState) (cm : CallerMemory)
    (b : Body) : Option Out :=
  match Trusted.MirSemantics.getElem? b.locals 0 with
  | none => none
  | some ty =>
    match localZero f m ty with
    | .error _ => none
    | .ok v => some ⟨v, extractReturnMemoryV2 cm m f.locals⟩

-- A TB read may change the state. Retire the frame in that state
-- before selecting the allocations visible to the caller.
noncomputable def readTb (f : FrameTb) (s : StateTb) (b : Body) : Option Out :=
  match Trusted.MirSemantics.getElem? b.locals 0 with
  | none => none
  | some ty =>
    match tbReadRetLocal s ty f with
    | .error _ => none
    | .ok (v, _, s') =>
      match tbExitFrameAndClean s' f.frameId f.frame.locals with
      | .error _ => none
      | .ok t => some ⟨v, extractReturnMemoryV2 t.callerMem t.mem f.frame.locals⟩

noncomputable def plain (p : Program) (s : State) : Option Out :=
  match s.frames with
  | [f] => (activeFrameBody p f).bind (read f s.mem s.callerMem)
  | _ => none

noncomputable def tagged (p : Program) (s : StateTb) : Option Out :=
  match s.frames with
  | [f] => (activeFrameBody p f.frame).bind (readTb f s)
  | _ => none

inductive Installed (id : Nat) : {σ : Type} → Engine σ → (σ → Option Out) → Prop where
  | ordinary : Installed id (sequential id) (plain (sequential id).program)
  | borrows : Installed id (Machine.borrows id) (tagged (Machine.borrows id).program)

-- No premise about how this state terminates. A successful execution
-- from this point forces a return with these exact bytes and value.
def Law :=
  ∀ (id : Nat) (σ : Type) (e : Engine σ) (slot : σ → Option Out),
    Installed id e slot →
    ∀ h z out, ReturnsAt e id z → e.depth z = 1 →
      Run e h (.done (.returned out)) z →
        e.tick z = .done (.returned out) ∧ slot z = some out

-- Check the register and root at the reached instruction. The rule
-- neither asserts termination nor requires a successful slot read.
-- Use with Memory.view, which decodes the header of the original
-- receiver and the guard payload in the extracted memory.
def Frame {σ τ : Type} (e : Engine σ) (a : Adapter σ τ) (id : Nat)
    (m : Call.Method) (entry : σ → Prop) (reader : σ → Option Out) :=
  FrameRules e a id m m.outer entry fun x z t v =>
    Memory.first e id z = false ∧
    ∀ obs, reader z = some obs →
      a.held obs.callerMem = a.state x ∧ a.abi.returned obs = some v ∧
      a.abi.header obs.callerMem = Dispatch.read t Public.slot

-- A witness on the very invocation, including the final frame and
-- both components of its raw output before the machine returns.
def AtReturn {σ : Type} (id : Nat) (e : Engine σ) (reader : σ → Option Out)
    (h : Handler σ) (query : Query) (out : Out) :=
  ∃ start z, e.boot query = .ok start ∧ Past e (serve e h) start z ∧
    ReturnsAt e id z ∧ e.depth z = 1 ∧ reader z = some out ∧
    e.tick z = .done (.returned out)

end Update.Machine.Caller.ReturnSlot

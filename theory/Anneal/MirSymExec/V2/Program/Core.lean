-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Option
public import Anneal.MirSymExec.V2.Program.Control

public section

/-!
# Shared tag reads and integer conversion

Use the value borrowed by the receiver as a hint for a tag read. The
memory may have changed. Each proposed result must be justified by the
actual core call in the current state, including its memory effect.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

/-- `Option` uses either a dedicated scalar payload or a captured enum. -/
@[expose] def optionTag : Val → Option Bool
  | .optionVal opt => some opt.isSome
  | .adtVal i _ => some (Nat.beq i 1)
  | _ => none

@[expose] def resultTag : Val → Option Bool
  | .adtVal i _ => some (Nat.beq i 0)
  | _ => none

@[expose] def tagChoice (tag : Val → Option Bool) (negate : Bool)
    (last : Option Val) : Option (Plan Val) :=
  match last.bind tag with
  | some t => some (.leaf (.bool (if negate then !t else t)))
  | none => none

/-- For an unsigned narrowing conversion, split on the target modulus.
Keep both the typed Ok payload and the captured conversion error. -/
@[expose] noncomputable def tryChoice (w : IntWidth)
    (args : List (MirTy × Val)) (ty : MirTy) : Option (Plan Val) :=
  match args, ty with
  | [(_, .scalar a)], .adtEnum _ [_, .struct_ _ [.struct_ _ [.enum e]]] =>
    let n := a.bits.toNat
    some (.branch (decide (n < intWidthModulus w))
      (.leaf (.adtVal 0 (.tuple [scalarResult w n])))
      (.leaf (.adtVal 1 (.tuple [.tuple [.enumVal e 2]]))))
  | _, _ => none

/-- Project bytes without splitting a symbolic list into cases. This
only predicts the result. A proof using it must establish that the real
call accepted every element as a byte. In particular, the default for
a nonscalar can never justify a successful conversion. -/
@[expose] def byteHint : Val → UInt8
  | .scalar x => UInt8.ofNat x.bits.toNat
  | _ => 0

@[expose] noncomputable def choices (op : CoreCallOp) (last : Option Val)
    (args : List (MirTy × Val)) (ty : MirTy) : Option (Plan Val) :=
  match op with
  | .optionIsSome _ => tagChoice optionTag false last
  | .optionIsNone _ => tagChoice optionTag true last
  | .resultIsOk _ _ => tagChoice resultTag false last
  | .resultIsErr _ _ => tagChoice resultTag true last
  | .resultUnwrap _ _ =>
    match args with
    | [(_, .adtVal 0 (.tuple [v]))] => some (.leaf v)
    | _ => none
  | .intTryFrom _ false w false => tryChoice w args ty
  | .intFrom _ false w false =>
    match args with
    | [(_, .scalar sv)] => some (.leaf (.scalar ⟨w, false, sv.bits⟩))
    | _ => none
  | .intFromLeBytes w false =>
    match args with
    | [(_, .array vs)] =>
      some (.leaf (scalarResult w (natOfLeBytes (vs.map byteHint))))
    | _ => none
  | .intToLeBytes w _ =>
    match args with
    | [(_, .scalar sv)] =>
      let bytes := encodeUInt .little w.byteSize sv.bits.toNat
      some (.leaf (.array (bytes.map (fun b =>
        .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩))))
    | _ => none
  | _ => none

@[expose] noncomputable def coreOutcome (b : Body) (m : MemoryState)
    (op : CoreCallOp) (vs : List (MirTy × Val)) (ty : MirTy) :
    CoreCallOutcome :=
  match op with
  | .memSizeOfVal _ | .memAlignOfVal _ | .optionUnwrap _ | .tryBranchOption _
  | .ptrReadUnaligned _ _ | .neonLd1 _ =>
    execCoreCallOpInBodyOutcome b m op vs ty
  | _ => execCoreCallOpWithMemOutcome m op vs ty

@[expose] def propose (m : MemoryState) (actual : CoreCallOutcome) :
    Option (Plan Val) → Plan CoreCallOutcome
  | none => .leaf actual
  | some t =>
    t.bind (fun v => .predict actual (.ok v m))

theorem propose_sound (m : MemoryState) (actual : CoreCallOutcome)
    (guess : Option (Plan Val)) : (propose m actual guess).Represents actual := by
  cases guess with
  | none => exact Plan.represents_leaf _
  | some t =>
    induction t with
    | leaf _ => exact Plan.represents_predict _ _
    | stuck => exact Plan.represents_stuck _
    | require _ _ ih => exact Plan.represents_require (fun _ => ih)
    | branch b _ _ ht he =>
      intro post h
      cases b with
      | true => exact ht post h
      | false => exact he post h

@[expose] noncomputable def core (b : Body) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (last : Option Val)
    (op : CoreCallOp) (args : List Operand) (id : LocalId)
    (t : BasicBlockId) : Plan Transition :=
  if !coreCallOperandsAdmittedV2 f.locals op args ⟨id, []⟩ then .stuck
  else
    match Trusted.MirSemantics.getElem? b.locals id with
    | none => .stuck
    | some ty =>
      match evalArgOperandsV2 b.locals f.locals m args with
      | .error _ => .stuck
      | .ok (vs, ls, m₁) =>
        match Trusted.MirSemantics.getElem? ls id with
        | some (.immediate _) =>
          (propose m₁ (coreOutcome b m₁ op vs ty) (choices op last vs ty)).bind
            (fun result =>
              match result with
              | .ok v m₂ =>
                (write ls m₂ id ty v).bind (fun w =>
                  match w with
                  | .error _ => .stuck
                  | .ok (ls', m₃) =>
                    .leaf (jumpToBlock { f with locals := ls' } m₃ cm t))
              | _ => .stuck)
        | _ => .stuck

theorem core_sound (p : Program) (b : Body) (bb : BasicBlock) (f : FrameState)
    (m : MemoryState) (cm : CallerMemory) (last : Option Val)
    (op : CoreCallOp) (args : List Operand) (id : LocalId)
    (t : BasicBlockId) (uw : UnwindAction)
    (h : bb.terminator = .coreCall op args ⟨id, []⟩ (some t) uw) :
    (core b f m cm last op args id t).Represents
      (evalTerminatorV2 b bb f m cm p.panicStrategy p.hasLocalPanicHandler
        p.overflowChecks) := by
  unfold core
  cases ha : coreCallOperandsAdmittedV2 f.locals op args ⟨id, []⟩ with
  | false => exact Plan.represents_stuck _
  | true =>
    rw [ite_bool_false (b := !true) rfl]
    cases ht : Trusted.MirSemantics.getElem? b.locals id with
    | none => exact Plan.represents_stuck _
    | some ty =>
      dsimp only
      cases he : evalArgOperandsV2 b.locals f.locals m args with
      | error _ => exact Plan.represents_stuck _
      | ok r =>
        let ⟨vs, ls, m₁⟩ := r
        dsimp only
        cases hs : Trusted.MirSemantics.getElem? ls id with
        | none => exact Plan.represents_stuck _
        | some sl =>
          cases sl with
          | immediate _ =>
            apply Plan.represents_bind (propose_sound _ _ _)
            cases hr : coreOutcome b m₁ op vs ty with
            | ok v m₂ =>
              apply Plan.represents_bind (write_sound ls m₂ id ty v)
              cases hw : writePlaceDestV2 ls m₂ (.local id) ty v with
              | error _ => exact Plan.represents_stuck _
              | ok w =>
                let ⟨ls', m₃⟩ := w
                have hw' : writePlaceV2 b.locals ls m₂ ⟨id, []⟩ ty v =
                    .ok (ls', m₃) := hw
                have ha' : (!(Place.mk id []).projection.isEmpty ||
                    !coreCallOperandsAdmittedV2 f.locals op args ⟨id, []⟩) =
                    false := by rw [ha]; rfl
                simp only [evalTerminatorV2, h, ite_bool_false ha', ht, he, hs]
                change Plan.Represents (match coreOutcome b m₁ op vs ty with
                  | .fault k => StepResult.fault k
                  | .panicked =>
                    evalSingleFrameUnwindPanicV2 b { f with locals := ls }
                      m₁ cm p.panicStrategy uw p.hasLocalPanicHandler
                  | .ok x mem =>
                    match writePlaceV2 b.locals ls mem ⟨id, []⟩ ty x with
                    | .error k => .fault k
                    | .ok (ls₂, mem₂) =>
                      jumpToBlock { f with locals := ls₂ } mem₂ cm t) _
                rw [hr]
                dsimp only
                rw [hw']
                exact Plan.represents_leaf _
            | _ => exact Plan.represents_stuck _
          | _ => exact Plan.represents_stuck _

end Anneal.MirSymExec.V2.ProgramExec

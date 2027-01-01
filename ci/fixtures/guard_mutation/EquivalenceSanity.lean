-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import GuardRefuteBase
import Trusted.MirSemantics.Equivalence

/-!
# Positive Sanity Check for `Trusted.MirSemantics.Equivalence` Mutations

`ReplacesV2` and the definitions that it uses follow from their conditions,
also after a mutation weakens one of these conditions.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

theorem equivalence_sanity_always_returns {p : Program} {q : Query}
    {out : Out}
    (hPost : SatisfiesPostV2 p q (fun outcome => outcome = .returned out))
    (hEnds : ¬ DivergesV2 p q) (hReturns : BehaviorV2 p q (.returned out)) :
    AlwaysReturnsV2 p q out := by
  refine ⟨?_, ?_, ?_⟩
  · first | exact hPost | exact hPost.1 | exact hPost.2
  · first | exact hEnds | exact trivial
  · first | exact hReturns | exact trivial

theorem equivalence_sanity_always_safe {p : Program} {i : DefId} {a : Body}
    (hUb : BodyVerifiedV2 p i a (fun _ => True))
    (hLeaves : BodyLeavesCallerSafeV2 p i a (fun _ => True)) :
    AlwaysSafeV2 p i a := by
  refine ⟨?_, fun _ => ?_⟩
  · first
    | exact hUb
    | exact hUb.1
    | exact ⟨hUb.1, hUb.2.1, fun q hq _ => hUb.2.2 q hq (fun _ => trivial)⟩
  · first
    | exact hLeaves
    | exact trivial
    | exact fun q hq _ => hLeaves q hq (fun _ => trivial)

theorem equivalence_sanity_build {old new : Program}
    (hTarget : old.target = new.target)
    (hFeature : old.targetFeature = new.targetFeature)
    (hOverflow : old.overflowChecks = new.overflowChecks)
    (hPanic : old.panicStrategy = new.panicStrategy) :
    SameBuildV2 old new := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · first | exact hTarget | exact trivial
  · first | exact hFeature | exact trivial
  · first | exact hOverflow | exact trivial
  · first | exact hPanic | exact trivial

theorem equivalence_sanity_interface {a b : Body}
    (hArity : a.argumentCount = b.argumentCount)
    (hTypes : a.locals.take (a.argumentCount + 1) =
      b.locals.take (b.argumentCount + 1))
    (hLocal : (a.locals.take (a.argumentCount + 1)).all isSupportedV2LocalTy =
      true)
    (hDyn : tyListHasDynV2 (a.locals.take (a.argumentCount + 1)) = false)
    (hFn : tyListHasIncomparableV2 (a.locals.take (a.argumentCount + 1)) =
      false)
    (hAbi : a.abi = b.abi)
    (hCpu : coversX86 a.targetFeature b.targetFeature = true) :
    SameInterfaceV2 a b := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · first | exact hArity | exact trivial
  · first | exact hTypes | exact trivial
  · first | exact hLocal | exact trivial
  · first | exact hDyn | exact trivial
  · first | exact hFn | exact trivial
  · first | exact hAbi | exact trivial
  · first | exact hCpu | exact trivial

theorem equivalence_sanity_on_machine {old new : Program} {f g : String}
    {i j : DefId} {a b : Body} (hBuild : SameBuildV2 old new)
    (hOld : bodiesHaveUniqueIdentities old.bodies = true)
    (hNew : bodiesHaveUniqueIdentities new.bodies = true)
    (hCastOld : old.bodies.all noIntToPtrCastV2 = true)
    (hCastNew : new.bodies.all noIntToPtrCastV2 = true)
    (hf : stringBeq a.identity f = true) (hg : stringBeq b.identity g = true)
    (hInterface : SameInterfaceV2 a b)
    (ha : AlwaysSafeV2 old i a) (hb : AlwaysSafeV2 new j b)
    (hResult : ∀ (q : Query) (out : Out), ValidEntryArgsV2 a q →
      BehaviorV2 (entryProgForBody old i) q (.returned out) →
      AlwaysReturnsV2 (entryProgForBody new j) q out) :
    ReplacesOnMachineV2 old f new g := by
  refine ⟨?_, ?_, ?_, ?_, ?_, i, a, j, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · first | exact hBuild | exact trivial
  · first | exact hOld | exact trivial
  · first | exact hNew | exact trivial
  · first | exact hCastOld | exact trivial
  · first | exact hCastNew | exact trivial
  · first | exact hf | exact trivial
  · first | exact hg | exact trivial
  · first | exact hInterface | exact trivial
  · first | exact ha | exact ha.1.1
  · first | exact hb | exact hb.1.1
  · first
    | exact hResult
    | exact fun q out hq hOut => (hResult q out hq hOut).1.1

theorem equivalence_sanity_replaces {old new : Program} {f g : String}
    (h : ∀ (old' new' : Program), ReplacesOnMachineV2 old' f new' g) :
    ReplacesV2 old f new g :=
  fun _ => h _ _

end GuardMutation

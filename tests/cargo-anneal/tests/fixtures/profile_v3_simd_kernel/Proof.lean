-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Anneal.MiriTreeBorrows.Claims
import Byte
import Expected
import Whole

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Anneal.CallSummaryV2 Anneal.MirWp Anneal.MiriTreeBorrows Kernel

-- See `States`.
attribute [local instance] watchedRuns

/-! ## The envelope -/

/-- The function starts, and has only the outcomes `good`. -/
def Runs (p : Program) (q : Query) (good : TerminalOut → Prop) : Prop :=
  ∃ s, initStateTbWith p {} q = .ok s ∧ ∃ fuel,
    execOutcomeStateTb p {} good (fun _ => False) fuel s

theorem satisfies {p : Program} {body : Body} {i : Nat}
    {gaps : List DisclosedGap} {identity : String} {sig : MirSignature}
    {pre : Query → Prop} {post : Query → Val → CallerMemory → Prop}
    (hext : body.isExternal = false) (hid : body.identity = identity)
    (hsig : MirProfileV3Tb.bodyMatchesSig body sig = true)
    (hgaps : ∀ g, g ∈ mirProfileV3RequiredGaps body → g ∈ gaps)
    (hbreaks : programMayBreakRefsTb (entryProgForBody p i) = true)
    (h : ∀ q, ClaimEntryTb body q → (body.isUnsafe = true → pre q) →
      Runs (entryProgForBody p i) q fun out =>
        ∃ r after, out = .returned ⟨r, after⟩ ∧
          ValidMirReturnValTb body r after ∧ post q r after)
    (hq : ∃ q, ClaimEntryTb body q ∧ pre q) :
    BodySatisfiesEntry MirProfileV3Tb p i gaps body
      (Spec.total identity sig pre post) := by
  let ⟨q₀, hq₀, hpre₀⟩ := hq
  refine ⟨hext, hid, hsig, hgaps, fun q hq hsafe => ?_, fun q hq hpre => ?_,
    .inl ⟨rfl, .inl ⟨q₀, hq₀, fun _ => hpre₀, True.intro⟩⟩⟩
  · let ⟨s, hs, fuel, hrun⟩ := h q hq hsafe
    exact (Claims.of_run hbreaks hs hrun).1
  let ⟨s, hs, fuel, hrun⟩ := h q hq hpre.1
  let ⟨_, hdiv, hout⟩ := Claims.of_run hbreaks hs hrun
  refine ⟨fun _ => hdiv, fun r' m h => ?_, fun m h => ?_, fun m h => ?_⟩
  · let ⟨out, ⟨r, after, ho, hret, hpost⟩, hm⟩ := hout _ h
    subst ho
    cases hm
    exact ⟨hret, hpost⟩
  · let ⟨out, ⟨r, after, ho, _⟩, hm⟩ := hout _ h
    subst ho
    cases hm
  · let ⟨out, ⟨r, after, ho, _⟩, hm⟩ := hout _ h
    subst ho
    cases hm

/-- A caller with one allocation. The slice has two chunks, the second of which
has one byte, and no alignment. The scalar is the byte before it. -/
def memory : CallerMemory := ⟨[
  { allocId := 1, alignLog2 := 0, mutability := .mut
    bytes := List.replicate 66 (.init 0 none) }]⟩

noncomputable def caller : Query :=
  ⟨[.slicePtr ⟨some 1, 1, .isize⟩ 65, .ptr ⟨some 1, 0, .isize⟩], memory⟩

theorem caller_valid : ValidEntryArgsTb Captured.body_0 caller := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rfl

theorem caller_plain : Spec.plainArgs caller :=
  ⟨_, _, _, rfl, fun _ _ h hf => by cases h; cases hf; rfl,
    fun _ _ h hf => by cases h; cases hf; rfl⟩

theorem byte_caller_valid : ClaimEntryTb Captured.body_1
    ⟨[.ptr ⟨some 1, 0, .isize⟩], memory⟩ := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact rfl
  · decide +kernel

/-- The kernel needs these gaps: it takes references and has raw pointers. -/
theorem gaps : mirProfileV3RequiredGaps Captured.body_0 =
    [.callerMemoryThreadIsolation "mir_profile_v3_tb",
      .callerRawPtrAliasing "mir_profile_v3_tb"] := by
  have h1 : bodyHasRawPtrLocalTb Captured.body_0 = true := by decide +kernel
  have h2 : bodyHasNestedRefEntryTb Captured.body_0 = false := by
    decide +kernel
  have h3 : bodyHasDynV2 Captured.body_0 = false := by decide +kernel
  have h4 : Captured.body_0.isExternal = false := rfl
  simp only [mirProfileV3RequiredGaps, h1, h2, h3, h4, ite_true,
    Bool.false_eq_true, ite_false]

/-- The profile supports the captured program. The kernel evaluates this, since
the body is large. -/
theorem admitted :
    (mirEnvelopeModel Captured.program).programAdmitted Captured.program =
        true ∧
      (mirEnvelopeModel Captured.program).bodyAdmitted Captured.program
        Captured.body_0 = true ∧
      (mirEnvelopeModel Captured.program).bodyAdmitted Captured.program
        Captured.body_1 = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A property of both specified functions. -/
theorem entries {motive : MirVerifiedEntry → Prop}
    (h0 : motive (Spec.total "rust-path-v1::mulassign_scalar_gfni"
      Spec.kernelSig Spec.plainArgs Spec.changesSlice))
    (h1 : motive (Spec.total "rust-path-v1::Octet::byte"
      Spec.byteSig (fun _ => True) Spec.returnsByte)) :
    ∀ e, e ∈ Spec.specs.entries → motive e := by
  intro e h
  cases h with
  | head => exact h0
  | tail _ h => cases h with
    | head => exact h1
    | tail _ h => cases h

/-- A property of both captured functions. -/
theorem bodies {motive : Nat → Body → Prop} (h0 : motive 0 Captured.body_0)
    (h1 : motive 1 Captured.body_1) :
    ∀ i body, Trusted.MirSemantics.getElem? Captured.program.bodies i =
      some body → motive i body := by
  intro i body h
  match i, h with
  | 0, h => cases h; exact h0
  | 1, h => cases h; exact h1
  | i + 2, h => cases h

/-- The captured functions detect no CPU feature, so the machine is the one of
the capture. -/
theorem envelope :
    EnvelopeTheorem (mkEnvelope (mirEnvelopeModel Captured.program)
      Captured.program Spec.specs.entries Spec.specs.stubs
      Spec.specs.refutations Spec.specs.claimShapes Spec.specs.gaps) := by
  refine ⟨⟨(by decide : "mir_profile_v3_tb" ≠ ""), admitted.1,
      bodies admitted.2.1 admitted.2.2, rfl, fun _ => .head _,
      ⟨rfl, .tail _ (.head _)⟩, ?_, ?_⟩,
    entries ⟨.head _, fun _ => ⟨.tail _ (.head _), rfl, rfl⟩⟩
      ⟨.head _, fun _ => ⟨.tail _ (.head _), rfl, rfl⟩⟩, ?_, entries ?_ ?_,
    fun _ h => (nomatch h), fun _ h => (nomatch h),
    bodies (.head _) (.tail _ (.head _))⟩
  · intro cs h
    match cs, h with
    | _, .head _ => exact ⟨rfl, fun _ h => (nomatch h)⟩
    | _, .tail _ (.head _) =>
      exact ⟨rfl, fun g h => .tail _ (.tail _ (.tail _ (.tail _ (match g, h with
        | _, .head _ => .head _))))⟩
  · exact fun g h => .tail _ (.tail _ (.tail _ (.tail _ h)))
  · exact ⟨by decide, by decide, by decide, by decide, True.intro⟩
  · exact ⟨0, Captured.body_0, rfl, satisfies rfl rfl (by decide +kernel)
      (fun g h => .tail _ (.tail _ (match g, gaps ▸ h with
        | _, .head _ => .head _
        | _, .tail _ (.head _) => .tail _ (.head _))))
      (by decide +kernel) (fun _ hq hsafe => (verified (has := fun _ => false) hq
        (hsafe rfl)).elim fun s h => ⟨s, h.1, h.2.run⟩)
      ⟨_, caller_valid, caller_plain⟩⟩
  exact ⟨1, Captured.body_1, rfl, satisfies rfl rfl rfl
    (fun g h => .tail _ (.tail _ (match g, h with
      | _, .head _ => .head _)))
    (by decide +kernel) (fun _ hq _ => byte_verified (has := fun _ => false) hq)
    ⟨_, byte_caller_valid, True.intro⟩⟩

theorem verify : Expected.claim :=
  ⟨rfl, fun _ => .head _, envelope, True.intro, True.intro⟩

end Proof

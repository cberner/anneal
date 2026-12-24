-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.List.Basic
public import Trusted.Framework
public import Trusted.Framework.Instances
public import Trusted.MirSemantics.Boundary

@[expose] public section

namespace Trusted.Framework

open Trusted.MirAst Trusted.MirSemantics

variable [ByteOrder]

/-!
# Oracle Certificate Interface & `@[reducible]` Compatibility Bridges
(`Trusted.Framework.Bridge`)

1. **Offline Pass-2 oracle certificate (`OracleCertificate`):** Parameterizes
   reference-oracle certification over `forwardSimClaim` and
   `biFaultEquivClaim` propositions so offline Pass-2 correspondence binds
   `MirProfileV1` to `Trusted.Correspondence.CorrespondenceClaim` and
   `Trusted.Correspondence.FaultEquivalenceClaim` without importing
   `vendor/lean-miri` into the runtime Pass-1 bundle. Because those two claim
   parameters are free `Prop` arguments here, `OracleCertificate` carries force
   only when instantiated against concrete Pass-2 correspondence claims.
2. **Model-pinned structured Pass-1 roots (`MirEnvelopeTheoremV1`,
   `MirEnvelopeTheoremV2`) and legacy `@[reducible]` compatibility bridges
   (`CrateEnvelopeTheorem`, `UnitEnvelopeTheorem`, `CrateEnvelopeTheoremV2`,
   `UnitEnvelopeTheoremV2`):** Fixes `ExecutionModel` inside `Trusted.*` to
   `MirProfileV1` or `MirProfileV2` so neither specification nor proof modules
   can substitute a synthetic `ExecutionModel`. Wraps existing `Crate`
   (`Specs`) and `CrateV2` (`SpecsV2`) obligations into `VerificationEnvelope`
   with explicit profile, downstream-stage, scope, raw-pointer aliasing, and
   `rawLegacySpec` gap disclosures, unfolding directly to
   `WellFormed`/`WellFormedV2` and `specs.property` over `(Query, CallerMemory)`
   (with `withCallersSafeV2` as in `CrateTheoremV2`)
   and proved propositionally equivalent to `CrateTheorem`, `UnitTheorem`,
   `CrateTheoremV2`, and `UnitTheoremV2` in `Anneal.Framework`.
-/

/-- Pass-2 correspondence certificate record associating an `ExecutionModel`'s
declared `oracleGrade` with `forwardSimClaim` and (when `biFaultEquiv`)
`biFaultEquivClaim`, while rejecting `.unbridged` grades fail-closed. Because
`forwardSimClaim` and `biFaultEquivClaim` are free `Prop` parameters, the bare
structure guarantees nothing until a Pass-2 root instantiates them with
concrete correspondence propositions (such as `CorrespondenceClaim` and
`FaultEquivalenceClaim`). -/
structure OracleCertificate {Prog Body Sig Query Ret Mem : Type}
    (M : ExecutionModel Prog Body Sig Query Ret Mem)
    (grade : OracleGrade)
    (forwardSimClaim : Prop)
    (biFaultEquivClaim : Prop) : Prop where
  grade_eq      : M.oracleGrade = grade
  non_unbridged : ∀ pid : String, grade ≠ .unbridged pid
  forward_sim   : forwardSimClaim
  fault_equiv   : (∃ oid : String, grade = .biFaultEquiv oid) →
                    biFaultEquivClaim

/-- Default disclosed gaps for a legacy whole-crate `Crate` verification. -/
@[reducible] def legacyCrateGaps : List DisclosedGap :=
  .rawLegacySpec :: defaultMirDownstreamGaps

/-- Default disclosed gaps for a legacy selected-unit `Crate` verification. -/
@[reducible] def legacyUnitGaps : List DisclosedGap :=
  .selectedUnitScope :: .rawLegacySpec :: defaultMirDownstreamGaps

/-- Wrap a Profile v1 whole-crate `Crate` into a `MirVerificationEnvelope`. -/
@[reducible] noncomputable def legacyCrateEnvelope (c : Crate) :
    MirVerificationEnvelope :=
  mkLegacyEnvelope
    MirProfileV1
    c.program
    (fun id q => c.specs.safety id q.args)
    c.specs.property
    [.forallSafety]
    legacyCrateGaps

/-- Wrap a Profile v1 selected-unit `Crate` into a `MirVerificationEnvelope`. -/
@[reducible] noncomputable def legacyUnitEnvelope (c : Crate) :
    MirVerificationEnvelope :=
  mkLegacyEnvelope
    MirProfileV1
    c.program
    (fun id q => c.specs.safety id q.args)
    c.specs.property
    [.forallSafety]
    legacyUnitGaps

/-- `@[reducible]` whole-crate envelope obligation equivalent to
`Trusted.MirSemantics.CrateTheorem`. -/
@[reducible] def CrateEnvelopeTheorem (c : Crate) : Prop :=
  c.program.scope = .crate ∧ EnvelopeTheorem (legacyCrateEnvelope c)

/-- `@[reducible]` selected-unit envelope obligation equivalent to
`Trusted.MirSemantics.UnitTheorem`. -/
@[reducible] def UnitEnvelopeTheorem (c : Crate) : Prop :=
  c.program.scope = .unit ∧ EnvelopeTheorem (legacyUnitEnvelope c)

/-- Program-level semantic, thread-isolation, raw-pointer aliasing, and
closed-world `dyn Trait` vtable gap disclosures for Profile v2
(`unbridgedSemantics` and `callerMemoryThreadIsolation` unconditionally,
`callerRawPtrAliasing` whenever any body contains a non-fake raw-pointer local,
and `unverifiedDownstream "closed_world_dyn_vtables"` whenever any body carries
vtable descriptors or `dynTrait` locals). -/
@[reducible] noncomputable def profileV2ProgramGaps (p : Program) :
    List DisclosedGap :=
  let base : List DisclosedGap :=
    if p.bodies.any bodyHasRawPtrLocalV2 then
      [.unbridgedSemantics "mir_profile_v2",
       .callerMemoryThreadIsolation "mir_profile_v2",
       .callerRawPtrAliasing "mir_profile_v2"]
    else
      [.unbridgedSemantics "mir_profile_v2",
       .callerMemoryThreadIsolation "mir_profile_v2"]
  if p.bodies.any bodyHasDynV2 then
    .unverifiedDownstream "closed_world_dyn_vtables" :: base
  else
    base

/-- Default disclosed gaps for a legacy Profile v2 whole-crate `CrateV2`
verification. -/
@[reducible] noncomputable def legacyCrateGapsV2 (p : Program) :
    List DisclosedGap :=
  profileV2ProgramGaps p ++ (.rawLegacySpec :: mirProfileV2ModelGaps)

/-- Default disclosed gaps for a legacy Profile v2 selected-unit `CrateV2`
verification. -/
@[reducible] noncomputable def legacyUnitGapsV2 (p : Program) :
    List DisclosedGap :=
  profileV2ProgramGaps p ++
    (.selectedUnitScope :: .rawLegacySpec :: mirProfileV2ModelGaps)

/-- Wrap a Profile v2 whole-crate `CrateV2` into a
`MirVerificationEnvelope`, on the machine of the program's target. -/
@[reducible] noncomputable def legacyCrateEnvelopeV2 (c : CrateV2) :
    MirVerificationEnvelope :=
  mkLegacyEnvelope
    (@MirProfileV2 (targetByteOrder c.program.target))
    c.program
    c.specs.safety
    c.specs.property
    [.forallSafety]
    (legacyCrateGapsV2 c.program)

/-- Wrap a Profile v2 selected-unit `CrateV2` into a
`MirVerificationEnvelope`, on the machine of the program's target. -/
@[reducible] noncomputable def legacyUnitEnvelopeV2 (c : CrateV2) :
    MirVerificationEnvelope :=
  mkLegacyEnvelope
    (@MirProfileV2 (targetByteOrder c.program.target))
    c.program
    c.specs.safety
    c.specs.property
    [.forallSafety]
    (legacyUnitGapsV2 c.program)

/-- `@[reducible]` Profile v2 whole-crate envelope obligation equivalent to
`Trusted.MirSemantics.CrateTheoremV2`. -/
@[reducible] def CrateEnvelopeTheoremV2 (c : CrateV2) : Prop :=
  c.program.scope = .crate ∧ everyX86Machine c.program (fun p =>
    withCallersSafeV2 c.program
      (@LeavesCallersSafeV2 (targetByteOrder c.program.target) _ p
        c.specs.safety)
      (EnvelopeTheorem (legacyCrateEnvelopeV2 { c with program := p })))

/-- `@[reducible]` Profile v2 selected-unit envelope obligation equivalent to
`Trusted.MirSemantics.UnitTheoremV2`. -/
@[reducible] def UnitEnvelopeTheoremV2 (c : CrateV2) : Prop :=
  c.program.scope = .unit ∧ everyX86Machine c.program (fun p =>
    withCallersSafeV2 c.program
      (@LeavesCallersSafeV2 (targetByteOrder c.program.target) _ p
        c.specs.safety)
      (EnvelopeTheorem (legacyUnitEnvelopeV2 { c with program := p })))

/-- Model-pinned structured Profile v1 Pass-1 root obligation, fixing
`ExecutionModel` to `MirProfileV1` inside `Trusted.*` so neither specification
nor proof modules can substitute a synthetic `ExecutionModel`. -/
@[reducible] def MirEnvelopeTheoremV1
    (program : Program)
    (entries : List MirVerifiedEntry)
    (stubs : List MirAssumedStub)
    (refutations : List MirRefutationEntry)
    (claimShapes : List ClaimShape)
    (gaps : List DisclosedGap) : Prop :=
  EnvelopeTheorem
    (mkEnvelope MirProfileV1 program entries stubs refutations
      claimShapes gaps)

/-- The terminal behaviors of the Profile v2 model that a structured envelope
with these `stubs` binds (`mirEnvelopeModel`). They include every end of a run
that goes through a stub. -/
noncomputable def EnvelopeBehaviorV2 (stubs : List MirAssumedStub)
    (p : Program) (q : Query) (out : TerminalOut) : Prop :=
  if !stubs.isEmpty && callsExternalV2 p then
    ReachesStubResultV2 stubs p q (.done out)
  else BehaviorV2 p q out

/-- `LeavesCallersSafeV2` for a structured envelope: each body that an entry of
`entries` names and that can store a reference in the memory of its caller
leaves the caller safe, for the calls that the contract of the entry allows and
for every end of a call in the model of the envelope (`EnvelopeBehaviorV2`). -/
def EntriesLeaveCallersSafeV2 (stubs : List MirAssumedStub) (p : Program)
    (entries : List MirVerifiedEntry) : Prop :=
  ∀ e, e ∈ entries →
    ∀ (defId : DefId) (body : Body),
      MirSemantics.getElem? p.bodies defId = some body →
      body.identity = e.identity →
      bodyStoresRefsV2 body = true →
      bodyLeavesCallerSafeForV2 (EnvelopeBehaviorV2 stubs) p defId body
        e.contract.safetyPre

/-- Model-pinned structured Profile v2 Pass-1 root obligation, fixing
`ExecutionModel` to the ordinary or stub-aware Profile v2 model inside
`Trusted.*` so neither specification nor proof modules can substitute a
synthetic `ExecutionModel`. -/
@[reducible] def MirEnvelopeTheoremV2
    (program : Program)
    (entries : List MirVerifiedEntry)
    (stubs : List MirAssumedStub)
    (refutations : List MirRefutationEntry)
    (claimShapes : List ClaimShape)
    (gaps : List DisclosedGap) : Prop :=
  everyX86Machine program (fun p =>
    let model := if !stubs.isEmpty && callsExternalV2 p then
      @MirProfileV2WithStubs (targetByteOrder program.target) stubs
    else @MirProfileV2 (targetByteOrder program.target)
    withCallersSafeV2 program
      (@EntriesLeaveCallersSafeV2 (targetByteOrder program.target) stubs p
        entries)
      (EnvelopeTheorem (mkEnvelope model p entries stubs refutations
        claimShapes gaps)))

/-- Noncomputable conjunction of specification obligations (`0` `._unsafe_rec`).
-/
noncomputable def AllSpecLaws : List Prop → Prop
  | [] => True
  | p :: rest => p ∧ AllSpecLaws rest

/-- Profile-unified structured specification bundle
(`TargetRole::Specification`). Program-independent `laws` has no default so
explicit law lists cannot be omitted silently, while `stepBounds` defaults to
`fun _ => []` so `laws` transfers unchanged to future open-crate bundles. -/
structure MirEnvelopeSpec where
  entries     : List MirVerifiedEntry := []
  stubs       : List MirAssumedStub := []
  refutations : List MirRefutationEntry := []
  claimShapes : List ClaimShape
  gaps        : List DisclosedGap
  laws        : List Prop
  stepBounds  : Program → List Prop := fun _ => []

/-- Canonical 2-field bundle (`MirEnvelope.mk Captured.program Spec.specs`). -/
structure MirEnvelope where
  program : Program
  specs   : MirEnvelopeSpec

/-- Select the MIR `ExecutionModel` matching `p.mirProfileVersion`:
`MirProfileV1` for Profile v1 captures (`p.mirProfileVersion = 1`, retaining
Pass-2 `lean-miri` correspondence and intra-crate `.call`/`.sysrootCall`
semantics), `MirProfileV3Tb` for experimental Profile v3 Tree Borrows captures
(`p.mirProfileVersion = 3`), and Profile v2 otherwise. Both bind the declared
stubs only for direct external calls. The Tree Borrows model accepts
only read-only queries. `MirProfileV2.programAdmitted` requires
`p.mirProfileVersion = 2`, rejecting `0` and `≥ 4`. -/
@[reducible] noncomputable def mirEnvelopeModel (p : Program)
    (stubs : List MirAssumedStub := []) :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  if Nat.beq p.mirProfileVersion 1 then MirProfileV1
  else if Nat.beq p.mirProfileVersion 3 then
    if !stubs.isEmpty && callsExternalV2 p then MirProfileV3WithStubs stubs
    else MirProfileV3Tb
  else if !stubs.isEmpty && callsExternalV2 p then MirProfileV2WithStubs stubs
  else MirProfileV2

/-- Envelope predicate over `mirEnvelopeModel c.program c.specs.stubs`
(`.selectedUnitScope` is defense-in-depth alongside `EnvelopeCommonValid` +
`mirProgramIsPartialScope`), on the machine of the program's target. -/
@[reducible] def MirEnvelopeHolds
    (scope : VerificationScope) (c : MirEnvelope) : Prop :=
  c.program.scope = scope ∧
  (scope = .unit → .selectedUnitScope ∈ c.specs.gaps) ∧
  everyX86Machine c.program (fun p =>
    withCallersSafeV2 c.program
      (@EntriesLeaveCallersSafeV2 (targetByteOrder c.program.target)
        c.specs.stubs p c.specs.entries)
      (EnvelopeTheorem
        (mkEnvelope (@mirEnvelopeModel (targetByteOrder c.program.target)
          p c.specs.stubs) p
          c.specs.entries c.specs.stubs c.specs.refutations
          c.specs.claimShapes c.specs.gaps) ∧
      AllSpecLaws c.specs.laws ∧
      AllSpecLaws (c.specs.stepBounds p)))

/-- Model-pinned whole-crate structured Pass-1 root obligation. -/
@[reducible] def CrateMirEnvelopeTheorem : MirEnvelope → Prop :=
  MirEnvelopeHolds .crate

/-- Model-pinned selected-unit structured Pass-1 root obligation. -/
@[reducible] def UnitMirEnvelopeTheorem : MirEnvelope → Prop :=
  MirEnvelopeHolds .unit

end Trusted.Framework

namespace Trusted

/-- Top-level model-pinned structured Profile v1 envelope obligation alias. -/
abbrev MirEnvelopeTheoremV1 :=
  Trusted.Framework.MirEnvelopeTheoremV1

/-- Top-level model-pinned structured Profile v2 envelope obligation alias. -/
abbrev MirEnvelopeTheoremV2 :=
  Trusted.Framework.MirEnvelopeTheoremV2

/-- Top-level `@[reducible]` whole-crate envelope obligation alias. -/
abbrev CrateEnvelopeTheorem :=
  Trusted.Framework.CrateEnvelopeTheorem

/-- Top-level `@[reducible]` selected-unit envelope obligation alias. -/
abbrev UnitEnvelopeTheorem :=
  Trusted.Framework.UnitEnvelopeTheorem

/-- Top-level `@[reducible]` Profile v2 whole-crate envelope obligation
alias. -/
abbrev CrateEnvelopeTheoremV2 :=
  Trusted.Framework.CrateEnvelopeTheoremV2

/-- Top-level `@[reducible]` Profile v2 selected-unit envelope obligation
alias. -/
abbrev UnitEnvelopeTheoremV2 :=
  Trusted.Framework.UnitEnvelopeTheoremV2

end Trusted

end

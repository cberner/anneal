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
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Boundary

@[expose] public section

namespace Trusted.Framework

open Trusted.MirAst Trusted.MirSemantics

variable [ByteOrder]

/-!
# MIR ExecutionModel Instances (`Trusted.Framework.Instances`)

Connects `Trusted.Framework.ExecutionModel` and `FnContract` directly to
`Trusted.MirSemantics` using the ordinary transitions for captured MIR.

1. **ABI and signature pinning (`AbiKind`, `MirSignature`):** Binds contract
   entries to explicit `isUnsafe`, calling-convention `AbiKind`, parameter
   `MirTy` list, and return `MirTy`.
2. **Profile-parametric MIR model builder (`mkMirExecutionModel`):** Shares one
   `(Query, Val, CallerMemory)` contract representation across Profile v1
   (`MirProfileV1`, bridged to `vendor/lean-miri` under
   `deinitMovedPlace := true` via
   `.biFaultEquiv "lean_miri_v1_deinit_moved_place"`, requiring
   `.configuredReferenceScope` whenever `existsWitness` is claimed) and
   Profile v2 (`MirProfileV2`, unbridged via `.unbridged "mir_profile_v2"`,
   requiring `.callerMemoryThreadIsolation "mir_profile_v2"` unconditionally
   and `.callerRawPtrAliasing "mir_profile_v2"` whenever a body has non-fake
   raw-pointer locals), with `MirProfileV1` requiring `defaultMirDownstreamGaps`
   (every failing Profile v1 `.assert` fails closed `.fault .unsupported` and
   never reaches `.aborted`) and `MirProfileV2` requiring
   `mirProfileV2ModelGaps` (prepending
   `DisclosedGap.panicRuntimeAbstraction "mir_profile_v2"` to
   `defaultMirDownstreamGaps` because Profile v2 models panics as
   `.done (.aborted _)` and `.done (.unwound _)` without the code that the panic
   runtime runs), eliminating per-profile contract duplication while
   projecting `wellFormed` directly to `WellFormed` / `WellFormedV2` with zero
   WHNF overhead.
3. **Assumed calls (`MirProfileV2WithStubs`)** use a separate relation for
   structured Profile v2 envelopes containing direct external calls. It
   preserves ordinary steps and adds a demonic step at the stub boundary.
-/

-- Re-export `Trusted.MirAst.AbiKind` under `Trusted.Framework` for callers
-- importing only `Trusted.Framework.Instances`.
export Trusted.MirAst (AbiKind)

/-- Mandatory MIR signature pinned on every contract, stub, and refutation
entry, checking `isUnsafe`, calling convention `abi`, parameter types
(`locals[1..=argumentCount]`), and return type (`locals[0]`). -/
structure MirSignature where
  isUnsafe : Bool
  abi      : AbiKind
  params   : List MirTy
  ret      : MirTy

/-- Validate a captured `Body` against `sig`, comparing `body.abi` against
`sig.abi` in addition to `isUnsafe`, parameter types, and return type. -/
noncomputable def bodyMatchesMirSignature (body : Body)
    (sig : MirSignature) : Bool :=
  (body.isUnsafe == sig.isUnsafe) &&
    AbiKind.beq body.abi sig.abi &&
    Nat.beq body.argumentCount sig.params.length &&
    MirTy.beqList ((body.locals.drop 1).take body.argumentCount) sig.params &&
    match body.locals with
    | retTy :: _ => MirTy.beq retTy sig.ret
    | [] => false

/-- Project `Trusted.MirSemantics.TerminalOut` into
`TerminalOutcome Val CallerMemory`. -/
noncomputable def mapMirTerminalOut :
    TerminalOut → TerminalOutcome Val CallerMemory
  | .returned out => .returned out.ret out.callerMem
  | .unwound mem => .unwound mem
  | .aborted mem => .aborted mem

/-- Lift a `TerminalOut` behavior relation to
`TerminalOutcome Val CallerMemory`. -/
@[reducible] def MirProduces
    (behaviorFn : Program → Query → TerminalOut → Prop)
    (p : Program) (q : Query) (res : TerminalOutcome Val CallerMemory) : Prop :=
  ∃ out : TerminalOut, behaviorFn p q out ∧ mapMirTerminalOut out = res

/-- Check that a returned Profile v1 `(ret, mem)` matches `body.locals[0]` and
preserves Profile v1's empty caller-memory invariant (`mem = ⟨[]⟩`). -/
def ValidMirReturnVal (body : Body) (ret : Val)
    (mem : CallerMemory) : Prop :=
  match MirSemantics.getElem? body.locals 0 with
  | some retTy => checkVal ret retTy = true ∧ mem = ⟨[]⟩
  | none => False

/-- Return `true` iff `p` is a selected proof-unit capture (`.unit`) rather
than a whole-crate capture (`.crate`). -/
def mirProgramIsPartialScope (p : Program) : Bool :=
  match p.scope with
  | .unit => true
  | .crate => false

/-- Shared program-level static header admission check parameterized by
`profileVersion`. Per-body static admission (`bodyAdmitted`) is checked
directly in `EnvelopeCommonValid` via `M.bodyAt` rather than via a linear-depth
list fold, avoiding `O(bodies.length)` reduction depth on crate-scale captures.
-/
noncomputable def mirProgramAdmitted (profileVersion : Nat)
    (p : Program) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion profileVersion &&
    !p.bodies.isEmpty &&
    Nat.blt p.entryDefId p.bodies.length

/-- Canonical downstream compilation and hardware execution stages outside a
Pass-1 post-cleanup MIR proof. -/
@[reducible] def defaultMirDownstreamGaps : List DisclosedGap :=
  [ .unverifiedDownstream "rustc_mir_opt",
    .unverifiedDownstream "llvm_codegen",
    .unverifiedDownstream "linker",
    .unverifiedDownstream "microarch_timing" ]

/-- Construct a profile-parametric MIR `ExecutionModel` over
`(Program, Body, MirSignature, Query, Val, CallerMemory)`. `MirProfileV1` and
`MirProfileV2` instantiate this builder below, and additional MIR profiles plug
in their per-profile static admission, entry-domain, well-formedness, behavior,
divergence, and required-gap predicates without duplicating contract or
envelope definitions. `hasUnsafeCallFn` and `callSafetyAtFn` have no defaults,
so every profile states explicitly whether its step relation admits calls to
intra-crate `unsafe fn` callees and how their safety preconditions are
discharged at the call site. -/
@[reducible] noncomputable def mkMirExecutionModel
    (profileId : String)
    (profileVersion : Nat)
    (oracleGrade : OracleGrade)
    (bodyAdmitted : Program → Body → Bool)
    (bodyIsExternal : Body → Bool)
    (modelGaps : List DisclosedGap)
    (requiredGaps : Body → List DisclosedGap)
    (claimShapeGaps : ClaimShape → List DisclosedGap)
    (entryDom : Body → Query → Prop)
    (returnValid : Body → Val → CallerMemory → Prop)
    (memValid : CallerMemory → Prop)
    (wellFormedFn : Program → Query → Prop)
    (behaviorFn : Program → Query → TerminalOut → Prop)
    (divergesFn : Program → Query → Prop)
    (faultsUBFn : Program → Query → Prop)
    (hasUnsafeCallFn : Program → Bool)
    (callSafetyAtFn : Program → (String → Query → Prop) → Query → Prop) :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  { profileId := profileId
    oracleGrade := oracleGrade
    programAdmitted := mirProgramAdmitted profileVersion
    bodyAdmitted := bodyAdmitted
    isPartialScope := mirProgramIsPartialScope
    bodyAt := fun p defId => MirSemantics.getElem? p.bodies defId
    uniqueIdentities := fun p => bodiesHaveUniqueIdentities p.bodies
    bodyIdentity := Body.identity
    bodyIsUnsafe := Body.isUnsafe
    bodyIsExternal := bodyIsExternal
    bodyMatchesSig := bodyMatchesMirSignature
    modelGaps := modelGaps
    requiredGaps := requiredGaps
    claimShapeGaps := claimShapeGaps
    entryDom := entryDom
    returnValid := returnValid
    memValid := memValid
    execForBody := entryProgForBody
    wellFormed := wellFormedFn
    produces := MirProduces behaviorFn
    diverges := divergesFn
    faultsUB := faultsUBFn
    hasUnsafeCall := hasUnsafeCallFn
    callSafetyAt := callSafetyAtFn }

/-- Claim-shape gaps required by Profile v1: `Operand.move` deinitialization is
a conservative over-approximation of upstream `rustc_const_eval`
(`Trusted.MirSemantics`), so Pass-2 `FaultEquivalenceClaim` certifies
`existsWitness` refutations only relative to the patched
`deinitMovedPlace := true` `lean-miri` configuration (`docs/trust-model.md`).
Profile v1 `evalTerminator` fails closed as `.fault .unsupported` on every
failing `.assert` terminator and never produces `.aborted`, so Profile v1
carries no `DisclosedGap.panicRuntimeAbstraction` gap. -/
def mirProfileV1ClaimShapeGaps : ClaimShape → List DisclosedGap
  | .existsWitness =>
      [.configuredReferenceScope "lean_miri_v1_deinit_moved_place"]
  | _ => []

/-- Profile v1 MIR `ExecutionModel` projecting directly onto
`BodyStaticAdmitted`, `ValidEntryArgs` (with empty `callerMem := ⟨[]⟩`),
`WellFormed`, `Behavior`, `Diverges`, and
`ReachesResult ... (.fault .undefined)` under bidirectional correspondence
against the `deinitMovedPlace := true` `lean-miri` configuration
(`OracleGrade.biFaultEquiv "lean_miri_v1_deinit_moved_place"`, requiring
`defaultMirDownstreamGaps` unconditionally and
`DisclosedGap.configuredReferenceScope` whenever `existsWitness` is claimed).

Profile v1 has no call-site safety obligation
(`hasUnsafeCall := fun _ => false`, `callSafetyAt := fun _ _ _ => True`)
because `callsAdmitted` rejects every `.call` whose callee has
`isUnsafe = true`, so a program that calls an intra-crate `unsafe fn` fails
closed at `initState`. -/
@[reducible] noncomputable def MirProfileV1 :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  mkMirExecutionModel
    "mir_profile_v1"
    1
    (.biFaultEquiv "lean_miri_v1_deinit_moved_place")
    BodyStaticAdmitted
    (fun _ => false)
    defaultMirDownstreamGaps
    (fun _ => [])
    mirProfileV1ClaimShapeGaps
    (fun body q => ValidEntryArgs body q.args ∧ q.callerMem = ⟨[]⟩)
    ValidMirReturnVal
    (fun mem => mem = ⟨[]⟩)
    WellFormed
    Behavior
    Diverges
    (fun p q => ReachesResult p q (.fault .undefined))
    (fun _ => false)
    (fun _ _ _ => True)

/-- Check that a returned Profile v2 `(ret, mem)` satisfies `checkValV2` on
`body.locals[0]`, `validCallerMemory`, caller-memory reference confinement
(`refsStayInCallerMem`), pointee validity (`refsValidInMem` or vtable-aware
`refsValidInMemWithVTables body.vtables`), the same ownership forest as
at entry and mutable borrow disjointness (`spansPairwiseDisjoint`).
Checking fields independently cannot establish the invariant of a
String or uniqueness of an opaque box across a whole return value. -/
def ValidMirReturnValV2 (body : Body) (ret : Val)
    (mem : CallerMemory) : Prop :=
  match MirSemantics.getElem? body.locals 0 with
  | some retTy =>
    checkValV2 ret retTy = true ∧
    validCallerMemory mem = true ∧
    refsStayInCallerMem mem retTy ret = true ∧
    (if !tyHasDynV2 retTy then
      refsValidInMem (entryMemoryWithCaller mem) retTy ret
     else
      refsValidInMemWithVTables body.vtables (entryMemoryWithCaller mem)
        retTy ret) = true ∧
    (ownedTreeOkWithVTablesV2 body.vtables (entryMemoryWithCaller mem) [retTy] [ret] &&
      spansPairwiseDisjoint
        (if !tyHasDynV2 retTy then
          valueAccessSpans (entryMemoryWithCaller mem) retTy ret
         else
          valueAccessSpansWithVTables body.vtables (entryMemoryWithCaller mem)
            retTy ret)) = true
  | none => False

/-- Return `true` when `body` carries vtable descriptors or mentions any
`MirTy.dynTrait` / `MirTy.dynMetadata` local, requiring the closed-world local
vtable disclosure
`DisclosedGap.unverifiedDownstream "closed_world_dyn_vtables"`. -/
noncomputable def bodyHasDynV2 (body : Body) : Bool :=
  !body.vtables.isEmpty || tyListHasDynV2 body.locals

/-- Per-body semantic gaps required by Profile v2 (`mir_profile_v2`): every
Profile v2 verification assumes every memory location the body touches,
including caller memory, is isolated from other threads for the call's duration
(no foreign writes to memory it reads or writes, and no foreign reads of memory
it writes; see `docs/trust-model.md` §Concurrency,
`DisclosedGap.callerMemoryThreadIsolation "mir_profile_v2"`), and bodies
containing non-fake raw-pointer locals (`bodyHasRawPtrLocalV2`) also omit
intra-body aliasing checks
(`DisclosedGap.callerRawPtrAliasing "mir_profile_v2"`). External stub bodies
(`body.isExternal = true`) are excluded from MIR capture and not inspected for
`unsafe` code or inline assembly, so they additionally require
`DisclosedGap.unverifiedDownstream "uninspected_stub_body"` (which is not
erased by `eraseDischargedStubGap`), recording that stub implementations may
introduce unmodeled effects without any call edge from verified code (such as
load-time `.init_array` constructors or linker-level `.globl` symbol
definitions). Bodies with trait-object types or vtable tables (`bodyHasDynV2`)
quantify `&dyn Trait` / `&mut dyn Trait` only over the closed finite local
`body.vtables` table, so they additionally require
`DisclosedGap.unverifiedDownstream "closed_world_dyn_vtables"`. -/
noncomputable def mirProfileV2RequiredGaps (body : Body) :
    List DisclosedGap :=
  let base : List DisclosedGap :=
    if bodyHasRawPtrLocalV2 body then
      if body.isExternal then
        [.unverifiedDownstream "uninspected_stub_body",
         .callerMemoryThreadIsolation "mir_profile_v2",
         .callerRawPtrAliasing "mir_profile_v2"]
      else
        [.callerMemoryThreadIsolation "mir_profile_v2",
         .callerRawPtrAliasing "mir_profile_v2"]
    else if body.isExternal then
      [.unverifiedDownstream "uninspected_stub_body",
       .callerMemoryThreadIsolation "mir_profile_v2"]
    else
      [.callerMemoryThreadIsolation "mir_profile_v2"]
  if bodyHasDynV2 body then
    .unverifiedDownstream "closed_world_dyn_vtables" :: base
  else
    base

/-- Model-wide gaps required by Profile v2 (`mir_profile_v2`): records both
the unmodeled panic-hook / abort-runtime abstraction
(`DisclosedGap.panicRuntimeAbstraction "mir_profile_v2"`, which also gates
`ClaimShape.termination` on `noAbort = true` and `noUnwind = true` in
`EnvelopeTheorem`) and `defaultMirDownstreamGaps`. -/
@[reducible] def mirProfileV2ModelGaps : List DisclosedGap :=
  .panicRuntimeAbstraction "mir_profile_v2" :: defaultMirDownstreamGaps

/-- Claim-shape gaps required by Profile v2 (`mir_profile_v2`): claiming
`termination` discloses `DisclosedGap.panicRuntimeAbstraction "mir_profile_v2"`,
gating `terminates = true` on `noAbort = true` and `noUnwind = true`. -/
def mirProfileV2ClaimShapeGaps : ClaimShape → List DisclosedGap
  | .termination =>
      [.panicRuntimeAbstraction "mir_profile_v2"]
  | _ => []

/-- Profile v2 MIR `ExecutionModel` projecting directly onto
`MirBodyAdmittedV2` (`BodyStaticAdmittedV2` for non-external bodies and
`StubBodyStaticAdmittedV2` for `isExternal = true` stubs), `Body.isExternal`,
`ValidEntryArgsV2`, `ValidMirReturnValV2`, `WellFormedV2`, `BehaviorV2`,
`DivergesV2`, and `ReachesResultV2 ... (.fault .undefined)` under
`OracleGrade.unbridged "mir_profile_v2"` (requiring `mirProfileV2ModelGaps`
unconditionally) until Pass-2 Profile v2 `lean-miri` correspondence lands. A
run to undefined behavior counts only if each run of the program in the model is
one in Rust (`programChoicesExactV2`). -/
@[reducible] noncomputable def MirProfileV2 :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  mkMirExecutionModel
    "mir_profile_v2"
    2
    (.unbridged "mir_profile_v2")
    MirBodyAdmittedV2
    Body.isExternal
    mirProfileV2ModelGaps
    mirProfileV2RequiredGaps
    mirProfileV2ClaimShapeGaps
    ValidEntryArgsV2
    ValidMirReturnValV2
    (fun mem => validCallerMemory mem = true)
    WellFormedV2
    BehaviorV2
    DivergesV2
    (fun p q => programChoicesExactV2 p = true ∧
      ReachesResultV2 p q (.fault .undefined))
    programHasUnsafeCallV2
    CallSiteSafetyV2

/-- Check that a returned Profile v3 `(ret, mem)` matches `body.locals[0]`,
satisfies `validCallerMemory`, caller-memory reference confinement
(`refsStayInCallerMem`), TB pointee validity (`entryRefsValidTb`), the same
unique ownership forest as at entry (including empty buffers), and mutable
borrow disjointness (`spansPairwiseDisjoint` over `tbEntryValueSpans`). -/
noncomputable def ValidMirReturnValTbWith (retMeta : TbTypeMeta) (body : Body)
    (ret : Val) (mem : CallerMemory) : Prop :=
  match MirSemantics.getElem? body.locals 0 with
  | some retTy =>
    checkValV2 ret retTy = true ∧
    validCallerMemory mem = true ∧
    refsStayInCallerMem mem retTy ret = true ∧
    entryRefsValidTb retMeta (entryMemoryWithCaller mem) 0 [retTy] [ret] body.vtables = true ∧
    ownedTreeOkWithVTablesV2 body.vtables (entryMemoryWithCaller mem) [retTy] [ret] = true ∧
    spansPairwiseDisjoint
      (tbEntryValueSpans retMeta (entryMemoryWithCaller mem) 0 [retTy] [ret] body.vtables) =
      true
  | none => False

/-- Return value validity predicate used by `MirProfileV3Tb`, reading
per-body Tree Borrows type metadata directly from `body.tbMeta`. -/
noncomputable def ValidMirReturnValTb (body : Body) (ret : Val)
    (mem : CallerMemory) : Prop :=
  ValidMirReturnValTbWith body.tbMeta body ret mem

mutual
  /-- Return `true` when a value of type `ty` can reach a reference (`.ref`, or
  a `.box`/`.vec` handle, which the aliasing models treat like a unique
  reference) anywhere inside it, including behind raw pointers, slices,
  `VTableDesc` concrete receivers of trait objects (`vtables`), and every
  `adtEnum` variant. Over-approximates `tyHasRefV2` so the
  `DisclosedGap.callerNestedRefAliasing` disclosure never misses a reference
  stored in caller memory. Kept exhaustive over `MirTy` so adding new
  constructors forces updating this check. -/
  noncomputable def tyReachesRefTb (vtables : List VTableDesc) : MirTy → Bool
    | .ref _ _ | .box _ | .vec _ => true
    | .rawPtr _ pt => tyReachesRefTb vtables pt
    | .slice e | .array e _ => tyReachesRefTb vtables e
    | .option e | .rangeTo e | .rangeFrom e | .range e => tyReachesRefTb vtables e
    | .unsafeCell e | .atomic e => tyReachesRefTb vtables e
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListReachesRefTb vtables fs
    | .recAdt _ defn => tyReachesRefTb vtables defn
    | .dynTrait tid =>
      vtables.any (fun vt => Nat.beq vt.traitId tid && tyHasRefV2 vt.concreteTy)
    -- A back edge is reached only through its binder, already traversed.
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _
    | .unit
    | .never
    | .char
    | .ordering
    | .enum _
    | .str
    | .recSelf _
    | .dynMetadata _
    | .fmtFormatter | .opaqueBoxedError | .opaquePanicLocation | .opaqueHandle _
    | .fnDef _
    | .fnPtr _
    | .unsupported => false

  noncomputable def tyListReachesRefTb (vtables : List VTableDesc) :
      List MirTy → Bool
    | [] => false
    | t :: ts => tyReachesRefTb vtables t || tyListReachesRefTb vtables ts
end

mutual
  /-- Return `true` when a value of type `ty` holds, at some position reachable
  through tuples, structs, unions, arrays, options, ranges, cells, or any
  `adtEnum` variant, a pointer (`.ref`, `.rawPtr`, `.box`, or `.vec`) whose
  pointee can itself reach a reference (`tyReachesRefTb`), e.g. `&&T`,
  `&StructWithRef`, `&[&T]`, or `&Box<T>`. Kept exhaustive over `MirTy`. -/
  noncomputable def tyHasNestedRefTb (vtables : List VTableDesc) : MirTy → Bool
    | .ref _ pt | .rawPtr _ pt | .box pt | .vec pt => tyReachesRefTb vtables pt
    | .array e _ => tyHasNestedRefTb vtables e
    | .option e | .rangeTo e | .rangeFrom e | .range e => tyHasNestedRefTb vtables e
    | .unsafeCell e | .atomic e => tyHasNestedRefTb vtables e
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListHasNestedRefTb vtables fs
    | .recAdt _ defn => tyHasNestedRefTb vtables defn
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _
    | .unit
    | .never
    | .char
    | .ordering
    | .enum _
    | .slice _
    | .str
    | .recSelf _
    | .dynTrait _
    | .dynMetadata _
    | .fmtFormatter | .opaqueBoxedError | .opaquePanicLocation | .opaqueHandle _
    | .fnDef _
    | .fnPtr _
    | .unsupported => false

  noncomputable def tyListHasNestedRefTb (vtables : List VTableDesc) :
      List MirTy → Bool
    | [] => false
    | t :: ts => tyHasNestedRefTb vtables t || tyListHasNestedRefTb vtables ts
end

/-- Return `true` when the return local or any argument local of `body`
(`body.locals.take (body.argumentCount + 1)`) holds a reference reachable
behind another pointer (`tyHasNestedRefTb`), so caller-side aliasing of that
nested reference is assumed rather than checked under Profile v3 Tree Borrows
(`DisclosedGap.callerNestedRefAliasing "mir_profile_v3_tb"`). -/
noncomputable def bodyHasNestedRefEntryTb (body : Body) : Bool :=
  (body.locals.take (body.argumentCount + 1)).any (tyHasNestedRefTb body.vtables)

/-- Per-body semantic gaps required by Profile v3 Tree Borrows
(`mir_profile_v3_tb`): assumes single-threaded caller/callee memory isolation
(`DisclosedGap.callerMemoryThreadIsolation "mir_profile_v3_tb"`). While Tree
Borrows enforces intra-body ref/raw-pointer aliasing dynamically,
`initStateTbWith` currently stamps caller-supplied raw pointers with root
allocation tags (`tbStampValFromRoots`), so bodies with non-fake raw-pointer
locals retain `DisclosedGap.callerRawPtrAliasing "mir_profile_v3_tb"` until
caller-side raw-pointer provenance restrictions are modeled. Profile v3 also
keeps `tbEntryValueSpans` and `FnEntry` retags shallow on `&StructWithRef`
(matching Miri), and `initStateTbWith` stamps references stored inside caller
pointees with the target allocation's root tag, so caller-side aliasing of
nested references is assumed, not checked, except that a run may not write to
a place that its caller reaches through one of them and shares
(`tbReadOnlyKept`), and that no claim about a safe function covers a caller with
two ways to what a mutable one leads to (`safeRefsTb`): bodies whose return or
argument locals hold a reference behind another pointer
(`bodyHasNestedRefEntryTb`) additionally retain
`DisclosedGap.callerNestedRefAliasing "mir_profile_v3_tb"`, ordered after
`callerRawPtrAliasing`. External stub bodies retain
`DisclosedGap.unverifiedDownstream "uninspected_stub_body"`. -/
noncomputable def mirProfileV3RequiredGaps (body : Body) : List DisclosedGap :=
  let base : List DisclosedGap :=
    if bodyHasRawPtrLocalTb body then
      if body.isExternal then
        [.unverifiedDownstream "uninspected_stub_body",
         .callerMemoryThreadIsolation "mir_profile_v3_tb",
         .callerRawPtrAliasing "mir_profile_v3_tb"]
      else
        [.callerMemoryThreadIsolation "mir_profile_v3_tb",
         .callerRawPtrAliasing "mir_profile_v3_tb"]
    else if body.isExternal then
      [.unverifiedDownstream "uninspected_stub_body",
       .callerMemoryThreadIsolation "mir_profile_v3_tb"]
    else
      [.callerMemoryThreadIsolation "mir_profile_v3_tb"]
  let withNested : List DisclosedGap :=
    if bodyHasNestedRefEntryTb body then
      base ++ [.callerNestedRefAliasing "mir_profile_v3_tb"]
    else
      base
  if bodyHasDynV2 body then
    .unverifiedDownstream "closed_world_dyn_vtables" :: withNested
  else
    withNested

/-- Model-wide gaps required by Profile v3 Tree Borrows (`mir_profile_v3_tb`),
matching `mirProfileV2ModelGaps` for the panic runtime abstraction. -/
@[reducible] def mirProfileV3ModelGaps : List DisclosedGap :=
  .panicRuntimeAbstraction "mir_profile_v3_tb" :: defaultMirDownstreamGaps

/-- Claim-shape gaps required by Profile v3 Tree Borrows (`mir_profile_v3_tb`):
claiming `termination` discloses `panicRuntimeAbstraction`. -/
def mirProfileV3ClaimShapeGaps : ClaimShape → List DisclosedGap
  | .termination => [.panicRuntimeAbstraction "mir_profile_v3_tb"]
  | _ => []

/-- `claim` about the runs of `runsOfTb p`. If `p` has no body that can break
the references of a caller, the borrow checker has checked everything that a run
does with references, and by reduction this is `claim` for runs that are not
watched. -/
@[reducible] def ofRunsTb (p : Program)
    (claim : RunWatch → Prop) : Prop :=
  match programMayBreakRefsTb p with
  | false => claim unwatchedRuns
  | true => claim watchedRuns

/-- The claim that no run of `p` from `q` reaches a fault. `wellFormed` says so
of the runs of a machine, and `step` is a step of it. The runs are those of
`ofRunsTb`. A watched run that never ends has no end where the machine could ask
what the run has done to the memory of its caller. So then the claim also asks
that itself (`EndlessRunsKeptTb`). These runs begin in the same state as those
of `wellFormed`, with the type metadata that each body has (`TbProgramMeta`).

The other claims do not need this. What a run returns, and that none unwinds or
aborts, is about runs that end, and the machine checks these (`tbEndRun`). That
a function terminates says that it has no others. All these come together with
this claim (`BodySatisfiesEntry`). A refutation speaks of a run that reaches
`.undefined`. None of these checks gives that. Nor is an access undefined
because of a tag that a watched run adds (`tbTrackTag`, `tbWitness`). That is an
argument. The theorems `leaf_access` and `leaf_release` prove it only for one
access to a segment, or one release of a protector, through another tag in a
tree that just got the new one. -/
@[reducible] def wellFormedRunsTb (p : Program) (q : Query)
    (wellFormed : RunWatch → Prop)
    (step : RunWatch → StateTb → StepResult StateTb TerminalOut → Prop) :
    Prop :=
  match programMayBreakRefsTb p with
  | false => wellFormed unwatchedRuns
  | true => wellFormed watchedRuns ∧ EndlessRunsKeptTb (runs := watchedRuns)
    (step watchedRuns) p { bodyMeta := [] } q

/-- Profile v3 Tree Borrows `ExecutionModel` used by `mirEnvelopeModel` when
`p.mirProfileVersion = 3`. Reads per-body Tree Borrows type metadata directly
from `Body.tbMeta` consistently across entry (`ClaimEntryTb`), small-step
execution (`lookupBodyTbMeta` falling back to `body.tbMeta` when
`progMeta = { bodyMeta := [] }`), and return (`ValidMirReturnValTb`) under
`OracleGrade.unbridged "mir_profile_v3_tb"` until async Pass-2 `lean-miri`
Tree Borrows correspondence lands. The runs are those of `ofRunsTb`. Callers
needing ad-hoc metadata overrides
without rewriting `Body.tbMeta` can still use `ValidEntryArgsTbWith`,
`ValidMirReturnValTbWith`, `WellFormedTbWith`, `BehaviorTbWith`,
`DivergesTbWith`, `ReachesResultTbWith`, and `CallSiteSafetyTbWith`
directly. The last five are about the machine in scope, which by default checks
no end of a run (`RunWatch`). In a specification, this must be `runsOfTb p` for
the program `p` of the claim. A law about another program can use the same
instance, so the end of its runs is checked only if that of the runs of `p` is.
A law of this form does not say what a run that never ends does to the memory
of its caller (`EndlessRunsKeptTb`). -/
@[reducible] noncomputable def MirProfileV3Tb :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  mkMirExecutionModel
    "mir_profile_v3_tb"
    3
    (.unbridged "mir_profile_v3_tb")
    MirBodyAdmittedTb
    Body.isExternal
    mirProfileV3ModelGaps
    mirProfileV3RequiredGaps
    mirProfileV3ClaimShapeGaps
    ClaimEntryTb
    ValidMirReturnValTb
    (fun mem => validCallerMemory mem = true)
    (fun p q => wellFormedRunsTb p q
      (fun runs => WellFormedTbWith (runs := runs) p { bodyMeta := [] } q)
      fun runs => StepTbWith (runs := runs) p { bodyMeta := [] })
    (fun p q out => ofRunsTb p fun runs =>
      BehaviorTbWith (runs := runs) p { bodyMeta := [] } q out)
    (fun p q => ofRunsTb p fun runs =>
      DivergesTbWith (runs := runs) p { bodyMeta := [] } q)
    (fun p q => programChoicesExactV2 p = true ∧ ofRunsTb p fun runs =>
      ReachesResultTbWith (runs := runs) p { bodyMeta := [] } q (.fault .undefined))
    programHasUnsafeCallV2
    (fun p safetyFn q => ofRunsTb p fun runs =>
      CallSiteSafetyTbWith (runs := runs) p { bodyMeta := [] } safetyFn q)

/-- Unified MIR verified contract entry alias used by
`MirEnvelopeTheoremV1`/`MirEnvelopeTheoremV2`. -/
abbrev MirVerifiedEntry := VerifiedEntry MirSignature Query Val CallerMemory

/-- Unified MIR external callee stub alias used by
`MirEnvelopeTheoremV1`/`MirEnvelopeTheoremV2`. -/
abbrev MirAssumedStub := AssumedStub MirSignature Query Val CallerMemory

/-- Unified MIR existential UB refutation entry alias used by
`MirEnvelopeTheoremV1`/`MirEnvelopeTheoremV2`. -/
abbrev MirRefutationEntry := RefutationEntry MirSignature Query

/-- Unified MIR verification envelope alias. -/
abbrev MirVerificationEnvelope :=
  VerificationEnvelope Program Body MirSignature Query Val CallerMemory

/-! ## Direct calls in structured Profile v2 envelopes

Contracts are supplied by the same list that EnvelopeTheorem accounts for
by identity, signature, gap and realizability. No rule here admits an
external body as an entry point or assumes a postcondition of captured MIR.
Unstructured executions, indirect calls and other profiles still reject
calls without an executable body. -/

/-- Preserve the ordinary model definitionally when no call can reach
a contract. In particular a declaration alone does not change execution. -/
noncomputable def callsExternalV2 (p : Program) : Bool :=
  p.bodies.any fun b => b.basicBlocks.any fun bb =>
    match bb.terminator with
    | .call id _ _ _ _ =>
      match MirSemantics.getElem? p.bodies id with
      | some callee => callee.isExternal
      | none => false
    | _ => false

/-- Only direct Rust calls to signature-only bodies use the stub rule.
Use the ordinary call setup (see evalCallWithV2 for the pinned Call
semantics). The transient callee frame supplies the actual argument
values after moves, and the caller stack to resume on every exit. -/
noncomputable def startStubCallV2 (p : Program) (s : State) :
    Option (Body × StepResult State TerminalOut) :=
  match s.frames with
  | [] => none
  | f :: rest =>
    match activeFrameBody p f with
    | none => none
    | some b =>
      match MirSemantics.getElem? b.basicBlocks f.blockIdx with
      | none => none
      | some bb =>
        if !Nat.beq f.stmtIdx bb.statements.length then none
        else match bb.terminator with
        | .call id args dst tgt uw =>
          match MirSemantics.getElem? p.bodies id with
          | some callee =>
            if !callee.isExternal then none
            else some (callee, evalCallWithV2
              (fun prog c => AbiKind.beq c.abi .rust &&
                StubBodyStaticAdmittedV2 prog c)
              p b f rest s.mem s.callerMem id args dst tgt uw)
          | none => none
        | _ => none

/-- The envelope requires distinct identities. Check the signature here
as well so even isolated steps cannot use a mismatched summary. -/
noncomputable def stubForV2 (body : Body) :
    List MirAssumedStub → Option MirAssumedStub
  | [] => none
  | stub :: rest =>
    if stringBeq body.identity stub.identity then
      if bodyMatchesMirSignature body stub.sig then some stub else none
    else stubForV2 body rest

/-- At the boundary all current allocations, including the caller's
spilled locals, are visible. Memory can grow but cannot lose allocation
history, reuse an id, resize in place, or resurrect a dead allocation.
The stub's explicit frame can further restrict these changes. -/
def StubMemoryFitsV2 (before : MemoryState) (after : CallerMemory) : Prop :=
  after.allocations = before.allocations ∨
    ((∀ a, a ∈ before.allocations → ∃ b, b ∈ after.allocations ∧
        a.allocId = b.allocId ∧ a.alignLog2 = b.alignLog2 ∧
        a.mutability = b.mutability ∧ a.bytes.length = b.bytes.length ∧
        (a.live = false → b = a) ∧ (a.mutability = .shared → b = a)) ∧
      (∀ b, b ∈ after.allocations →
        (∃ a, a ∈ before.allocations ∧ a.allocId = b.allocId) ∨
        before.nextAllocId ≤ b.allocId))

/-- A stub may return a dangling raw pointer whose provenance occurs in
neither the caller's state nor the stub's post-memory. As at entry
(`entryMemoryForArgsV2`), reserve these identities before any caller
allocation. The next fresh id cannot decrease, even after deallocation.
This models the fresh id from "let id = self.tcx.reserve_alloc_id();"
(rust-lang/rust 8144389c895da997dbdecaa635e41d6a50be6ffd,
compiler/rustc_const_eval/src/interpret/memory.rs). -/
noncomputable def reserveStubReturnV2 (m : MemoryState) (v : Val) : MemoryState :=
  match maxValPtrAllocId v with
  | 0 => m
  | id + 1 => { m with nextAllocId := Nat.max m.nextAllocId (id + 2) }

/-- Use the full post-memory, reserving ids including dangling provenance.
Within the behavioral domain, any permitted but incompatible update
makes verification fail. Outside that domain the callee is only required
to be safe. Its possible exits still respect allocation history.
Exposure of provenance is outside this call model and is disclosed
with the stub assumptions. -/
noncomputable def resumeStubV2 (promised : Prop)
    (before : MemoryState) (m : CallerMemory)
    (k : MemoryState → StepResult State TerminalOut)
    (r : StepResult State TerminalOut) : Prop :=
  (StubMemoryFitsV2 before m ∧
    r = k { before with allocations := m.allocations
                        nextAllocId := Nat.max before.nextAllocId
                          (maxAllocAndProvId m.allocations + 1) }) ∨
  (¬ StubMemoryFitsV2 before m ∧ promised ∧ r = .fault .unsupported)

/-- One demonic, atomic step. Repeating the unchanged call site models
permitted divergence. Outside behaviorPre the stub gives only safety and
outcome validity, including allocation history and the panic strategy.
An unwind promise under abort is incompatible and faults. A failed
unsafe precondition faults even when the postcondition or frame has
no witnesses. -/
noncomputable def runStubV2 (p : Program) (before : State)
    (body : Body) (c : FnContract Query Val CallerMemory)
    (q : Query) (frame caller : FrameState) (rest : List FrameState)
    (mem : MemoryState) (r : StepResult State TerminalOut) : Prop :=
  (¬ c.effectiveSafetyPre body.isUnsafe q ∧ r = .fault .undefined) ∨
  (c.effectiveSafetyPre body.isUnsafe q ∧
    ((¬ ValidEntryArgsV2 body q ∧ r = .fault .unsupported) ∨
    (ValidEntryArgsV2 body q ∧ (
      ((c.behaviorPre q → c.effects.terminates = false) ∧ r = .step before) ∨
      (∃ v m, ValidMirReturnValV2 body v m ∧
        (c.behaviorPre q → c.postReturn q v m) ∧
        resumeStubV2 (c.behaviorPre q) mem m (fun m' =>
          evalReturnToCallerV2 p body ⟨[], .return_, false⟩
            { frame with locals := [.immediate (some v)] }
            caller rest (reserveStubReturnV2 m' v) before.callerMem) r) ∨
      (∃ m, validCallerMemory m = true ∧
        (c.behaviorPre q → c.effects.noUnwind = false ∧ c.postUnwind q m) ∧
        (c.behaviorPre q ∨ p.panicStrategy = .unwind) ∧
        resumeStubV2 (c.behaviorPre q) mem m (fun m' =>
          match p.panicStrategy with
          | .unwind => propagateUnwindV2 p m' before.callerMem (caller :: rest)
          | .abort => .fault .unsupported) r) ∨
      (∃ m, validCallerMemory m = true ∧
        (c.behaviorPre q → c.effects.noAbort = false ∧ c.postAbort q m) ∧
        resumeStubV2 (c.behaviorPre q) mem m (fun m' =>
          .done (.aborted (extractCallerMemory before.callerMem m'))) r)))))

/-- All non-stub steps retain StepV2, including formatting choices.
Direct calls to missing or incompatible summaries fail closed. -/
noncomputable def StepWithStubsV2 (stubs : List MirAssumedStub)
    (p : Program) (s : State) (r : StepResult State TerminalOut) : Prop :=
  match startStubCallV2 p s with
  | none => StepV2 p s r
  | some (_, .fault k) => r = .fault k
  | some (_, .done _) => r = .fault .unsupported
  | some (b, .step next) =>
    match next.frames, stubForV2 b stubs with
    | f :: caller :: rest, some a =>
      match extractImmediateArgs ((f.locals.drop 1).take b.argumentCount) with
      | none => r = .fault .unsupported
      | some args =>
        runStubV2 p s b a.framed ⟨args, ⟨next.mem.allocations⟩⟩
          f caller rest next.mem r
    | _, _ => r = .fault .unsupported

/-- Prefixes include the continuations of *all* contract choices. -/
inductive ReachesWithStubsV2 (stubs : List MirAssumedStub) (p : Program) :
    State → State → Prop where
  | refl (s : State) : ReachesWithStubsV2 stubs p s s
  | tail {a b c : State} :
      ReachesWithStubsV2 stubs p a b →
      StepWithStubsV2 stubs p b (.step c) →
      ReachesWithStubsV2 stubs p a c

/-- Observable steps after any finite prefix, including a fault at entry. -/
noncomputable def ReachesStubResultV2 (stubs : List MirAssumedStub)
    (p : Program) (q : Query) (r : StepResult State TerminalOut) : Prop :=
  match initStateV2 p q with
  | .error k => r = .fault k
  | .ok s₀ => ∃ s, ReachesWithStubsV2 stubs p s₀ s ∧ StepWithStubsV2 stubs p s r

/-- Separately require progress at every reachable state. A contract with
no outcomes can never prove safety by removing the call edge. -/
noncomputable def WellFormedWithStubsV2 (stubs : List MirAssumedStub)
    (p : Program) (q : Query) : Prop :=
  (∃ s₀, initStateV2 p q = .ok s₀ ∧
    ∀ s, ReachesWithStubsV2 stubs p s₀ s →
      ∃ r, StepWithStubsV2 stubs p s r) ∧
  (∀ k, ¬ ReachesStubResultV2 stubs p q (.fault k))

/-- Includes infinite repetitions at any non-terminating stub call. -/
noncomputable def DivergesWithStubsV2 (stubs : List MirAssumedStub)
    (p : Program) (q : Query) : Prop :=
  ∃ s₀, initStateV2 p q = .ok s₀ ∧
    ∃ trace : Nat → State, trace 0 = s₀ ∧
      ∀ n, StepWithStubsV2 stubs p (trace n) (.step (trace (n + 1)))

/-- Only structured Profile v2 envelopes bind assumptions to execution.
The caller must still discharge all captured unsafe calls, including
after a stub returns. Atomic stub steps enforce the declared safety
precondition in runStubV2 itself. Stub effects are confined to the
allocation snapshot, with no changes to exposed provenance. -/
@[reducible] noncomputable def MirProfileV2WithStubs
    (stubs : List MirAssumedStub) :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  { MirProfileV2 with
    modelGaps := .unverifiedDownstream "stub_no_provenance_exposure" ::
      mirProfileV2ModelGaps
    wellFormed := WellFormedWithStubsV2 stubs
    produces := MirProduces fun p q out =>
      ReachesStubResultV2 stubs p q (.done out)
    diverges := DivergesWithStubsV2 stubs
    faultsUB := fun p q => programChoicesExactV2 p = true ∧
      ReachesStubResultV2 stubs p q (.fault .undefined)
    callSafetyAt := fun p =>
      callSiteSafetyForV2 (ReachesWithStubsV2 stubs p)
        (StepWithStubsV2 stubs p) p }

/-! ## Read-only queries in structured Profile v3 envelopes

A summary abstracts an immutable observation through a shared opaque
token, with a scalar result. Besides the checked memory frame, this
requires a disclosed external assumption that the call performs no
other observable operations, including changes to permissions, tags,
thread state, allocation history or exposed provenance. The query
cannot manufacture or return any reference.

Use the interpreter's call setup and return, including its normal
protector scope. This is an external assumption, not an implementation
of the callee or permission to skip the real call boundary. -/

section

variable [runs : RunWatch]

/-- Authenticate the whole signature. The only parameter is a shared
reference to a nominal opaque handle and the output is a usize. -/
noncomputable def readOnlyQueryTb (p : Program) (b : Body) : Bool :=
  match b.locals with
  | [.int .isize false, .ref .shared (.opaqueHandle l)] =>
    !b.isUnsafe && AbiKind.beq b.abi .rust && opaqueHandleAdmitted l &&
      StubBodyStaticAdmittedTb p b
  | _ => false

/-- The ordinary direct Call rule checks moves and destination, captures
argument tags, opens the new frame and retags the argument at entry.
Only this alternative rule accepts a signature without executable MIR. -/
noncomputable def startQueryTb (p : Program) (s : StateTb) :
    Option (Body × StepResult StateTb (TerminalOut × StateTb)) :=
  match s.frames with
  | [] => none
  | f :: rest =>
    match activeFrameBody p f.frame with
    | none => none
    | some b =>
      match MirSemantics.getElem? b.basicBlocks f.frame.blockIdx with
      | none => none
      | some bb =>
        if !Nat.beq f.frame.stmtIdx bb.statements.length then none
        else match bb.terminator with
        | .call id args dst tgt uw =>
          match MirSemantics.getElem? p.bodies id with
          | some callee =>
            if !callee.isExternal then none
            else if bb.cleanup || f.pending.isSome then some (callee, .fault .unsupported)
            else some (callee, evalCallWithTb (readOnlyQueryTb p) { bodyMeta := [] }
              p b f rest s id args dst tgt uw)
          | none => none
        | _ => none

/-- An immediate scalar result has no provenance or borrow tag. The
return slot is fresh, and this declaration has no temporaries. Use the
actual return rule for the caller destination, frame exit and cleanup. -/
noncomputable def returnQueryTb (p : Program) (body : Body)
    (st : StateTb) (f caller : FrameTb) (rest : List FrameTb)
    (v : Val) : StepResult StateTb TerminalOut :=
  match f.frame.locals, f.localTags with
  | [.immediate none, arg], [.none, _] =>
    let done := { f with frame :=
      { f.frame with locals := [.immediate (some v),arg] } }
    let s := { st with frames := done :: caller :: rest }
    match evalReturnToCallerTb { bodyMeta := [] } p body
        { statements := [], terminator := .return_ } done caller rest s with
    | .step u => .step u
    | .fault k => .fault k
    | .done _ => .fault .unsupported
  | _, _ => .fault .unsupported

/-- A missing premise is a fault. The complete summary must be total
on this input. Every valid result permitted by the contract and its
explicit footprint is a choice. Any such result that changes memory
is an unsupported effect, never silently discarded. -/
noncomputable def runQueryTb (p : Program) (b : Body) (a : MirAssumedStub)
    (q : Query) (st : StateTb) (f caller : FrameTb) (rest : List FrameTb)
    (r : StepResult StateTb TerminalOut) : Prop :=
  let c := a.framed
  let covered := ValidEntryArgsTb b q ∧ c.effectiveBehaviorPre b.isUnsafe q ∧
    c.effects.terminates = true ∧ c.effects.noAbort = true ∧
    c.effects.noUnwind = true ∧ a.footprint.isSome = true
  (¬ covered ∧ r = .fault .unsupported) ∨
    (covered ∧ ∃ v m, ValidMirReturnValTb b v m ∧ c.postReturn q v m ∧
      ((m ≠ q.callerMem ∧ r = .fault .unsupported) ∨
       (m = q.callerMem ∧ r = returnQueryTb p b st f caller rest v)))

/-- Any direct external call without a matching declaration and contract
fails. Indirect calls and callbacks keep their ordinary rules, including
their rejection of external targets. -/
noncomputable def resolveQueryTb (stubs : List MirAssumedStub)
    (p : Program) (s : StateTb) (r : StepResult StateTb TerminalOut) : Prop :=
  match startQueryTb p s with
  | none => r = .fault .unsupported
  | some (_, .fault k) => r = .fault k
  | some (_, .done _) => r = .fault .unsupported
  | some (b, .step next) =>
    match next.frames, stubForV2 b stubs with
    | f :: caller :: rest, some a =>
      match extractImmediateArgs ((f.frame.locals.drop 1).take b.argumentCount) with
      | none => r = .fault .unsupported
      | some args =>
        runQueryTb p b a ⟨args, ⟨next.mem.allocations⟩⟩ next f caller rest r
    | _, _ => r = .fault .unsupported

/-- A query may only fill an unsupported edge. A successful step, undefined
behavior and an operation with a choice of results (`alignOffsetStepTb`) always
keep their ordinary semantics, even in an envelope with contracts. -/
noncomputable def StepWithQueriesTb (stubs : List MirAssumedStub)
    (p : Program) (s : StateTb) (r : StepResult StateTb TerminalOut) : Prop :=
  match evalStepTbWith p { bodyMeta := [] } 0 s with
  | .fault .unsupported =>
    if alignOffsetStepTb p s = true then StepTbWith p { bodyMeta := [] } s r
    else resolveQueryTb stubs p s r
  | _ => StepTbWith p { bodyMeta := [] } s r

/-- Prefixes include continuations following every possible answer. -/
inductive ReachesWithQueriesTb (stubs : List MirAssumedStub) (p : Program) :
    StateTb → StateTb → Prop where
  | refl (s : StateTb) : ReachesWithQueriesTb stubs p s s
  | tail {a b c : StateTb} :
      ReachesWithQueriesTb stubs p a b →
      StepWithQueriesTb stubs p b (.step c) →
      ReachesWithQueriesTb stubs p a c

noncomputable def ReachesQueryResultTb (stubs : List MirAssumedStub)
    (p : Program) (q : Query) (r : StepResult StateTb TerminalOut) : Prop :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error k => r = .fault k
  | .ok s₀ => ∃ s, ReachesWithQueriesTb stubs p s₀ s ∧ StepWithQueriesTb stubs p s r

/-- Require progress as well as absence of faults. In particular a
contradictory query contract cannot remove a reachable call edge. -/
noncomputable def WellFormedWithQueriesTb (stubs : List MirAssumedStub)
    (p : Program) (q : Query) : Prop :=
  (∃ s₀, initStateTbWith p { bodyMeta := [] } q = .ok s₀ ∧
    ∀ s, ReachesWithQueriesTb stubs p s₀ s →
      ∃ r, StepWithQueriesTb stubs p s r) ∧
  (∀ k, ¬ ReachesQueryResultTb stubs p q (.fault k))

noncomputable def DivergesWithQueriesTb (stubs : List MirAssumedStub)
    (p : Program) (q : Query) : Prop :=
  ∃ s₀, initStateTbWith p { bodyMeta := [] } q = .ok s₀ ∧
    ∃ trace : Nat → StateTb, trace 0 = s₀ ∧
      ∀ n, StepWithQueriesTb stubs p (trace n) (.step (trace (n + 1)))

end

/-- Only structured envelopes can opt into these read-only queries.
Unsafe calls in any continuation still require their own precondition. The runs
are those of `ofRunsTb`. -/
@[reducible] noncomputable def MirProfileV3WithStubs
    (stubs : List MirAssumedStub) :
    ExecutionModel Program Body MirSignature Query Val CallerMemory :=
  { MirProfileV3Tb with
    modelGaps := .unverifiedDownstream "stub_read_only_query_tb" ::
      mirProfileV3ModelGaps
    wellFormed := fun p q => wellFormedRunsTb p q
      (fun runs => WellFormedWithQueriesTb (runs := runs) stubs p q)
      fun runs => StepWithQueriesTb (runs := runs) stubs p
    produces := MirProduces fun p q out => ofRunsTb p fun runs =>
      ReachesQueryResultTb (runs := runs) stubs p q (.done out)
    diverges := fun p q => ofRunsTb p fun runs =>
      DivergesWithQueriesTb (runs := runs) stubs p q
    faultsUB := fun p q => programChoicesExactV2 p = true ∧ ofRunsTb p fun runs =>
      ReachesQueryResultTb (runs := runs) stubs p q (.fault .undefined)
    callSafetyAt := fun p safetyFn q => ofRunsTb p fun runs =>
      callSiteSafetyForTb (runs := runs) (ReachesWithQueriesTb (runs := runs) stubs p)
        (StepWithQueriesTb (runs := runs) stubs p) p { bodyMeta := [] } safetyFn q }

end Trusted.Framework

end

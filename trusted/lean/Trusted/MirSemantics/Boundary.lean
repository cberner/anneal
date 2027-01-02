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
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.State
public import Trusted.MirSemantics.Step
public import Trusted.MirSemantics.X86Dispatch

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# Outer Theorem-Stating Boundary (`Trusted.MirSemantics.Boundary`)

Execution predicates (`Step`, `Reaches`, `ReachesResult`, `WellFormed`,
`Behavior`, `Diverges`, `SatisfiesPost`) and top-level verification judgments
(`BodyVerified`, `Specs`, `Crate`, `ProgramVerified`, `CrateTheorem`,
`UnitTheorem`). Isolated from step-rule submodules so changes to the outer
human-audited theorem boundary stay diff-isolated from evolving operational
rules.
-/

/-- Relational small-step transition quantifying over admissible demonic
choices. -/
noncomputable def Step (p : Program) (s : State)
    (res : StepResult State TerminalOut) : Prop :=
  ∃ c : Choice, ValidChoice p s c ∧ evalStep p c s = res

/-- Unbounded finite-step reachability of intermediate states from `s₁` to
`s₂`. -/
inductive Reaches (p : Program) : State → State → Prop where
  | refl (s : State) : Reaches p s s
  | tail {s₁ s₂ s₃ : State} :
      Reaches p s₁ s₂ →
      Step p s₂ (.step s₃) →
      Reaches p s₁ s₃

/-- Outcome `res` is reached from `(p, q)` (either at entry via
`initState p q = .error k` or in finitely many steps from `s₀` when
`initState p q = .ok s₀`). -/
noncomputable def ReachesResult (p : Program) (q : Query)
    (res : StepResult State TerminalOut) : Prop :=
  match initState p q with
  | .error k => res = .fault k
  | .ok s₀ => ∃ s : State, Reaches p s₀ s ∧ Step p s res

/-- All-prefix well-formedness in $M_{\text{anneal}}$:
1. `initState p q = .ok s₀` and every reachable state has at least one
   admissible choice (`ValidChoice p s c`), preventing vacuous demonic choice;
   and
2. No reachable step (including `initState`) faults with `.undefined` or
   `.unsupported`. -/
noncomputable def WellFormed (p : Program) (q : Query) : Prop :=
  (∃ s₀ : State, initState p q = .ok s₀ ∧
    ∀ s : State, Reaches p s₀ s → ∃ c : Choice, ValidChoice p s c) ∧
  (∀ k : FaultKind, ¬ ReachesResult p q (.fault k))

/-- Observable terminal behavior of `(p, q)` in $M_{\text{anneal}}$. -/
noncomputable def Behavior (p : Program) (q : Query) (out : TerminalOut) :
    Prop :=
  ReachesResult p q (.done out)

/-- Divergence of `(p, q)` in $M_{\text{anneal}}$: from the initial state `s₀`,
there exists a single coherent infinite execution trace `trace : Nat → State`
starting at `s₀` (`trace 0 = s₀`) in which every transition
`trace n → trace (n + 1)` is a valid non-terminating step.

`Behavior` and `ReachesResult` describe only finite executions that stop, so
two semantics with the same finite outcomes could still differ in whether an
execution runs forever. `Diverges` makes non-termination observable alongside
finite outcomes so downstream equivalence proofs can relate both. Profile v1
`evalTerminator` fails closed as `.fault .unsupported` on every failing
`.assert` and never produces `.aborted` (the `.aborted` termination caveat
applies to Profile v2 `DivergesV2`). -/
noncomputable def Diverges (p : Program) (q : Query) : Prop :=
  ∃ s₀ : State,
    initState p q = .ok s₀ ∧
    ∃ trace : Nat → State,
      trace 0 = s₀ ∧
      ∀ n : Nat, Step p (trace n) (.step (trace (n + 1)))

/-- Universal partial-correctness contract satisfaction in
$M_{\text{anneal}}$. -/
noncomputable def SatisfiesPost (p : Program) (q : Query)
    (post : TerminalOut → Prop) : Prop :=
  WellFormed p q ∧ ∀ out : TerminalOut, Behavior p q out → post out

/-!
## Choice-Coupled Execution Predicates

Choice-indexed versions of reachability, finite prefix admissibility, outcome
reachability, terminal behavior, and divergence in $M_{\text{anneal}}$. These
predicates couple each step's demonic choice `c : Choice` across finite choice
lists `choices : List Choice` and infinite choice streams
`choiceStream : Nat → Choice` so correspondence proofs prevent cross-branch
outcome permutation when nondeterministic choices are introduced.
-/

/-- Choice-coupled finite-step reachability in $M_{\text{anneal}}$ along an
explicit sequence of admissible demonic choices. -/
inductive ReachesAtChoices (p : Program) :
    State → List Choice → State → Prop where
  | nil (s : State) : ReachesAtChoices p s [] s
  | cons {s₁ s₂ s₃ : State} {c : Choice} {cs : List Choice} :
      ValidChoice p s₁ c →
      evalStep p c s₁ = .step s₂ →
      ReachesAtChoices p s₂ cs s₃ →
      ReachesAtChoices p s₁ (c :: cs) s₃

/-- Admissible finite execution prefix in $M_{\text{anneal}}$ along `choices`,
including prefixes that stop before terminating or faulting. -/
def ValidPrefixAtChoices (p : Program) (q : Query)
    (choices : List Choice) : Prop :=
  ∃ s₀ s : State,
    initState p q = .ok s₀ ∧ ReachesAtChoices p s₀ choices s

/-- Choice-coupled outcome reachability in $M_{\text{anneal}}$: entry faults
consume `choices = []`, while post-entry transitions consume `prefixChoices ++
[c]`. -/
def ReachesResultAtChoices (p : Program) (q : Query)
    (choices : List Choice) (res : StepResult State TerminalOut) : Prop :=
  match initState p q with
  | .error k => choices = [] ∧ res = .fault k
  | .ok s₀ =>
    ∃ (prefixChoices : List Choice) (c : Choice) (s : State),
      choices = prefixChoices ++ [c] ∧
      ReachesAtChoices p s₀ prefixChoices s ∧
      ValidChoice p s c ∧
      evalStep p c s = res

/-- Choice-coupled observable terminal behavior of `(p, q)` in
$M_{\text{anneal}}$. -/
def BehaviorAtChoices (p : Program) (q : Query)
    (choices : List Choice) (out : TerminalOut) : Prop :=
  ReachesResultAtChoices p q choices (.done out)

/-- Choice-coupled divergence of `(p, q)` in $M_{\text{anneal}}$ along an
infinite choice stream `choiceStream : Nat → Choice`. -/
def DivergesAtChoices (p : Program) (q : Query)
    (choiceStream : Nat → Choice) : Prop :=
  ∃ s₀ : State,
    initState p q = .ok s₀ ∧
    ∃ trace : Nat → State,
      trace 0 = s₀ ∧
      ∀ n : Nat,
        ValidChoice p (trace n) (choiceStream n) ∧
        evalStep p (choiceStream n) (trace n) = .step (trace (n + 1))

/-!
## Multi-Body Program, Crate, and Proof-Unit Verification Judgments

The definitions below state the top-level per-body (`BodyVerified`),
program-wide (`ProgramVerified`), and captured-artifact (`CrateTheorem` and
`UnitTheorem`) obligations targeted by Anneal's verification pipeline.

Explicit semantic scoping notes for human auditors:
1. **Value-only entry memory (`callerMem = ⟨[]⟩`):** `BodyVerified` and
   `Specs.safety` quantify over value arguments `args : List Val` paired with
   empty caller memory `{ args := args, callerMem := ⟨[]⟩ }`, matching
   `initState`'s rejection of non-empty `callerMem` while pointer and reference
   entry parameters remain outside the supported domain.
2. **Multi-frame intra-crate and pinned-sysroot calls:**
   `TerminatorKind.call` pushes an intra-crate callee frame indexed in
   `p.bodies`. `callsAdmitted` refuses calls to `unsafe fn` callees, so no
   callee's `Specs.safety` is consulted at a call site; only the entry body's
   precondition constrains a run. `TerminatorKind.sysrootCall` steps into the
   pinned `sysrootNumBody op` (`core::num` verified at capture time against
   `tcx.instance_mir`); indirect and unmodeled external calls fault with
   `.fault .unsupported`.
3. **Fault-freedom vs. termination (`WellFormed` vs. `Diverges`):**
   `WellFormed` establishes absence of `.fault .undefined` (UB) and
   `.fault .unsupported` (unmodeled constructs) across all executions while
   permitting infinite loops (`Diverges`); termination or functional
   input-output contracts are expressed in `Specs.property`.
4. **Whole-crate completeness is an external producer obligation:**
   `CrateTheorem` checks `c.program.scope = .crate` and `ProgramVerified` over
   every body in `c.program.bodies`. Guaranteeing that `c.program.bodies`
   actually includes every executable body and reachable callee in the compiled
   crate (apart from the exceptions described on
   `Trusted.MirAst.VerificationScope`) is an external obligation of the capture
   producer (such as a future `anneal-rustc-capture` emitter), not checked by
   `Trusted.MirSemantics` alone. -/

/-- Override `entryDefId` of `p` to execute body `defId` as the root function in
`initState` / `WellFormed` / `Behavior`. -/
noncomputable def entryProgForBody (p : Program) (defId : DefId) : Program :=
  { p with entryDefId := defId }

/-- Check that `args` matches the parameter types `locals[1..=argumentCount]` of
`body` in length and well-formed `Val.ty?`. -/
noncomputable def ValidEntryArgs (body : Body) (args : List Val) : Prop :=
  checkArgsMatch args ((body.locals.drop 1).take body.argumentCount) = true

/-- Check that all bodies in `bodies` carry non-empty, pairwise-distinct
`identity` keys so two functions can never collide in `Specs.safety`. Uses a
single pass over `bodies` into a balanced Red-Black Tree (`IdentityRbTree`) so
crate-scale captures stay $O(N \log N)$ and shallow within Lean's default
`maxRecDepth`. -/
noncomputable def bodiesHaveUniqueIdentities (bodies : List Body) : Bool :=
  bodiesHaveUniqueIdentitiesAux bodies .empty

/-- Unconditional static admission predicate for `(p, body)`: checks 64-bit
target layout, MIR semantic profile version 1, non-empty `body.identity`,
non-external body (`!body.isExternal`), non-empty basic blocks,
`argumentCount < locals.length`, in-bounds storage annotations, well-typed
`Discriminant` and `Cast` destinations and `Assert` conditions, supported local
types (`isSupportedScalarOrUnitTy`), valid intra-crate and pinned-sysroot
call sites (`callsAdmitted`), and—whenever `body` contains any call—all bodies
in `p.bodies` (`allCallBodiesStaticAdmitted`), even when `body` has
uninhabited (`MirTy.never`) parameters and `ValidEntryArgs body args` is
vacuously empty. -/
noncomputable def BodyStaticAdmitted (p : Program) (body : Body) : Bool :=
  singleBodyStaticAdmitted p body &&
    allCallBodiesStaticAdmitted p body &&
    !body.isExternal

/-- Verification judgment for a single MIR function body `body` at index `defId`
in `p`:
1. `getElem? p.bodies defId = some body` binds `body` to the indexed function
   body in `p` (preventing callers from passing an unrelated `body`—such as an
   uninhabited `MirTy.never`-parameter stub—while executing `p.bodies[defId]`);
2. `BodyStaticAdmitted p body = true` holds unconditionally (independent of
   whether `ValidEntryArgs body args` is inhabited); and
3. For every well-typed argument list `args` (with empty `callerMem := ⟨[]⟩`),
   assuming `safetyPre args` only when `body.isUnsafe = true`, executing
   `entryProgForBody p defId` on `{ args := args }` is `WellFormed` (never
   reaches `.fault .undefined` or `.fault .unsupported`; non-terminating loops
   remain permitted unless ruled out by `Specs.property`). In Profile v1,
   failing `Assert` terminators fail closed as `.fault .unsupported` (matching
   `M_ref`'s `PurePanicHooks` while panic lang-item shims remain unmodeled,
   checked by `CanaryD17AssertPanicAbortClaim`). -/
noncomputable def BodyVerified (p : Program) (defId : DefId) (body : Body)
    (safetyPre : List Val → Prop) : Prop :=
  getElem? p.bodies defId = some body ∧
  BodyStaticAdmitted p body = true ∧
  ∀ args : List Val,
    ValidEntryArgs body args →
    (body.isUnsafe = true → safetyPre args) →
    WellFormed (entryProgForBody p defId) { args := args }

/-- Specification bundle for a captured MIR crate or proof unit:
- `safety identity args`: caller-obligation safety precondition (over value
  arguments `args` with `callerMem = ⟨[]⟩`) for an `unsafe` function with
  canonical path `identity` (ignored on safe functions, where
  `body.isUnsafe = false`);
- `property p`: functional correctness or termination specification over `p`. -/
structure Specs where
  safety : String → List Val → Prop := fun _ _ => True
  property : Program → Prop := fun _ => True

/-- Captured MIR verification subject pairing `program : Program` with its
reviewed specification bundle `specs : Specs`, so top-level obligations
(`CrateTheorem` and `UnitTheorem`) take a single captured `Crate` value. -/
structure Crate where
  program : Program
  specs : Specs := ⟨fun _ _ => True, fun _ => True⟩

/-- Verification judgment for a non-empty program `p` and `specs`:
1. `p.pointerWidthBits = 64` and `p.mirProfileVersion = 1`;
2. `p.bodies` is non-empty and `p.entryDefId < p.bodies.length` (preventing
   vacuous satisfaction on empty body lists or dangling `entryDefId`s);
3. Every body in `p.bodies` has a non-empty, pairwise-distinct `identity`
   (`bodiesHaveUniqueIdentities p.bodies = true`);
4. Every body `(defId, body)` in `p.bodies` satisfies `BodyVerified` under
   `specs.safety body.identity`; and
5. `specs.property p` holds. -/
noncomputable def ProgramVerified (p : Program) (specs : Specs) : Prop :=
  Nat.beq p.pointerWidthBits 64 = true ∧
  Nat.beq p.mirProfileVersion 1 = true ∧
  !p.bodies.isEmpty = true ∧
  Nat.blt p.entryDefId p.bodies.length = true ∧
  bodiesHaveUniqueIdentities p.bodies = true ∧
  (∀ (defId : DefId) (body : Body),
    getElem? p.bodies defId = some body →
    BodyVerified p defId body (specs.safety body.identity)) ∧
  specs.property p

/-- Top-level one-argument verification obligation for a whole-crate capture
(`c.program.scope = .crate`). Completeness of `c.program.bodies` with respect
to the compiled Rust crate (including every executable body and reachable
callee, apart from the exceptions described on
`Trusted.MirAst.VerificationScope`) is an external obligation of the capture
producer (such as a future `anneal-rustc-capture` emitter), not checked by this
predicate alone.

Profile v1 admits only programs for 64-bit targets, so the obligation is
stated for their layout, `lp64Layout`. -/
noncomputable def CrateTheorem (c : Crate) : Prop :=
  c.program.scope = .crate ∧ @ProgramVerified lp64Layout c.program c.specs

/-- Top-level one-argument verification obligation for a selected proof-unit
capture (`c.program.scope = .unit`). -/
noncomputable def UnitTheorem (c : Crate) : Prop :=
  c.program.scope = .unit ∧ @ProgramVerified lp64Layout c.program c.specs

/-!
## Profile v2 Memory- and Pointer-Aware Verification Judgments
-/

/-- Profile v2 small-step transition over `evalStepV2Choice` and
`ValidChoiceV2`. -/
noncomputable def StepV2 (p : Program) (s : State)
    (res : StepResult State TerminalOut) : Prop :=
  ∃ c : Choice, ValidChoiceV2 p s c ∧ evalStepV2Choice p c s = res

/-- Profile v2 unbounded finite-step reachability from `s₁` to `s₂`. -/
inductive ReachesV2 (p : Program) : State → State → Prop where
  | refl (s : State) : ReachesV2 p s s
  | tail {s₁ s₂ s₃ : State} :
      ReachesV2 p s₁ s₂ →
      StepV2 p s₂ (.step s₃) →
      ReachesV2 p s₁ s₃

/-- Profile v2 outcome reachability from `(p, q)` using `initStateV2` and
`StepV2`. -/
noncomputable def ReachesResultV2 (p : Program) (q : Query)
    (res : StepResult State TerminalOut) : Prop :=
  match initStateV2 p q with
  | .error k => res = .fault k
  | .ok s₀ => ∃ s : State, ReachesV2 p s₀ s ∧ StepV2 p s res

/-- Profile v2 all-prefix well-formedness (`initStateV2` succeeds, every
reachable state admits a valid choice, and no reachable step faults). -/
noncomputable def WellFormedV2 (p : Program) (q : Query) : Prop :=
  (∃ s₀ : State, initStateV2 p q = .ok s₀ ∧
    ∀ s : State, ReachesV2 p s₀ s → ∃ c : Choice, ValidChoiceV2 p s c) ∧
  (∀ k : FaultKind, ¬ ReachesResultV2 p q (.fault k))

/-- Profile v2 observable terminal behavior of `(p, q)`. -/
noncomputable def BehaviorV2 (p : Program) (q : Query) (out : TerminalOut) :
    Prop :=
  ReachesResultV2 p q (.done out)

/-- Profile v2 divergence of `(p, q)`: an infinite productive step trace from
`initStateV2 p q`. Note that a panic does not make a step trace infinite
(`.done (.aborted _)` or `.done (.unwound _)`), even though the unverified panic
runtime or hook may diverge instead of aborting or unwinding; accordingly,
`¬ DivergesV2 p q` makes no termination claim on paths that panic. -/
noncomputable def DivergesV2 (p : Program) (q : Query) : Prop :=
  ∃ s₀ : State,
    initStateV2 p q = .ok s₀ ∧
    ∃ trace : Nat → State,
      trace 0 = s₀ ∧
      ∀ n : Nat, StepV2 p (trace n) (.step (trace (n + 1)))

/-- Profile v2 universal partial-correctness contract satisfaction. -/
noncomputable def SatisfiesPostV2 (p : Program) (q : Query)
    (post : TerminalOut → Prop) : Prop :=
  WellFormedV2 p q ∧ ∀ out : TerminalOut, BehaviorV2 p q out → post out

/-- Profile v2 entry validity predicate over `q : Query`:
1. `q.callerMem` has valid distinct non-zero `allocId`s (`validCallerMemory`);
2. `q.args` matches `locals[1..=argumentCount]` (`checkArgsMatchV2`);
3. every reference (`&T`, `&mut T`, `&[T]`, `&mut [T]`) and owned heap handle
   (`Vec`, `Box`, or self-recursive struct) passed at entry, and every
   reference stored behind one at any depth (`refHolderValidV2`), obeys
   `refsValidInMemList` (reference validity plus initialized, `decodeValV2`
   pointee bytes, narrowing quantification for unsafe callers over uninit
   memory, plus owned-buffer validity and handle/buffer self-alias and cycle
   rejection via `ownedValidInMem` and `recOwnedValidFromV2`) and pairwise
   disjointness across mutable borrows and owned heap buffers — both by-value
   (including nested buffers) and reachable behind reference arguments with
   mutability narrowed by the mutability of every reference on the path
   (`valueAccessSpansList` and `spansPairwiseDisjoint`), while thin and slice
   raw pointers remain unconstrained (and wide raw `dyn Trait` pointers enforce
   valid vtable metadata while leaving their data pointers unconstrained, so
   unsafe functions must explicitly discharge raw pointer safety in
   `SpecsV2.safety`). `iteratorSlicesOkV2` asks both of the slices that a slice
   iterator behind a reference has left;
4. the heap buffers owned by the arguments, by value or through references,
   form a forest disjoint from every uniquely held argument's storage
   (`ownedTreeOkV2`, and `followedTreeOkV2` for arguments that hold a reference
   to a place that holds references);
5. on a target with pointers narrower than 64 bits, these can hold every
   address, length, capacity, and range bound in `q.args` (`argsFitTargetV2`).

Items 3 and 4 are hypotheses of `BodyVerifiedV2`, not runtime checks, so
anything they require beyond Rust's actual contract narrows the quantified
inputs. Three parts rest on rules that are not settled upstream or are
library rather than language invariants, and receipts record them as
assumptions:
- (i) Every `&T`/`&mut T`/`&[T]` argument points to an initialized, valid
  pointee. The Reference calls this point debated
  (`src/behavior-considered-undefined.md:195-199`, `rust-lang/reference`
  `ad35aca481751a06afeb23820a672b0f3b11a476`):

  > "* A reference or [`Box<T>`] must be aligned and non-null, it cannot be
  >   [dangling], and it must point to a valid value (in case of dynamically
  >   sized types, using the actual dynamic type of the pointee as determined
  >   by the metadata). Note that the last point (about pointing to a valid
  >   value) remains a subject of some debate."

  Miri does not enforce it recursively by default. If Rust relaxes it, a
  caller could legally pass `&mut u8` to uninitialized memory, and a body
  verified under this hypothesis could read it and hit UB that the proof
  never covered.
- (ii) Every non-zero-sized `&mut` argument points into a `.mut` allocation.
  Zero-byte `&mut` spans (`lay.size == 0` or `len * lay.size == 0`, such as
  `&mut ()` or promoted `.rodata` `&mut []`) are accepted in `.shared`
  allocations regardless of the backing allocation's size, because zero-byte
  spans mutate no bytes (`src/behavior-considered-undefined.md:50-57`,
  `rust-lang/reference` `ad35aca481751a06afeb23820a672b0f3b11a476`). By
  contrast, upstream `rustc` CTFE validity
  (`compiler/rustc_const_eval/src/interpret/validity.rs:778-779,821-838`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) tests the
  allocation's size (`size != Size::ZERO`) rather than the pointee span; gating
  on pointee span is intentionally more permissive for runtime callers and
  strictly widens `ValidEntryArgsV2`.
- (iii) Item 4: owned buffers form a tree. This is the safety invariant of
  `Box` and `Vec`, which own their allocation uniquely through `Unique<T>`
  (`library/core/src/ptr/unique.rs:7-15`, same pin):

  > "A wrapper around a raw non-null `*mut T` that indicates that the
  > possessor of this wrapper owns the referent. Useful for building
  > abstractions like `Box<T>`, `Vec<T>`, `String`, and `HashMap<K, V>`.
  >
  > Unlike `*mut T`, `Unique<T>` behaves "as if" it were an instance of `T`.
  > It implements `Send`/`Sync` if `T` is `Send`/`Sync`. It also implies
  > the kind of strong aliasing guarantees an instance of `T` can expect:
  > the referent of the pointer should not be modified without a unique path
  > to its owning Unique."

  (Rewrapped here.)

  It is not language-level validity, so an `unsafe` caller that passes two
  owners of one buffer, or a buffer that holds its own owner, is outside the
  quantified inputs. Without it the model admits such states, and a body that
  drops the owned value can free the storage it then writes.

  This is stricter than Rust in one case: a `Box` or `Vec` whose pointer
  carries provenance owns that allocation here even when it owns zero bytes
  (a zero-sized element type, or zero capacity), and the tree condition
  applies to it as to any other owned buffer. Rust lets such a handle point
  into storage that something else owns
  (`library/alloc/src/vec/mod.rs:552-553`, same pin):

  > "If `T` is a zero-sized type or the capacity is zero, `ptr` need
  > only be non-null and aligned."

  (Rewrapped here.) Safe code does not build them: `Vec::new` and `Box::new`
  of a zero-sized value use `NonNull::dangling`, which carries no provenance
  and owns nothing. -/
noncomputable def ValidEntryArgsV2 (body : Body) (q : Query) : Prop :=
  let paramTys := (body.locals.drop 1).take body.argumentCount
  let entryMem := entryMemoryWithCaller q.callerMem
  validCallerMemory q.callerMem = true ∧
  checkArgsMatchV2 q.args paramTys = true ∧
  refsValidInMemList entryMem paramTys q.args = true ∧
  spansPairwiseDisjoint (valueAccessSpansList entryMem paramTys q.args) = true ∧
  argsFitTargetV2 q.args (iteratorSlicesOkV2 entryMem paramTys q.args (
    if !tyListHasDynV2 paramTys then
      if tyListHasRefToHolderV2 paramTys then
        followedTreeOkV2 [] entryMem paramTys q.args = true
      else
        ownedTreeOkV2 entryMem paramTys q.args = true
    else
      refsValidInMemListWithVTables body.vtables entryMem paramTys q.args = true ∧
      spansPairwiseDisjoint
        (valueAccessSpansListWithVTables body.vtables entryMem paramTys q.args) = true ∧
      followedTreeOkV2 body.vtables entryMem paramTys q.args = true))

/-- Check that all vtable method slot indices are pairwise distinct. -/
noncomputable def vtableMethodSlotsDistinct :
    List Nat → List VTableMethodEntry → Bool
  | _, [] => true
  | seen, e :: rest =>
    !natListContains e.slotIdx seen &&
      vtableMethodSlotsDistinct (e.slotIdx :: seen) rest

/-- Static well-formedness of one `VTableMethodEntry` against `(p, concreteTy)`:
callee body exists in `p.bodies`, is non-external and safe, takes at least
`self`, and `self` (`locals[1]`) matches `.ref (shared|mut) concreteTy`. -/
noncomputable def vtableMethodEntryAdmittedV2 (p : Program)
    (concreteTy : MirTy) (e : VTableMethodEntry) : Bool :=
  match getElem? p.bodies e.callee with
  | none => false
  | some calleeBody =>
    !calleeBody.isExternal &&
      !calleeBody.isUnsafe &&
      Nat.blt 0 calleeBody.argumentCount &&
      Nat.blt calleeBody.argumentCount calleeBody.locals.length &&
      match getElem? calleeBody.locals 1 with
      | none => false
      | some recvTy =>
        MirTy.beq recvTy
          (.ref (if e.requiresMut then .mut else .shared) concreteTy)

/-- Static well-formedness of one `VTableDesc` against `p`. -/
noncomputable def vtableDescAdmittedV2 (p : Program) (vt : VTableDesc) : Bool :=
  isDynV2ConcreteTyCore vt.concreteTy &&
    (match layoutOfTyV2 vt.concreteTy with
     | none => false
     | some lay => Nat.beq lay.size vt.size && Nat.beq lay.alignLog2 vt.alignLog2) &&
    vtableMethodSlotsDistinct [] vt.methods &&
    vt.methods.all (vtableMethodEntryAdmittedV2 p vt.concreteTy)

/-- Check whether `(traitId, concreteTy)` appears in `seen`. -/
noncomputable def vtableKeyContains (traitId : Nat) (concreteTy : MirTy) :
    List (Nat × MirTy) → Bool
  | [] => false
  | (tid, cty) :: rest =>
    (Nat.beq tid traitId && MirTy.beq cty concreteTy) ||
      vtableKeyContains traitId concreteTy rest

/-- Check that `(vt.traitId, vt.concreteTy)` keys are pairwise distinct across
`vtables`, preventing duplicate entries from silently shadowing later entries
in `findVTableIdV2`. -/
noncomputable def vtableKeysDistinct :
    List (Nat × MirTy) → List VTableDesc → Bool
  | _, [] => true
  | seen, vt :: rest =>
    !vtableKeyContains vt.traitId vt.concreteTy seen &&
      vtableKeysDistinct ((vt.traitId, vt.concreteTy) :: seen) rest

/-- Return `true` when `vtables` contains at least one inhabited `VTableDesc`
matching `traitId`. -/
noncomputable def hasVTableForTraitId (traitId : Nat) : List VTableDesc → Bool
  | [] => false
  | vt :: rest =>
    (Nat.beq vt.traitId traitId && isInhabitedV2Ty vt.concreteTy) ||
      hasVTableForTraitId traitId rest

mutual
  /-- Return `true` when every `MirTy.dynTrait tid` and `MirTy.dynMetadata tid`
  appearing in `ty` has at least one matching `VTableDesc` entry in `vtables`.
  Prevents vacuously uninhabited `ValidEntryArgsV2` domains when a body
  references a trait object or metadata type with zero vtable descriptors. -/
  noncomputable def tyDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
      MirTy → Bool
    | .dynTrait tid | .dynMetadata tid => hasVTableForTraitId tid vtables
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListDynTraitIdsAdmittedV2 vtables fs
    | .ref _ p | .rawPtr _ p | .slice p | .array p _ | .vec p | .box p
    | .rangeTo p | .rangeFrom p | .range p | .option p
    | .unsafeCell p | .atomic p =>
      tyDynTraitIdsAdmittedV2 vtables p
    | .recAdt _ defn => tyDynTraitIdsAdmittedV2 vtables defn
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _ | .unit
    | .never
    | .char
    | .str | .ordering
    | .enum _
    | .recSelf _
    | .unsupported
    | .fmtFormatter | .opaqueBoxedError | .opaquePanicLocation | .opaqueHandle _
    | .fnDef _
    | .fnPtr _ => true

  /-- Elementwise `tyDynTraitIdsAdmittedV2`. -/
  noncomputable def tyListDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
      List MirTy → Bool
    | [] => true
    | t :: ts =>
      tyDynTraitIdsAdmittedV2 vtables t &&
        tyListDynTraitIdsAdmittedV2 vtables ts
end

/-- Check `tyDynTraitIdsAdmittedV2` on any `MirTy` carried by a projection. -/
noncomputable def projElemDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    ProjectionElem → Bool
  | .field _ ty => tyDynTraitIdsAdmittedV2 vtables ty
  | .deref | .constantIndex _ _ _ | .subslice _ _ _ | .downcast _ | .index _
  | .unsupported =>
    true

/-- Check `tyDynTraitIdsAdmittedV2` across all projections in `place`. -/
noncomputable def placeDynTraitIdsAdmittedV2 (vtables : List VTableDesc)
    (place : Place) : Bool :=
  place.projection.all (projElemDynTraitIdsAdmittedV2 vtables)

/-- Check `tyDynTraitIdsAdmittedV2` on `operand` (constant type or place
projections). -/
noncomputable def operandDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    Operand → Bool
  | .copy p | .move p => placeDynTraitIdsAdmittedV2 vtables p
  | .constant c => tyDynTraitIdsAdmittedV2 vtables c.ty

/-- Elementwise `operandDynTraitIdsAdmittedV2`. -/
noncomputable def operandListDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    List Operand → Bool
  | [] => true
  | op :: ops =>
    operandDynTraitIdsAdmittedV2 vtables op &&
      operandListDynTraitIdsAdmittedV2 vtables ops

/-- Check `tyDynTraitIdsAdmittedV2` on every type, place, and operand in `rv`.
-/
noncomputable def rvalueDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    Rvalue → Bool
  | .use op | .useRetag op | .unaryOp _ op =>
    operandDynTraitIdsAdmittedV2 vtables op
  | .binaryOp _ lhs rhs =>
    operandDynTraitIdsAdmittedV2 vtables lhs &&
      operandDynTraitIdsAdmittedV2 vtables rhs
  | .cast _ op ty =>
    operandDynTraitIdsAdmittedV2 vtables op &&
      tyDynTraitIdsAdmittedV2 vtables ty
  | .discriminant p | .ref _ p | .addressOf _ p | .fakeAddressOf p =>
    placeDynTraitIdsAdmittedV2 vtables p
  | .aggregateTuple fields =>
    operandListDynTraitIdsAdmittedV2 vtables fields
  | .aggregateArray elemTy elems =>
    tyDynTraitIdsAdmittedV2 vtables elemTy &&
      operandListDynTraitIdsAdmittedV2 vtables elems
  | .repeat_ op elemTy _ =>
    operandDynTraitIdsAdmittedV2 vtables op &&
      tyDynTraitIdsAdmittedV2 vtables elemTy
  | .aggregateRangeTo elemTy op | .aggregateRangeFrom elemTy op =>
    tyDynTraitIdsAdmittedV2 vtables elemTy &&
      operandDynTraitIdsAdmittedV2 vtables op
  | .aggregateRange elemTy startOp endOp =>
    tyDynTraitIdsAdmittedV2 vtables elemTy &&
      operandDynTraitIdsAdmittedV2 vtables startOp &&
      operandDynTraitIdsAdmittedV2 vtables endOp
  | .aggregateOption _ innerTy none =>
    tyDynTraitIdsAdmittedV2 vtables innerTy
  | .aggregateOption _ innerTy (some op) =>
    tyDynTraitIdsAdmittedV2 vtables innerTy &&
      operandDynTraitIdsAdmittedV2 vtables op
  | .aggregateStruct structTy fields | .aggregateAdtEnum structTy _ fields =>
    tyDynTraitIdsAdmittedV2 vtables structTy &&
      operandListDynTraitIdsAdmittedV2 vtables fields
  | .aggregateUnion unionTy _ valOp =>
    tyDynTraitIdsAdmittedV2 vtables unionTy &&
      operandDynTraitIdsAdmittedV2 vtables valOp
  | .aggregateRawPtr pointeeTy _ dataOp metaOp =>
    tyDynTraitIdsAdmittedV2 vtables pointeeTy &&
      operandDynTraitIdsAdmittedV2 vtables dataOp &&
      operandDynTraitIdsAdmittedV2 vtables metaOp
  | .reifyFnPtr _ opnd ty =>
    operandDynTraitIdsAdmittedV2 vtables opnd &&
      tyDynTraitIdsAdmittedV2 vtables ty
  | .aggregateOrdering _ | .unsupported => true

/-- Check `tyDynTraitIdsAdmittedV2` on `stmt`. -/
noncomputable def stmtDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    StatementKind → Bool
  | .assign dst rv =>
    placeDynTraitIdsAdmittedV2 vtables dst &&
      rvalueDynTraitIdsAdmittedV2 vtables rv
  | .placeMention p => placeDynTraitIdsAdmittedV2 vtables p
  | .intrinsicAssume cond => operandDynTraitIdsAdmittedV2 vtables cond
  | .intrinsicCopyNonoverlapping elem src dst count =>
    tyDynTraitIdsAdmittedV2 vtables elem &&
      operandDynTraitIdsAdmittedV2 vtables src &&
      operandDynTraitIdsAdmittedV2 vtables dst &&
      operandDynTraitIdsAdmittedV2 vtables count
  | .setDiscriminant p _ => placeDynTraitIdsAdmittedV2 vtables p
  | .storageLive _ | .storageDead _ | .nop | .unsupported => true

/-- Check `tyDynTraitIdsAdmittedV2` on every `MirTy` carried by a
`CoreCallOp`. -/
noncomputable def coreCallOpDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    CoreCallOp → Bool
  | .sliceIndexRange _ ty | .sliceIndexRangeFrom _ ty | .sliceIsEmpty ty
  | .sliceIndexRangeTo _ ty | .sliceGet ty | .sliceLast ty
  | .sliceGetRange ty | .sliceCopyWithin ty
  | .sliceCopyFromSlice ty | .sliceAsChunksMut ty _
  | .sliceSplitAt _ ty
  | .memReplace ty
  | .memSizeOf ty
  | .memZeroed ty
  | .memSizeOfVal ty
  | .memAlignOfVal ty
  | .optionIsSome ty
  | .optionIsNone ty
  | .optionTake ty
  | .optionBorrow _ ty | .optionExpect ty
  | .optionUnwrap ty
  | .tryBranchOption ty
  | .fromResidualOption ty
  | .defaultVal ty
  | .ptrAdd _ ty
  | .ptrIsNull _ ty
  | .ptrIsAligned _ ty
  | .ptrAlignOffset _ ty
  | .ptrReadUnaligned _ ty
  | .ptrWriteUnaligned ty
  | .ptrCopyNonoverlapping _ ty
  | .ptrCopyFromNonoverlapping ty
  | .memSwap ty
  | .ptrOffset _ ty
  | .ptrSub _ ty
  | .ptrWrappingOffset _ ty
  | .ptrWrappingAdd _ ty
  | .ptrWrappingSub _ ty
  | .ptrByteOffset _ ty
  | .ptrByteAdd _ ty
  | .ptrByteSub _ ty
  | .ptrWrappingByteOffset _ ty
  | .ptrWrappingByteAdd _ ty
  | .ptrWrappingByteSub _ ty
  | .ptrNull _ ty
  | .ptrSliceFromRawParts _ ty
  | .ptrRead _ ty
  | .ptrWrite ty
  | .ptrCopy _ ty
  | .ptrCopyFrom ty
  | .ptrSwap ty
  | .sliceAsPtr ty
  | .sliceAsMutPtr ty
  | .sliceFromRawParts ty
  | .sliceFromRawPartsMut ty
  | .manuallyDropNew ty
  | .manuallyDropIntoInner ty
  | .manuallyDropDeref _ ty
  | .maybeUninitUninit ty | .maybeUninitNew ty | .maybeUninitZeroed ty
  | .maybeUninitWrite ty | .maybeUninitAsPtr ty | .maybeUninitAsMutPtr ty
  | .maybeUninitAssumeInit ty | .maybeUninitAssumeInitRead ty
  | .maybeUninitAssumeInitRef ty | .maybeUninitAssumeInitMut ty
  | .nonNullNewUnchecked ty
  | .unsafeCellNew ty | .unsafeCellGet ty | .unsafeCellRawGet ty
  | .unsafeCellGetMut ty | .unsafeCellIntoInner ty
  | .cellNew ty | .cellAsPtr ty | .cellGet ty | .cellSet ty
  | .cellReplace ty | .cellGetMut ty | .cellIntoInner ty
  | .atomicNew ty | .atomicLoad ty | .atomicStore ty | .atomicSwap ty
  | .atomicCompareExchange ty | .atomicCompareExchangeWeak ty
  | .atomicFetchAdd ty | .atomicFetchSub ty | .atomicFetchAnd ty
  | .atomicFetchOr ty | .atomicFetchXor ty | .atomicFetchMax ty
  | .atomicFetchMin ty | .atomicAsPtr ty | .atomicGetMut ty
  | .atomicIntoInner ty
  | .arrayEq ty _ | .vecNew ty | .vecWithCapacity ty | .vecAsPtr _ ty
  | .boxNew ty
  | .sliceFirstChunk ty _ | .sliceLastChunk ty _ | .sliceAsChunks ty _
  | .arrayRefTryFromSlice ty _ | .arrayTryFromSlice ty _
  | .partialEqNe ty | .scalarClone ty
  | .simdSplat ty | .simdFromArray ty | .simdToArray ty
  | .x86MulEpu32 ty | .x86Set1Epi32 ty | .x86SetEpi64 ty
  | .x86SrliEpi64 ty _ | .x86SlliEpi64 ty _ | .x86ShuffleEpi32 ty _
  | .neonLd1 ty | .neonSt1 ty
  | .simdAdd ty | .simdSub ty | .simdMul ty | .simdDiv ty | .simdRem ty
  | .simdShl ty | .simdShr ty | .simdAnd ty | .simdOr ty | .simdXor ty
  | .simdEq ty | .simdNe ty | .simdLt ty | .simdLe ty | .simdGt ty
  | .simdGe ty =>
    tyDynTraitIdsAdmittedV2 vtables ty
  | .tryBranchResult ok err | .fromResidualResult ok err
  | .resultIsOk ok err | .resultIsErr ok err | .resultUnwrap ok err =>
    tyDynTraitIdsAdmittedV2 vtables ok && tyDynTraitIdsAdmittedV2 vtables err
  | .sliceLen | .sliceGetUncheckedRangeTo | .sliceGetUncheckedRangeFrom
  | .sliceGetUncheckedRange | .sliceGetUncheckedIndex
  | .numIsMultipleOf _ _ | .numNextMultipleOf _ _ | .numDivCeil _ _
  | .numMidpoint _ _
  | .numCheckedAdd _ _ | .numCheckedMul _ _ | .numCheckedSub _ _
  | .numCheckedShl _ _ | .numSaturatingAdd _ _ | .numSaturatingSub _ _
  | .numSaturatingMul _ _ | .numWrappingShl _ _
  | .numWrappingShr _ _ | .numRotateLeft _ _ | .numRotateRight _ _
  | .numLeadingZeros _ _ | .numCountOnes _ _
  | .numTrailingZeros _ _ | .numCountZeros _ _ | .numSwapBytes _ _
  | .numReverseBits _ _ | .numToLe _ _ | .numFromLe _ _ | .numToBe _ _
  | .numFromBe _ _ | .numNextPowerOfTwo _ _ | .numIsPowerOfTwo _
  | .numOverflowingAdd _ _ | .numOverflowingSub _ _ | .numOverflowingMul _ _
  | .nonZeroGet _ _ | .nonZeroNew _ _ | .nonZeroNewUnchecked _ _
  | .cmpMin _ _ | .cmpMax _ _ | .strAsBytes | .ptrCast _ | .cmpClamp _ _ | .fmtWriteStr
  | .x86Detect _ _ | .x86 _ | .neonDetect
  | .neonReinterpretU64U8 | .neonMovnU64 | .neonShrnU64 _ | .neonExtU64 _
  | .neonShrU64 _ | .neonShlU64 _ | .neonMullU32 | .neonMlalU32
  | .neonReinterpretU32U8 | .neonUzp1U32 | .neonUzp2U32
  | .neonGetLowU32 | .neonMlalHighU32
  | .refIntPartialEq _ _ _ | .refIntOrdCmp _ _ | .unitPartialEq _
  | .byteSliceCmp _ _ | .orderingTest _ | .orderingEq _ | .arrayAsSlice | .sliceAsRefBytes
  | .sliceSortByKey _
  | .rangeInclusiveNew
  | .rangeRev
  | .optionFallback _ | .resultMapSome | .boolThenSome | .rangeIntoIter
  | .rangeNext
  | .cowAsBytes
  | .cowClone
  | .cowFromSlice
  | .cowFromVec
  | .cowIdentity
  | .cowIntoOwned
  | .borrowKey | .rangeFullBound | .rangeKeyBound _
  | .boundAsRef
  | .vecIndexFull
  | .vecIndexRange
  | .arcServiceRef
  | .arcAsBytes
  | .arcCloneBytes
  | .boundMapBytes
  | .sliceToVecBytes
  | .iterChain
  | .rangeIsEmpty
  | .optionOrRange
  | .optionEqWordRef
  | .vecIsEmpty | .vecClearWord | .vecTakeWord
  | .sliceFirstWord | .sliceReverseWord | .optionGtWordRef
  | .dequeExtend
  | .dequePushFront
  | .dequeReserve
  | .dequeLen
  | .vecExtendMove
  | .optionMapToVec
  | .vecIntoIterNextBack
  | .vecIntoIterRev
  | .optionVecAsDeref
  | .optionCloneVec
  | .sliceLastMut
  | .vecPop
  | .sliceToVecUsize
  | .strToString
  | .stringAsStr
  | .vecIntoIter
  | .vecIntoIterNext
  | .vecCollectOwned
  | .sliceTake
  | .sliceMap
  | .sliceTakeWhile
  | .rangeLen
  | .rangeClone
  | .sliceWindows
  | .sliceIter
  | .sliceIntoIter
  | .sliceEnumerate
  | .sliceZip
  | .sliceChunksExact
  | .sliceNext
  | .iterator _
  | .usizeUncheckedSub
  | .intToLeBytes _ _ | .intFromLeBytes _ _ | .intToBeBytes _ _
  | .intFromBeBytes _ _ | .intToNeBytes _ _ | .intFromNeBytes _ _
  | .intFrom _ _ _ _ | .intTryFrom _ _ _ _
  | .panicAbort | .vecLen | .vecPush | .vecPushPath | .vecResize | .vecExtendFromSlice
  | .vecIndex | .vecIndexMut | .vecDeref | .vecDerefMut | .vecReserve
  | .boxFromVec | .boxDeref | .boxDerefMut | .boxClone
  | .atomicFence | .atomicCompilerFence | .spinLoop => true
  | .slice op => op.types.all (tyDynTraitIdsAdmittedV2 vtables)
  | .vec op => op.types.all (tyDynTraitIdsAdmittedV2 vtables)
  | .btreeSet op => op.types.all (tyDynTraitIdsAdmittedV2 vtables)
  | .structural op => op.types.all (tyDynTraitIdsAdmittedV2 vtables)

/-- Check `tyDynTraitIdsAdmittedV2` on any `MirTy` carried by `CallVia`. -/
noncomputable def callViaDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    CallVia → Bool
  | .boxClone pointee => tyDynTraitIdsAdmittedV2 vtables pointee
  | .pathCollect _ _ | .resultAndThen | .resultInspectErr | .optionInsertWith
  | .boundMap | .boolThen | .optionMap | .optionNoneOr | .optionMapOr | .windowsAll | .mappedSum | .collectMap | .mapNext | .chainNext _ | .extendMap | .prefixCount
  | .refPartialEq _ | .partialOrd _ _ => true

/-- Check that every `traitId` referenced in `term` (directly via
`.vtableCall`, or via types in operands, destination place, `CoreCallOp`, or
`CallVia`) has at least one matching `VTableDesc` in `vtables`. -/
noncomputable def terminatorDynTraitIdsAdmittedV2 (vtables : List VTableDesc) :
    TerminatorKind → Bool
  | .goto _ | .return_ | .unreachable | .unwindResume | .unsupported => true
  | .switchInt discr _ => operandDynTraitIdsAdmittedV2 vtables discr
  | .assert cond _ _ _ _ => operandDynTraitIdsAdmittedV2 vtables cond
  | .call _ args dst _ _ | .sysrootCall _ args dst _ _
  | .callNe _ args dst _ _ =>
    operandListDynTraitIdsAdmittedV2 vtables args &&
      placeDynTraitIdsAdmittedV2 vtables dst
  | .coreCall op args dst _ _ =>
    coreCallOpDynTraitIdsAdmittedV2 vtables op &&
      operandListDynTraitIdsAdmittedV2 vtables args &&
      placeDynTraitIdsAdmittedV2 vtables dst
  | .callVia via _ args dst _ _ =>
    callViaDynTraitIdsAdmittedV2 vtables via &&
      operandListDynTraitIdsAdmittedV2 vtables args &&
      placeDynTraitIdsAdmittedV2 vtables dst
  | .vtableCall traitId _ args dst _ _ =>
    hasVTableForTraitId traitId vtables &&
      operandListDynTraitIdsAdmittedV2 vtables args &&
      placeDynTraitIdsAdmittedV2 vtables dst
  | .callIndirect _ func args dst _ _ =>
    operandDynTraitIdsAdmittedV2 vtables func &&
      operandListDynTraitIdsAdmittedV2 vtables args &&
      placeDynTraitIdsAdmittedV2 vtables dst
  | .osSync _ _ _ _ _ => false
  | .drop place _ _ => placeDynTraitIdsAdmittedV2 vtables place

/-- Check `stmtDynTraitIdsAdmittedV2` and `terminatorDynTraitIdsAdmittedV2` on
one basic block. -/
noncomputable def bbDynTraitIdsAdmittedV2 (vtables : List VTableDesc)
    (bb : BasicBlock) : Bool :=
  bb.statements.all (stmtDynTraitIdsAdmittedV2 vtables) &&
    terminatorDynTraitIdsAdmittedV2 vtables bb.terminator

/-- Return `true` when every `traitId` referenced by any `.dynTrait`,
`.dynMetadata`, or `.vtableCall` in `body` (locals, statements, rvalues, and
terminators) has at least one matching `VTableDesc` entry in `vtables`.
Ensures `Body.vtables := []` / `Program.vtables := []` defaults fail closed on
every body mentioning trait objects and prevents vacuously uninhabited
`ValidEntryArgsV2` domains. -/
noncomputable def bodyDynTraitIdsAdmittedV2 (vtables : List VTableDesc)
    (body : Body) : Bool :=
  tyListDynTraitIdsAdmittedV2 vtables body.locals &&
    body.basicBlocks.all (bbDynTraitIdsAdmittedV2 vtables)

/-- Static admission and body-to-program consistency of `p.vtables` and
`body.vtables` (reduces to `true` by `rfl` when both are empty and `body`
references no `dynTrait`/`dynMetadata`/`vtableCall`). -/
noncomputable def programVTablesAdmittedV2 (p : Program) (body : Body) : Bool :=
  ((p.vtables.isEmpty && body.vtables.isEmpty) ||
      vtableDescListBeq body.vtables p.vtables) &&
    Nat.blt p.vtables.length (Nat.pow 2 tp.ptrBits) &&
    vtableKeysDistinct [] p.vtables &&
    p.vtables.all (vtableDescAdmittedV2 p) &&
    bodyDynTraitIdsAdmittedV2 p.vtables body

/-- A function that the capturing session compiles has the features of that
build as well as its own. The pinned compiler gives LLVM both sets for every
function:
`let target_features =
global_features.chain(function_features).intersperse(",").collect::<String>();`
This compares recorded features. That the machine has the features of the build
is an assumption of the receipt. A body from an `--extern` crate may have been
compiled without them, and then only that assumption lets the body enter a
callee that needs them.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_llvm/src/attributes.rs#L356-L367 -/
noncomputable def buildCoversX86 (p : Program) (body : Body)
    (required : X86Requirement) : Bool :=
  coversX86 (x86Available p body) required

/-- Core calls that model an x86 instruction or CPU query. Upstream compiles
the intrinsics under
"#[cfg(any(target_arch = \"x86\", target_arch = \"x86_64\", doc))]" and the
detector under "@CFG: any(target_arch = \"x86\", target_arch = \"x86_64\");",
so no other target can call them. Every new x86 operation of `CoreCallOp` must
be listed here: the last arm treats an unlisted one as portable.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/stdarch/crates/core_arch/src/mod.rs#L338-L340
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/arch/x86.rs#L18-L21 -/
noncomputable def isX86CoreCall : CoreCallOp → Bool
  | .x86Detect _ _ | .x86MulEpu32 _ | .x86Set1Epi32 _ | .x86SetEpi64 _
  | .x86SrliEpi64 _ _ | .x86SlliEpi64 _ _ | .x86ShuffleEpi32 _ _
  | .x86 _ => true
  | _ => false

/-- Core calls that model a NEON instruction or the NEON detector. Upstream
compiles the intrinsics under
"#[cfg(any(target_arch = \"aarch64\", target_arch = \"arm64ec\", doc))]" and
the detector under
"@CFG: any(target_arch = \"aarch64\", target_arch = \"arm64ec\");", so no
`x86_64` target can call them. Every new NEON operation of `CoreCallOp` must be
listed here: the last arm treats an unlisted one as portable.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/stdarch/crates/core_arch/src/mod.rs#L345-L347
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/arch/aarch64.rs#L4-L5 -/
noncomputable def isNeonCoreCall : CoreCallOp → Bool
  | .neonDetect | .neonLd1 _ | .neonSt1 _ | .neonReinterpretU64U8
  | .neonMovnU64 | .neonShrnU64 _ | .neonExtU64 _ | .neonShrU64 _
  | .neonShlU64 _ | .neonMullU32 | .neonMlalU32 => true
  | .neonReinterpretU32U8 | .neonUzp1U32 | .neonUzp2U32
  | .neonGetLowU32 | .neonMlalHighU32 => true
  | _ => false

/-- Whether a program and one of its bodies ask only for instructions that the
CPU has: those of x86 if `x86` holds, and those of NEON if `neon` holds. -/
noncomputable def machineAdmittedV2 (x86 neon : Bool) (p : Program)
    (body : Body) : Bool :=
  (x86 || p.targetFeature.isEmpty && body.targetFeature.isEmpty) &&
    body.basicBlocks.all (fun bb =>
      match bb.terminator with
      | .coreCall op _ _ _ _ =>
        (x86 || !isX86CoreCall op) && (neon || !isNeonCoreCall op)
      | _ => true)

/-- Whether the machine of the semantics (`ByteOrder`) stores integers in the
byte order of `target` (`targetByteOrder`). -/
noncomputable def byteOrderAdmittedV2 (target : CaptureTarget) : Bool :=
  match profileV2TargetEndian, (targetByteOrder target).endian with
  | .little, .little => true
  | .big, .big => true
  | _, _ => false

/-- A body may use only the machine that `Program.target` names. An `aarch64`
CPU has no `x86` feature that the build could enable or that a body could
require on entry, detect, or execute, and an `x86` CPU has no NEON. The
hard-float `aarch64` targets enable NEON for the whole program, so NEON calls
there need no further requirement. The same holds for `aarch64_be`. The
soft-float `aarch64` target excludes NEON, and a `riscv64` CPU has neither `x86`
features nor NEON, so programs for these two use neither. The `armv7` target
enables no vector extension, and its NEON intrinsics are other functions than
the modeled `aarch64` ones, so it admits neither. Nor do `thumbv6m` and
`msp430`, which have no vector unit, or `wasm32`, whose vector instructions are
not modeled. An `s390x` or `powerpc` CPU has neither. This fails closed on a
capture whose target field and contents disagree.

The semantics runs on a machine of one byte order, and a program for a target
of the other one is refused (`byteOrderAdmittedV2`).

Static admission in Profiles v2 and v3 and of concurrent thread entries reaches
this check. Profile v1 does not: `BodyStaticAdmitted` ignores `Program.target`
and `Body.targetFeature`, and its machine runs no core call. -/
noncomputable def targetMachineAdmittedV2 (p : Program) (body : Body) : Bool :=
  byteOrderAdmittedV2 p.target &&
  match p.target with
  | .x86_64UnknownLinuxGnu => machineAdmittedV2 true false p body
  | .aarch64UnknownLinuxGnu => machineAdmittedV2 false true p body
  | .x86_64UnknownLinuxMusl => machineAdmittedV2 true false p body
  | .x86_64PcWindowsMsvc => machineAdmittedV2 true false p body
  | .riscv64gcUnknownLinuxGnu => machineAdmittedV2 false false p body
  | .x86_64AppleDarwin => machineAdmittedV2 true false p body
  | .aarch64LinuxAndroid => machineAdmittedV2 false true p body
  | .aarch64AppleDarwin => machineAdmittedV2 false true p body
  | .aarch64PcWindowsMsvc => machineAdmittedV2 false true p body
  | .aarch64BeUnknownLinuxGnu => machineAdmittedV2 false true p body
  | .aarch64UnknownNoneSoftfloat => machineAdmittedV2 false false p body
  | .armv7UnknownLinuxGnueabihf => machineAdmittedV2 false false p body
  | .s390xUnknownLinuxGnu => machineAdmittedV2 false false p body
  | .powerpcUnknownLinuxGnu => machineAdmittedV2 false false p body
  | .thumbv6mNoneEabi => machineAdmittedV2 false false p body
  | .wasm32UnknownUnknown => machineAdmittedV2 false false p body
  | .msp430NoneElf => machineAdmittedV2 false false p body
  | .i686UnknownLinuxGnu => machineAdmittedV2 true false p body
  | .x86_64UnknownLinuxGnux32 => machineAdmittedV2 true false p body
  | .aarch64UnknownLinuxGnuIlp32 => machineAdmittedV2 false true p body

/-- Whether `tp` has the pointer width and the alignments of the target that
`p` names. `ProgramVerifiedV2` and the envelopes of `Trusted.Framework` speak
about `p` with the layout `tp`, whatever it is, so without this check they could
hold for a run with the layout of another target. -/
noncomputable def targetLayoutAdmittedV2 (p : Program) : Bool :=
  PtrWidth.beq tp.ptrWidth p.target.layoutProfile.ptrWidth &&
    AbiAlignTable.beq tp.aligns p.target.layoutProfile.aligns

/-- A call must establish the callee's hardware requirement. The pinned compiler
checks "Target features enabled in callee's `#[target_feature]` but missing in
caller's `#[target_feature]`." An unsafe block can satisfy the compiler's syntax
check but cannot establish feature availability. A direct call can also rely on
the detectors that guard its block. For indirect calls the runtime callee is
unknown. Conservatively check all possible bodies, including those reached
through vtables.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_build/src/check_unsafety.rs#L417-L457
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_build/src/check_unsafety.rs#L658-L659 -/
noncomputable def targetCallsAdmittedV2 (p : Program) (body : Body) : Bool :=
  targetMachineAdmittedV2 p body && body.basicBlocks.zipIdx.all (fun e =>
    match e.1.terminator with
    | .call id _ _ _ _ =>
      match getElem? p.bodies id with
      | none => false
      | some b =>
        x86CallCovered (x86Available p body) b.targetFeature body e.2
    | .callVia (.chainNext inserted) kept _ _ _ _ =>
      match getElem? p.bodies inserted, getElem? p.bodies kept with
      | some a, some b =>
        buildCoversX86 p body a.targetFeature && buildCoversX86 p body b.targetFeature
      | _, _ => false
    | .callNe id _ _ _ _ | .callVia _ id _ _ _ _ =>
      match getElem? p.bodies id with
      | none => false
      | some b => buildCoversX86 p body b.targetFeature
    | .callIndirect _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _ =>
      p.bodies.all (fun b => buildCoversX86 p body b.targetFeature)
    | _ => true)

/-- Whether `body` casts a pointer to an integer. -/
noncomputable def bodyMakesAddressV2 (body : Body) : Bool :=
  body.basicBlocks.any fun bb => bb.statements.any fun stmt =>
    match stmt with
    | .assign _ (.cast .ptrToInt _ _) => true
    | _ => false

/-- The locals of `body` that get an address: the result of a cast of a pointer
to an integer, or a copy of such a local that comes later in the list of
blocks. `stmtConfinesAddressesV2` refuses every other copy. -/
noncomputable def addressLocalsV2 (body : Body) : List LocalId :=
  body.basicBlocks.foldl (fun known bb =>
    bb.statements.foldl (fun known stmt =>
      match stmt with
      | .assign dst (.cast .ptrToInt _ _) => dst.localId :: known
      | .assign dst (.use op) =>
        if known.any (operandMentionsLocalV2 · op) then dst.localId :: known
        else known
      | _ => known) known) []

/-- Whether `p` is one of the locals `addrs`, and no part of one. -/
noncomputable def isAddressPlaceV2 (addrs : List LocalId) (p : Place) : Bool :=
  p.projection.isEmpty && addrs.any (Nat.beq p.localId)

/-- Whether `op` is the value of one of the locals `addrs`. -/
noncomputable def isAddressOperandV2 (addrs : List LocalId) : Operand → Bool
  | .copy p | .move p => isAddressPlaceV2 addrs p
  | .constant _ => false

/-- Whether an integer type has the width of an address, so that a cast to it
keeps every bit of a 64-bit address. Other targets have no addresses
(`allocAddrRepresentable`). -/
noncomputable def isAddressTyV2 : MirTy → Bool
  | .int .isize _ | .int .i64 _ => true
  | _ => false

/-- Whether `stmt` only passes on what is in the locals `addrs`:

- a cast of a pointer to an integer gives an address to one of them;
- an assignment copies one of them to another;
- a cast of an integer to a pointer uses one of them.

Nothing else may name them, and nothing else may write to them. -/
noncomputable def stmtConfinesAddressesV2 (addrs : List LocalId) :
    StatementKind → Bool
  | .storageLive _ | .storageDead _ | .nop | .unsupported => true
  | .assign dst rv =>
    let others := !addrs.any (fun l =>
      placeMentionsLocalV2 l dst || rvalueMentionsLocalV2 l rv)
    match rv with
    | .cast .ptrToInt op ty =>
      isAddressPlaceV2 addrs dst && isAddressTyV2 ty &&
        !addrs.any (operandMentionsLocalV2 · op)
    | .use op =>
      if isAddressOperandV2 addrs op then isAddressPlaceV2 addrs dst else others
    | .cast .intToPtr op _ =>
      if isAddressOperandV2 addrs op then
        !addrs.any (placeMentionsLocalV2 · dst)
      else others
    | _ => others
  | .placeMention p | .setDiscriminant p _ =>
    !addrs.any (placeMentionsLocalV2 · p)
  | .intrinsicAssume op => !addrs.any (operandMentionsLocalV2 · op)
  | .intrinsicCopyNonoverlapping _ src dst count =>
    !addrs.any (operandListMentionsLocalV2 · [src, dst, count])

/-- Whether `body` casts an integer to a pointer that can be the address of an
allocation in the model, and is none of the locals `addrs`. A constant below the
first address (`allocBaseAddr`) is not one. -/
noncomputable def bodyGuessesAddressV2 (addrs : List LocalId) (body : Body) :
    Bool :=
  body.basicBlocks.any fun bb => bb.statements.any fun stmt =>
    match stmt with
    | .assign _ (.cast .intToPtr (.constant ⟨_, .scalar bits⟩) _) =>
      !Nat.blt bits.toNat allocBaseAddrStride
    | .assign _ (.cast .intToPtr op _) => !isAddressOperandV2 addrs op
    | _ => false

/-- Whether what `body` does is the same for every address that the allocations
of a run may have.

The model gives allocation `n` the address `n * 2^32` (`allocBaseAddr`). In a
real run, any address that has the alignment of the allocation is possible, and
two allocations may be neighbors. So a claim must not depend on an address
(#152).

- The integer that a cast of a pointer makes may only be cast to a pointer
  again (`stmtConfinesAddressesV2`). It stays in locals of this body that are no
  arguments and not the returned value, and no terminator uses them. Then the
  second cast gives back the same pointer, if its allocation is still live.
- If a body of `p` makes such an integer, `body` may cast no other integer to a
  pointer (`bodyGuessesAddressV2`). It could be the address in the model by
  chance, as the constant `1 << 32` is. `evalPtrToIntCastV2` does the same for
  the number of a pointer without provenance.

`ptr::is_aligned` answers only what holds at every address (`ptrIsAligned`), and
a comparison of raw pointers faults. Nothing else shows an address. A body that
reads the bytes of a pointer as an integer gets no address, but it may get the
offset of the pointer in its allocation (#151). -/
noncomputable def bodyConfinesAddressesV2 (p : Program) (body : Body) : Bool :=
  let addrs := addressLocalsV2 body
  (addrs.isEmpty ||
    addrs.all (Nat.blt body.argumentCount ·) &&
    body.basicBlocks.all fun bb =>
      bb.statements.all (stmtConfinesAddressesV2 addrs) &&
      !addrs.any (terminatorMentionsLocalV2 · bb.terminator)) &&
  (!bodyGuessesAddressV2 addrs body || !p.bodies.any bodyMakesAddressV2)

/-- Check addresses, the data layout, hardware, self-recursive types, and
vtables together to preserve `BodyStaticAdmittedV2`'s 14-conjunct boolean shape.
-/
noncomputable def programRecTysAndVTablesAdmittedV2 (p : Program) (body : Body) :
    Bool :=
  bodyConfinesAddressesV2 p body && targetLayoutAdmittedV2 p &&
    targetCallsAdmittedV2 p body && programRecTysAdmittedV2 p &&
    programVTablesAdmittedV2 p body

/-- Unconditional static admission predicate for executable (non-external)
Profile v2 bodies (`p.mirProfileVersion = 2`, `body.isExternal = false`) and
`(p, body)`, which also rejects bodies that mix reference and non-fake
raw-pointer locals outside `singleArrayAccessV2` (`bodyMixesRefsAndRawPtrsV2`),
misuse `Rvalue.fakeAddressOf` (`bodyFakeAddressOfValidV2`), return a reference
to a place that holds references (`bodyReturnsNestedRefV2`), take a reference or
a heap buffer in a cell (`bodyTakesPtrInCellV2`),
let an address reach anything but a pointer (`bodyConfinesAddressesV2`), belong
to a program whose self-recursive struct types are ill-formed or incoherent
(`programRecTysAdmittedV2`), or carry incoherent vtable descriptors
(`programVTablesAdmittedV2`). -/
noncomputable def BodyStaticAdmittedV2 (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits tp.ptrBits &&
    Nat.beq p.mirProfileVersion 2 &&
    !stringIsEmpty body.identity &&
    !(body.isExternal || body.basicBlocks.isEmpty) &&
    Nat.blt body.argumentCount body.locals.length &&
    storageAnnotationsInBounds body &&
    discriminantTypesValidV2 body &&
    castTypesValid body &&
    assertConditionTypesValid body &&
    !bodyMixesRefsAndRawPtrsV2 body &&
    bodyFakeAddressOfValidV2 body &&
    !(bodyReturnsNestedRefV2 body || bodyTakesPtrInCellV2 body) &&
    bodyIteratorsOpaqueV2 body &&
    (body.locals.all isSupportedV2LocalTy ||
      byteViewLocalsV2 body.argumentCount body.locals ||
      prefixLocalsV2 body.argumentCount body.locals) &&
    programRecTysAndVTablesAdmittedV2 p body

/-- Static admission predicate for an external stub body
(`body.isExternal = true`) under Profile v2: requires the pointer width of the
target layout, Profile v2, non-empty `identity`, empty `basicBlocks` (no
executable body), exact signature-only `locals`
(`locals.length = argumentCount + 1`), no reference/raw-pointer mixing or
two-level `&&int` references, no other reference to a place that holds
references (`tyNeedsRefHolderV2`), because the assumptions about a stub do not
follow the inner ones, all signature types in `isSupportedV2LocalTy`, and
coherent self-recursive struct types and vtable descriptors in `p`. -/
noncomputable def StubBodyStaticAdmittedV2 (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits tp.ptrBits &&
    Nat.beq p.mirProfileVersion 2 &&
    !stringIsEmpty body.identity &&
    body.isExternal &&
    bodyIteratorsOpaqueV2 body &&
    body.basicBlocks.isEmpty &&
    Nat.beq body.locals.length (body.argumentCount + 1) &&
    !bodyMixesRefsAndRawPtrsV2 body &&
    !bodyHasNestedRefSignatureV2 body &&
    !tyListNeedsRefHolderV2 body.locals &&
    body.locals.all isSupportedV2LocalTy &&
    programRecTysAndVTablesAdmittedV2 p body

/-- Profile v2 static admission predicate used by `MirProfileV2`: admits
non-external bodies via `BodyStaticAdmittedV2` and external stub declarations
(`body.isExternal = true`) via `StubBodyStaticAdmittedV2`. -/
noncomputable def MirBodyAdmittedV2 (p : Program) (body : Body) : Bool :=
  if body.isExternal then
    StubBodyStaticAdmittedV2 p body
  else
    BodyStaticAdmittedV2 p body

/-! ## Pointers that a call leaves in caller memory -/

/-- Whether the caller can use the allocation `aid` after a call that leaves it
the memory `after` (`extractReturnMemoryV2`): the allocation is live there. The
stack locals and the `.rodata` of the call are not in `after`, and a buffer that
the call freed is not live. No allocation has the id `0`, which marks function
pointers and vtables (`Rvalue.reifyFnPtr`). -/
noncomputable def callerCanUseV2 (after : List Allocation) (aid : AllocId) :
    Bool :=
  Nat.beq aid 0 ||
    match findAllocation aid after with
    | some a => a.live
    | none => false

/-- Whether `bs` starts with the byte `x` with the provenance of `aid`. -/
noncomputable def startsWithPtrByteV2 (x : UInt8) (aid : AllocId) :
    List AllocByte → Bool
  | .init y (some aid') :: _ => Nat.beq x.toNat y.toNat && Nat.beq aid aid'
  | _ => false

/-- Whether some byte of the last argument belongs to a pointer that the caller
cannot use (`callerCanUseV2`) and is not the byte that `old` has at the same
index. -/
noncomputable def bytesGainUnusablePtrV2 (after : List Allocation) :
    List AllocByte → List AllocByte → Bool
  | _, [] => false
  | old, b :: rest =>
    (match b with
      | .init x (some aid) =>
        !callerCanUseV2 after aid && !startsWithPtrByteV2 x aid old
      | _ => false) ||
      bytesGainUnusablePtrV2 after old.tail rest

/-- Whether the caller can use every pointer that a call wrote in its memory,
which was `before` on entry and is `after` when the call ends. Memory that the
call freed is not searched, because the caller cannot read it. A pointer that
the call left alone is not its doing: `ValidEntryArgsV2` lets no reference that
the arguments reach point into a buffer that the call may free, and any other
pointer to one was dangling by the caller's choice.

This asks only whether the memory of a written pointer is live. The body cannot
have made a reference that has another flaw, and cannot give it one:
- *Where a reference comes from.* An argument is valid (`ValidEntryArgsV2`). A
  borrow has the bounds, the alignment, and the type of its place, and a `&mut`
  needs a place that may be written. A load finds what the caller or the body
  has stored. A constant leads to memory of the program, which has the type of
  the constant and which nobody writes or frees. A `transmute` to a shared
  reference, or between the two structs of a `CoerceShared`, checks the result,
  and there is none to a `&mut` (`evalTransmuteV2`). A library operation returns
  a part of what its arguments lead to. What a function of the program returns
  or stores comes from this same list. An assumed function returns a valid
  reference (`ValidMirReturnValV2`), and its contract answers for what it
  stores. A union has no field with a reference. A body with a reference has no
  raw pointer, but for the two uses of `bodyMixesRefsAndRawPtrsV2` that make no
  reference of one: to read the length of a slice, and to read or write all of
  an array of integers.
- *How the body writes it.* An assignment stores a whole value in a place of the
  type of the value, and an operation that copies bytes copies whole elements to
  places of the same type. So no place gets a reference of another type, one
  with more rights, or a part of one.
- *What can happen to its memory.* An allocation keeps its size, alignment, and
  mutability as long as it is live. The body writes values of the type of the
  place there. It can also move out of the place, or make another reference to
  it. Then the borrow checker makes sure that nobody uses the first one again,
  except where `unsafe` code has given it a longer lifetime (#142).

`canary_reference_origins` tests the refusals that the first point needs.
Lifting one means to extend this check first. -/
noncomputable def leavesUsablePtrsV2 (before after : CallerMemory) : Bool :=
  after.allocations.all (fun a =>
    let old :=
      match findAllocation a.allocId before.allocations with
      | some c => c.bytes
      | none => []
    !a.live || !bytesGainUnusablePtrV2 after.allocations old a.bytes)

/-- Whether a caller whose memory was `before` can go on safely after a call
that ends with `out`: after a return or an unwind, it can use every pointer that
the call wrote in its memory (`leavesUsablePtrsV2`). No caller runs after an
abort. -/
noncomputable def leavesCallerSafeV2 (before : CallerMemory) :
    TerminalOut → Bool
  | .returned ⟨_, after⟩ | .unwound after => leavesUsablePtrsV2 before after
  | .aborted _ => true

/-- Whether `body` has a parameter through which it can store a reference in the
memory of its caller (`tyStoresRefsV2`), such as `&mut Option<&T>`. -/
noncomputable def bodyStoresRefsV2 (body : Body) : Bool :=
  tyListStoresRefsV2 ((body.locals.drop 1).take body.argumentCount)

/-- Every call to `body`, at index `defId` in `p`, leaves its caller safe
(`leavesCallerSafeV2`), for the same calls as `BodyVerifiedV2` and for every
end that `behavior` gives it.

A reference to a stack local or to a freed buffer dangles. Storing one is not
undefined behavior, so it is no fault of the step relation, and `BodyVerifiedV2`
does not refuse it. But a caller that reads the place is then undefined,
although it only used a safe reference. The checks of the returned value refuse
such a reference there (`refsStayInCallerMem`, `hasEscapingRodataPtr`,
`refsValidInMem`). A reference to the call's `.rodata` is valid in Rust, and
refusing it is conservative.

The check asks which memory is live when the call ends. It does not see a
reference that `unsafe` code keeps longer than its borrow, such as one into a
`Vec` that the caller can still grow, because the model has no lifetimes. It
also takes for granted that a body frees a buffer only through its owner, since
it overlooks a pointer that was in the caller's memory before
(`leavesUsablePtrsV2`). For that it relies on what the body cannot have: a raw
pointer next to a reference (`bodyMixesRefsAndRawPtrsV2`), a raw pointer to an
owner (`isSupportedV2LocalTy`) for more than the length of a slice
(`tyHasHandleSlicePtrV2`), and a call of `ManuallyDrop::drop`,
`ManuallyDrop::take`, or `mem::transmute_copy`, which have no contract. -/
noncomputable def bodyLeavesCallerSafeForV2
    (behavior : Program → Query → TerminalOut → Prop) (p : Program)
    (defId : DefId) (body : Body) (safetyPre : Query → Prop) : Prop :=
  ∀ q : Query,
    ValidEntryArgsV2 body q → (body.isUnsafe = true → safetyPre q) →
    ∀ out, behavior (entryProgForBody p defId) q out →
      leavesCallerSafeV2 q.callerMem out = true

/-- Ordinary execution uses exactly the unlinked behavior relation. -/
noncomputable def BodyLeavesCallerSafeV2 (p : Program) (defId : DefId)
    (body : Body) (safetyPre : Query → Prop) : Prop :=
  bodyLeavesCallerSafeForV2 BehaviorV2 p defId body safetyPre

/-- `BodyLeavesCallerSafeV2` for each body of `p` that can store a reference in
the memory of its caller (`bodyStoresRefsV2`). A body that only other bodies
call is one of them, because a call inside an execution ends without this
check. -/
noncomputable def LeavesCallersSafeV2 (p : Program)
    (safety : String → Query → Prop) : Prop :=
  ∀ (defId : DefId) (body : Body),
    getElem? p.bodies defId = some body →
    bodyStoresRefsV2 body = true →
    BodyLeavesCallerSafeV2 p defId body (safety body.identity)

/-- `claim`, and also `exits` if a body of the Profile v2 program `p` can store
a reference in the memory of its caller (`bodyStoresRefsV2`). For any other
program this reduces (`rfl`) to `claim`. -/
@[reducible] noncomputable def withCallersSafeV2 (p : Program)
    (exits claim : Prop) : Prop :=
  match Nat.beq p.mirProfileVersion 2 && p.bodies.any bodyStoresRefsV2 with
  | false => claim
  | true => claim ∧ exits

/-! ## Extents of raw pointers in concurrent programs -/

/-- Whether a raw pointer of type `src` that becomes one of type `dst` reaches
no further than before: the pointee stays the same type, or both pointees have
a known layout and the new one is not larger. -/
noncomputable def rawPtrExtentKeptV2 (src dst : Option MirTy) : Bool :=
  match src, dst with
  | some (.rawPtr _ srcPt), some (.rawPtr _ dstPt) =>
    MirTy.beq srcPt dstPt ||
      match layoutOfTyV2 srcPt, layoutOfTyV2 dstPt with
      | some srcLay, some dstLay => Nat.ble dstLay.size srcLay.size
      | _, _ => false
  | _, _ => false

/-- Whether `rv` gives no raw pointer more reach than the pointer or reference
that it is made from, if the locals have the types `locals`. Each kind of value
and of cast has its name here, so a new one cannot pass unnoticed.

- `mem::transmute` to a raw pointer keeps the extent as `rawPtrExtentKeptV2`
  says. `evalTransmuteV2` refuses every other type that holds a raw pointer.
- `ptr::slice_from_raw_parts` is made of the aggregate, whose length is known
  only at run time. The body may not use it.
- `rawPtrsConfinedToUnsafeCellV2` itself has the rules for `.addressOf`, for
  `BinOp.offset`, and for the casts `.ptrToPtr` and `.intToPtr`.
- `.unsize` turns a pointer to an array into one to a slice of the same length,
  or one to a value into one to the same value as a trait object.
  `.fakeAddressOf` keeps the pointee. The other kinds copy a pointer or make
  none. -/
noncomputable def rvalueKeepsRawPtrExtentV2 (locals : List MirTy) :
    Rvalue → Bool
  | .cast .transmute opnd (.rawPtr mutability pt) =>
    rawPtrExtentKeptV2 (operandTy? locals opnd)
      (some (.rawPtr mutability pt))
  | .aggregateRawPtr _ _ _ _ => false
  | .cast .transmute _ _ | .cast .intToInt _ _ | .cast .ptrToPtr _ _
  | .cast .intToPtr _ _ | .cast .ptrToInt _ _ | .cast .unsize _ _
  | .cast .boxAsRef _ _ | .cast .unsafeFnPointer _ _ | .cast .unsupported _ _
  | .use _ | .useRetag _ | .binaryOp _ _ _ | .unaryOp _ _ | .discriminant _
  | .ref _ _ | .addressOf _ _ | .fakeAddressOf _ | .aggregateTuple _
  | .aggregateArray _ _ | .repeat_ _ _ _ | .aggregateRangeTo _ _
  | .aggregateRangeFrom _ _ | .aggregateRange _ _ _ | .aggregateOption _ _ _
  | .aggregateStruct _ _ | .aggregateUnion _ _ _ | .aggregateAdtEnum _ _ _
  | .aggregateOrdering _ | .reifyFnPtr _ _ _ | .unsupported => true

/-- Whether no operation in `body` gives a raw pointer more reach than the
pointer or reference that it is made from. `Trusted.Concurrency` requires this
of the entry bodies of a client and of every body that a direct call runs. A
pointer from `UnsafeCell::get` or `Atomic::as_ptr` may be used only for the
memory of its cell, but the concurrent machine does not check that: through a
wider pointer, a body could reach the bytes next to the cell, which a reference
may borrow.

- An assignment does what `rvalueKeepsRawPtrExtentV2` says.
- `<*mut T>::cast::<U>`, which is also `NonNull::cast` and `NonNull::as_ptr`
  (`CoreCallOp.ptrCast`), keeps the extent as `rawPtrExtentKeptV2` says.
- `ptr::slice_from_raw_parts` and `ptr::slice_from_raw_parts_mut` take a length
  that is known only at run time. The body may not use them.
- Nor may it use `<[T]>::as_ptr` and `<[T]>::as_mut_ptr`: they point to a whole
  element, but the slice may be empty, with other memory behind it.

The other core calls have no name here. The concurrent machine runs only atomic
operations, which move a pointer as it is, and calls with an entry in
`Trusted.Concurrency.nonAtomicCoreOpAccesses`. Of these, the ones that make a
raw pointer keep the pointee, like `UnsafeCell::get`, or make a null pointer.
The machine also refuses `copy_nonoverlapping` as a statement. -/
noncomputable def rawPtrsKeepExtentV2 (body : Body) : Bool :=
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign _ rv => rvalueKeepsRawPtrExtentV2 body.locals rv
      | .storageLive _ | .storageDead _ | .nop | .placeMention _
      | .intrinsicAssume _ | .intrinsicCopyNonoverlapping _ _ _ _
      | .setDiscriminant _ _ | .unsupported => true) &&
    match bb.terminator with
    | .coreCall (.ptrCast _) args dst _ _ =>
      args.all (fun arg =>
        rawPtrExtentKeptV2 (operandTy? body.locals arg)
          (operandTy? body.locals (.copy dst)))
    | .coreCall (.ptrSliceFromRawParts _ _) _ _ _ _
    | .coreCall (.sliceAsPtr _) _ _ _ _
    | .coreCall (.sliceAsMutPtr _) _ _ _ _ => false
    | .coreCall _ _ _ _ _
    | .goto _ | .switchInt _ _ | .return_ | .unreachable | .unwindResume
    | .assert _ _ _ _ _ | .call _ _ _ _ _ | .sysrootCall _ _ _ _ _
    | .callNe _ _ _ _ _ | .callVia _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _
    | .callIndirect _ _ _ _ _ _ | .osSync _ _ _ _ _ | .drop _ _ _
    | .unsupported => true)

/-! ## Addresses in concurrent programs -/

mutual
  /-- Whether no byte of a value of type `ty` belongs to an address, also not to
  that of a function or of a vtable. Each type has its name here, and one that
  the model does not know holds an address.

  - A struct, a tuple, an array, an enum, or a union has the bytes of its
    fields, a tag, and padding, which holds no data. A cell or an atomic has the
    bytes of the value in it. So each of these holds an address only if a part
    of it does. A closure is the struct of what it captures.
  - `Vec`, `Box`, and the opaque types have a pointer in them.
  - Only the type counts, not the size: an empty array of references holds an
    address. `PhantomData<T>` does not, because it is `()` in the model. -/
  noncomputable def tyHoldsNoAddressV2 : MirTy → Bool
    | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _ | .str
    | .nonZero _ _ | .float _ | .simd _ _ _ | .fnDef _ => true
    | .slice ty | .array ty _ | .rangeTo ty | .rangeFrom ty | .range ty
    | .option ty | .recAdt _ ty | .unsafeCell ty | .atomic ty =>
      tyHoldsNoAddressV2 ty
    | .tuple tys | .struct_ _ tys | .union_ _ tys | .adtEnum _ tys =>
      tyListHoldsNoAddressV2 tys
    | .ref _ _ | .rawPtr _ _ | .fnPtr _ | .vec _ | .box _ | .recSelf _
    | .dynTrait _ | .dynMetadata _ | .fmtFormatter | .opaqueBoxedError
    | .opaquePanicLocation | .opaqueHandle _ | .unsupported => false

  noncomputable def tyListHoldsNoAddressV2 : List MirTy → Bool
    | [] => true
    | ty :: tys => tyHoldsNoAddressV2 ty && tyListHoldsNoAddressV2 tys
end

mutual
  /-- Whether there is a cell or an atomic in a value of type `ty`, or in what a
  `Vec` or a `Box` in it owns. It finds each one that
  `tyContainsUnsafeCellOrAtomic` finds, and also one in a range. Each type has
  its name here, so a new one needs a decision. No operation of the model gives
  a pointer into an opaque type. -/
  noncomputable def tyHoldsCellV2 : MirTy → Bool
    | .unsafeCell _ | .atomic _ => true
    | .slice ty | .array ty _ | .vec ty | .box ty | .rangeTo ty | .rangeFrom ty
    | .range ty | .option ty | .recAdt _ ty => tyHoldsCellV2 ty
    | .tuple tys | .struct_ _ tys | .union_ _ tys | .adtEnum _ tys =>
      tyListHoldsCellV2 tys
    | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _ | .str
    | .nonZero _ _ | .float _ | .simd _ _ _ | .fnDef _ | .fnPtr _ | .ref _ _
    | .rawPtr _ _ | .recSelf _ | .dynTrait _ | .dynMetadata _ | .fmtFormatter
    | .opaqueBoxedError | .opaquePanicLocation | .opaqueHandle _
    | .unsupported => false

  noncomputable def tyListHoldsCellV2 : List MirTy → Bool
    | [] => false
    | ty :: tys => tyHoldsCellV2 ty || tyListHoldsCellV2 tys
end

mutual
  /-- Whether no enum in `ty`, also behind a pointer, holds both an address and
  a cell or an atomic. The variants of an enum share their bytes. Under Tree
  Borrows, a pointer from `UnsafeCell::get` to an integer in one variant stays
  valid when the body writes a function pointer into another one. Then the body
  could read the address through it.

  In a program without an aliasing fault, nothing else puts an address into the
  memory of an integer without a cast, for these reasons:
  - The fields of a struct or a tuple and the elements of an array share no
    bytes.
  - The fields of a union do, but no local may have a union with a field that
    holds an address, or a pointer to one (`isSupportedV2DataTy`).
  - A local has one type for the whole call. When its storage ends, or a `Vec`
    grows, the new memory is another allocation, because the model never uses
    the number of one again.
  - `Option<UnsafeCell<T>>` has one variant with a field. `None` writes a tag,
    which is no address, and leaves the bytes of the cell without a value.
  - A raw pointer to a field in a variant would stay valid without a cell, too.
    So `rvalueHidesAddressV2` refuses a raw borrow of such a field. No Rust
    syntax that capture accepts makes one.
  - In Rust, a write into another variant ends a reference to such a field, and
    a read through it is undefined behavior. The model does not end it. It has
    no aliasing state, so it takes the step and reads the address (canary
    `limit_variantReference_readsAddress`). So the rule holds only for a program
    without an aliasing fault. In safe code, the borrow checker sees to that,
    except for a hole in rustc (#205). Capture accepts unsafe code that has one
    (#151).
  - Capture must refuse types that are not `Unpin`. Tree Borrows gives a `&mut`
    to one no tag of its own, so a write into another variant does not end it
    (`src/tools/miri/src/borrow_tracker/tree_borrows/mod.rs:160`,
    `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

    > "// Mutable reference / Box to pinning type: retagging is a NOP."

  The walk follows every type that has another one in it or points to one. Each
  type has its name here, so a new one needs a decision. A trait object hides
  the type of its value, but no concurrent step calls a method of it. It is
  enough to look at the types of the locals, because a body reaches memory only
  through them. Capture refuses statics. The value of a constant goes into a
  local, or into memory that a local leads to. -/
  noncomputable def tyEnumsHideAddressV2 : MirTy → Bool
    | .adtEnum _ tys =>
      (tyListHoldsNoAddressV2 tys || !tyListHoldsCellV2 tys) &&
        tyListEnumsHideAddressV2 tys
    | .tuple tys | .struct_ _ tys | .union_ _ tys =>
      tyListEnumsHideAddressV2 tys
    | .ref _ ty | .rawPtr _ ty | .slice ty | .array ty _ | .vec ty | .box ty
    | .rangeTo ty | .rangeFrom ty | .range ty | .option ty | .recAdt _ ty
    | .unsafeCell ty | .atomic ty => tyEnumsHideAddressV2 ty
    | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _ | .str
    | .nonZero _ _ | .float _ | .simd _ _ _ | .fnDef _ | .fnPtr _ | .recSelf _
    | .dynTrait _ | .dynMetadata _ | .fmtFormatter | .opaqueBoxedError
    | .opaquePanicLocation | .opaqueHandle _ | .unsupported => true

  noncomputable def tyListEnumsHideAddressV2 : List MirTy → Bool
    | [] => true
    | ty :: tys => tyEnumsHideAddressV2 ty && tyListEnumsHideAddressV2 tys
end

/-- Whether a raw pointer of type `src` that becomes one of type `dst` shows no
address as data: the pointee stays the same type, or neither pointee holds an
address. Otherwise a body could store a pointer through the one and read an
integer through the other. It could also read a stored pointer as one that
reaches further. -/
noncomputable def rawPtrCastHidesAddressV2 (src dst : Option MirTy) : Bool :=
  match src, dst with
  | some (.rawPtr _ srcPt), some (.rawPtr _ dstPt) =>
    MirTy.beq srcPt dstPt ||
      tyHoldsNoAddressV2 srcPt && tyHoldsNoAddressV2 dstPt
  | _, _ => false

/-- Whether `rv` shows no address as data, if the locals have the types
`locals`. Each kind of value and of cast has its name here, so a new one cannot
pass unnoticed.

- `.ptrToInt` gives the address itself. The body may not use it.
- `.ptrToPtr` and `mem::transmute` between raw pointers hide the address as
  `rawPtrCastHidesAddressV2` says. An `.unsize` cast keeps the type of what the
  pointer leads to.
- `.addressOf` may not name a place in a variant, because another variant can
  put an address into the same bytes later. This also refuses the payload of an
  `Option`, which shares no bytes with another field.
- `.ref` may name such a place, because every `match` on a reference to an enum
  makes one. In Rust, the write into the other variant ends the reference. The
  model still reads through it, so the rule holds only for a program without an
  aliasing fault (`tyEnumsHideAddressV2`).
- `.fakeAddressOf` copies a pointer, or makes a raw pointer from a reference
  without a retag, so the same limit holds for it. An entry body may use the
  copy only to read a length (`bodyFakeAddressOfValidV2`). Nothing asks this of
  the functions that it calls (`FIXME(#222)`).
- The other kinds need no rule. `rawPtrsConfinedToUnsafeCellV2` refuses
  `.intToPtr`. A comparison of raw pointers faults, as does a `mem::transmute`
  of a value with an address to an integer. No type of a local has a union with
  a field that holds an address (`isSupportedV2LocalTy`). -/
noncomputable def rvalueHidesAddressV2 (locals : List MirTy) : Rvalue → Bool
  | .cast .ptrToInt _ _ => false
  | .cast .ptrToPtr opnd ty =>
    rawPtrCastHidesAddressV2 (operandTy? locals opnd) (some ty)
  | .cast .transmute opnd (.rawPtr mutability pt) =>
    rawPtrCastHidesAddressV2 (operandTy? locals opnd)
      (some (.rawPtr mutability pt))
  | .addressOf _ place =>
    place.projection.all fun elem =>
      match elem with
      | .downcast _ => false
      | .deref | .field _ _ | .index _ | .constantIndex _ _ _
      | .subslice _ _ _ | .unsupported => true
  | .cast .transmute _ _ | .cast .intToInt _ _ | .cast .intToPtr _ _
  | .cast .unsize _ _ | .cast .boxAsRef _ _ | .cast .unsafeFnPointer _ _
  | .cast .unsupported _ _
  | .use _ | .useRetag _ | .binaryOp _ _ _ | .unaryOp _ _ | .discriminant _
  | .ref _ _ | .fakeAddressOf _ | .aggregateTuple _
  | .aggregateArray _ _ | .repeat_ _ _ _ | .aggregateRangeTo _ _
  | .aggregateRangeFrom _ _ | .aggregateRange _ _ _ | .aggregateOption _ _ _
  | .aggregateStruct _ _ | .aggregateUnion _ _ _ | .aggregateAdtEnum _ _ _
  | .aggregateRawPtr _ _ _ _ | .aggregateOrdering _ | .reifyFnPtr _ _ _
  | .unsupported => true

/-- Whether no operation in `body` shows an address as data.
`Trusted.Concurrency` requires this of the entry bodies of a client and of every
body that a direct call runs.

The model gives allocation `n` the address `n * 2^32` (`allocBaseAddr`). In a
real run, any address that has the alignment of the allocation is possible, and
two allocations may be neighbors. An integer that is read from the bytes of a
pointer is not even that address in the model, but the offset of the pointer in
its allocation, or the index of a function in the program. If a body branches on
such an integer, the model follows one of its ways only, and a claim about all
runs would leave out the others.

- No local has a type with an enum that could show one (`tyEnumsHideAddressV2`).
- An assignment does what `rvalueHidesAddressV2` says.
- `<*mut T>::cast` and the methods of `NonNull` with the same lowering
  (`CoreCallOp.ptrCast`) hide the address as `rawPtrCastHidesAddressV2` says.
- No other core call needs a rule. Those that read or write memory do so at the
  type of the pointee. `is_null` and `is_aligned` answer only what holds at
  every address that the allocation may have, and fault otherwise.
  `compare_exchange` on an `AtomicPtr` returns a `Result` of raw pointers, which
  no local may hold.

Two gaps are left (#151). Two arguments may name the same memory, one as a
pointer and one as an integer. Then the machine still reads the offset of the
pointer as the integer. And a body with an aliasing fault may read an address
through a reference to a field in a variant (`tyEnumsHideAddressV2`). -/
noncomputable def bodyHidesAddressesV2 (body : Body) : Bool :=
  body.locals.all tyEnumsHideAddressV2 &&
  body.basicBlocks.all (fun bb =>
    bb.statements.all (fun stmt =>
      match stmt with
      | .assign _ rv => rvalueHidesAddressV2 body.locals rv
      | .storageLive _ | .storageDead _ | .nop | .placeMention _
      | .intrinsicAssume _ | .intrinsicCopyNonoverlapping _ _ _ _
      | .setDiscriminant _ _ | .unsupported => true) &&
    match bb.terminator with
    | .coreCall (.ptrCast _) args dst _ _ =>
      args.all (fun arg =>
        rawPtrCastHidesAddressV2 (operandTy? body.locals arg)
          (operandTy? body.locals (.copy dst)))
    | .coreCall _ _ _ _ _
    | .goto _ | .switchInt _ _ | .return_ | .unreachable | .unwindResume
    | .assert _ _ _ _ _ | .call _ _ _ _ _ | .sysrootCall _ _ _ _ _
    | .callNe _ _ _ _ _ | .callVia _ _ _ _ _ _ | .vtableCall _ _ _ _ _ _
    | .callIndirect _ _ _ _ _ _ | .osSync _ _ _ _ _ | .drop _ _ _
    | .unsupported => true)

/-- Profile v2 verification judgment for a single body `body` at index `defId`
in `p`, quantifying over both `q.args` and caller-supplied heap/stack memory
`q.callerMem`.

`BodyVerifiedV2` is an internal building block, not a complete per-body
obligation. It establishes that `body` executes without undefined behavior
under its own `safetyPre`, but it does not discharge the safety precondition
of any intra-crate `unsafe fn` that `body` calls: `bodyCallAdmittedV2` admits
such callees, and their bodies run inside the caller's execution without
checking the callee's `specs.safety`. The complete per-body obligation is
`BodyVerifiedWithCallSafetyV2`, which adds `CallSiteSafetyV2` whenever
`programHasUnsafeCallV2 p = true`. `ProgramVerifiedV2` (and through it
`CrateTheoremV2` and `UnitTheoremV2`) quantifies over
`BodyVerifiedWithCallSafetyV2`, never over `BodyVerifiedV2` directly, and the
target audit rejects a canonical root that does otherwise
(`TrustedBoundary.verifyCallSafetyWiring`).

Profile v2 does not model Rust's aliasing rules (Stacked Borrows or Tree
Borrows). Reference validity and mutable-reference disjointness are checked
only for entry arguments (`ValidEntryArgsV2`), for the arguments of
intra-crate calls (`evalCallV2`), and for returned values (`evalTerminatorV2`
and `evalReturnToCallerV2`). References created inside a body are checked
only for liveness, bounds, alignment, mutability, and initialization
(`refValidInMem`). For bodies containing references, `bodyMixesRefsAndRawPtrsV2`
restricts non-fake raw pointers to a single access derived from one array
borrow (`singleArrayAccessV2`). Both `BodyStaticAdmittedV2` and
`bodyCallAdmittedV2` enforce this restriction. No admitted path can derive
conflicting `&mut` references from raw pointers. Bodies with raw pointers
omit dynamic intra-body aliasing checks (`Stacked` or `Tree Borrows`,
recorded in receipt assumptions).

Failed safe `Assert`s, admitted `core::panicking::{panic, panic_nounwind}`
calls (`CoreCallOp.panicAbort`), and safe panics of admitted `core`/`alloc`
contracts (`execCoreCallOpWithMemOutcome` returning `.panicked`: out-of-bounds
slice and array ranges and `Vec` indices, `slice::{split_at, split_at_mut}` past
length, `Option::unwrap` on `None`, and `Vec` capacity overflow) terminate
cleanly in a crate without its own `#[panic_handler]`
(`p.hasLocalPanicHandler = false`):
- Under opt-in `--panic abort` (`p.panicStrategy = .abort`), they end as
  `.aborted` carrying post-mutation `CallerMemory`.
- Under `--panic unwind` (`p.panicStrategy = .unwind`), they run the cleanup
  blocks on their unwind path and end as `.unwound`, or as `.aborted` where a
  panic cannot unwind. A fault in a cleanup block is a fault of `body`.

So `BodyVerifiedV2` alone permits safe panics; panic-freedom requires an
explicit `EffectMaskV2.noAbort` `SafeContractV2` obligation in
`SpecsV2.property`. Crates defining a crate-local `#[panic_handler]`
(`p.hasLocalPanicHandler = true`) keep failing safe `Assert`s,
`CoreCallOp.panicAbort` calls, and safe `core`/`alloc` contract panics
fail-closed as `.fault .unsupported`. Note that Profile v2 `.assert` /
`.panicAbort` / `.coreCall` paths that panic do not yet have a `lean-miri`
simulation proof (both `M_ref` and `ProfileV2RefMachine` fail closed via
`PurePanicHooks` while panic lang-item shims remain unmodeled). -/
noncomputable def BodyVerifiedV2 (p : Program) (defId : DefId) (body : Body)
    (safetyPre : Query → Prop) : Prop :=
  getElem? p.bodies defId = some body ∧
  BodyStaticAdmittedV2 p body = true ∧
  ∀ q : Query,
    ValidEntryArgsV2 body q →
    (body.isUnsafe = true → safetyPre q) →
    WellFormedV2 (entryProgForBody p defId) q

/-- Profile v2 specification bundle pairing query-level `safety` (receiving both
arguments and `callerMem`) with program-wide `property`.

Both speak about the machine whose instances are in scope where they are
written, for example in `BehaviorV2` and `ValidEntryArgsV2`. `CrateTheoremV2`
runs the program on the machine of its target, which must be the same one. The
auditor rejects a specification that uses another instance (`verifySpecMachine`
in `trusted/audit/TrustedBoundary/SpecLint.lean`). -/
structure SpecsV2 where
  safety : String → Query → Prop := fun _ _ => True
  property : Program → Prop := fun _ => True

/-- Profile v2 captured MIR verification subject pairing `program : Program`
with `specs : SpecsV2`. -/
structure CrateV2 where
  program : Program
  specs : SpecsV2 := ⟨fun _ _ => True, fun _ => True⟩

/-- Return `true` when any vtable method in `ms` targets an `unsafe` body in
`p`. -/
noncomputable def vtableMethodsCallUnsafe (p : Program) :
    List VTableMethodEntry → Bool
  | [] => false
  | m :: rest =>
    (match getElem? p.bodies m.callee with
     | some b => b.isUnsafe
     | none => false) || vtableMethodsCallUnsafe p rest

/-- Return `true` when any vtable descriptor in `vts` contains a method
targeting an `unsafe` body in `p`. -/
noncomputable def vtablesCallUnsafe (p : Program) : List VTableDesc → Bool
  | [] => false
  | vt :: rest =>
    vtableMethodsCallUnsafe p vt.methods || vtablesCallUnsafe p rest

/-- Return `true` when terminator `term` can invoke an intra-crate `unsafe fn`
body in `p`. -/
noncomputable def terminatorCallsUnsafeV2 (p : Program) : TerminatorKind → Bool
  | .callVia (.chainNext inserted) kept _ _ _ _ =>
    match getElem? p.bodies inserted, getElem? p.bodies kept with
    | some a, some b => a.isUnsafe || b.isUnsafe
    | _, _ => true
  | .call callee _ _ _ _
  | .callNe callee _ _ _ _
  | .callVia _ callee _ _ _ _ =>
    match getElem? p.bodies callee with
    | some b => b.isUnsafe
    | none => false
  | .vtableCall _ _ _ _ _ _ => vtablesCallUnsafe p p.vtables
  | .callIndirect _ _ _ _ _ _ => p.bodies.any (fun b => b.isUnsafe)
  | _ => false

/-- Return `true` when any basic block in `bbs` terminates with a call to an
intra-crate `unsafe fn` body in `p`. -/
noncomputable def bbsCallUnsafeV2 (p : Program) : List BasicBlock → Bool
  | [] => false
  | bb :: rest => terminatorCallsUnsafeV2 p bb.terminator || bbsCallUnsafeV2 p rest

/-- Return `true` when any body in `bodies` contains a call to an intra-crate
`unsafe fn` body in `p`. -/
noncomputable def bodiesCallUnsafeV2 (p : Program) : List Body → Bool
  | [] => false
  | b :: rest => bbsCallUnsafeV2 p b.basicBlocks || bodiesCallUnsafeV2 p rest

/-- Return `true` when `p` contains any intra-crate call terminator targeting
an `unsafe fn` body in `p.bodies`. Reduces to `false` by `rfl` on programs
without calls to `unsafe fn` callees. -/
noncomputable def programHasUnsafeCallV2 (p : Program) : Bool :=
  bodiesCallUnsafeV2 p p.bodies

/-- Whether the function has each result that the model gives to a call in `p`.
`false` if `p` calls `CoreCallOp.ptrAlignOffset`, which in the model can also
have results that no address of the pointer gives
(`execPtrAlignOffsetOutcome`). Such a run can reach undefined behavior that the
program does not have, so `faultsUB` of the execution models asks for this. -/
noncomputable def programChoicesExactV2 (p : Program) : Bool :=
  p.bodies.all fun b => b.basicBlocks.all fun bb =>
    match bb.terminator with
    | .coreCall (.ptrAlignOffset _ _) _ _ _ _ => false
    | _ => true

/-- Extract the immediate argument values from a freshly pushed callee frame's
parameter slots (`locals[1 ..= argumentCount]`), returning `none` if any
parameter slot is unexpectedly non-immediate or uninitialized. -/
noncomputable def extractImmediateArgs : List LocalSlot → Option (List Val)
  | [] => some []
  | .immediate (some v) :: rest =>
    match extractImmediateArgs rest with
    | some vs => some (v :: vs)
    | none => none
  | _ :: _ => none

/-- Call-site safety-precondition discharge obligation for Profile v2: whenever
a reachable step `s → s'` from `(p, q)` pushes a new frame `calleeFrame` onto
the call stack for an intra-crate `unsafe fn` body `calleeBody`, the evaluated
call-site argument values and current memory (`⟨s'.mem.allocations⟩`) must
satisfy `safetyFn calleeBody.identity callQ` (failing closed as `False` if
parameter slots are unexpectedly non-immediate). -/
noncomputable def callSiteSafetyForV2
    (reach : State → State → Prop)
    (step : State → StepResult State TerminalOut → Prop) (p : Program)
    (safetyFn : String → Query → Prop) (q : Query) : Prop :=
  ∀ s₀ s s' : State,
    initStateV2 p q = .ok s₀ →
    reach s₀ s →
    step s (.step s') →
    Nat.blt s.frames.length s'.frames.length = true →
    ∀ calleeFrame rest,
      s'.frames = calleeFrame :: rest →
      ∀ calleeBody,
        getElem? p.bodies calleeFrame.defId = some calleeBody →
        calleeBody.isUnsafe = true →
        match extractImmediateArgs
            ((calleeFrame.locals.drop 1).take calleeBody.argumentCount) with
        | some argVals =>
          safetyFn calleeBody.identity
            { args := argVals, callerMem := ⟨s'.mem.allocations⟩ }
        | none => False

/-- Ordinary execution uses exactly the unlinked reachability relation. -/
noncomputable def CallSiteSafetyV2 (p : Program)
    (safetyFn : String → Query → Prop) (q : Query) : Prop :=
  callSiteSafetyForV2 (ReachesV2 p) (StepV2 p) p safetyFn q

/-- Per-body Profile v2 verification obligation including call-site
`specs.safety` discharge whenever `p` contains any intra-crate call to an
`unsafe fn` (`programHasUnsafeCallV2 p = true`). Reduces definitionally (`rfl`)
to `BodyVerifiedV2 p defId body (specs.safety body.identity)` on programs with
no calls to `unsafe fn` callees (where `CallSiteSafetyV2` holds vacuously). -/
@[reducible] noncomputable def BodyVerifiedWithCallSafetyV2 (p : Program)
    (defId : DefId) (body : Body) (specs : SpecsV2) : Prop :=
  match programHasUnsafeCallV2 p with
  | false => BodyVerifiedV2 p defId body (specs.safety body.identity)
  | true =>
    BodyVerifiedV2 p defId body (specs.safety body.identity) ∧
    ∀ q : Query,
      ValidEntryArgsV2 body q →
      (body.isUnsafe = true → specs.safety body.identity q) →
      CallSiteSafetyV2 (entryProgForBody p defId) specs.safety q

/-- Profile v2 program-wide verification judgment for `p`
(`mirProfileVersion = 2`) and `specs : SpecsV2`. When `p` calls an intra-crate
`unsafe fn` callee (`programHasUnsafeCallV2 p = true`), every verified body
must additionally discharge the callee's `specs.safety` precondition at every
reachable call site (`CallSiteSafetyV2`). -/
noncomputable def ProgramVerifiedV2 (p : Program) (specs : SpecsV2) : Prop :=
  Nat.beq p.pointerWidthBits tp.ptrBits = true ∧
  Nat.beq p.mirProfileVersion 2 = true ∧
  !p.bodies.isEmpty = true ∧
  Nat.blt p.entryDefId p.bodies.length = true ∧
  bodiesHaveUniqueIdentities p.bodies = true ∧
  (∀ (defId : DefId) (body : Body),
    getElem? p.bodies defId = some body →
    BodyVerifiedWithCallSafetyV2 p defId body specs) ∧
  specs.property p

/-- A detector returns the same answer everywhere on one machine.
"On its first call, this functions queries the CPU for the available features
and stores them in a global `AtomicUsize` variable." The target toolchain
may also replace an enabled check with a constant. Those constants stay in
the MIR as captured.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/arch/x86.rs#L12-L26

That a positive answer is right is an assumption about the machine. It is the
same one for every x86 target, because "x86 run-time feature detection is OS
independent." The detector reads CPUID and XCR0. It reports a feature only if
the processor lists it. For a feature that is read "if os_avx_support" or under
a further such condition, "The OS must have signaled the CPU that it supports
saving and restoring" the registers that the feature uses. `x86Unchecked` lists
the features for which the detector does not check that.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/os/x86.rs#L1
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/os/x86.rs#L184-L308

On macOS the answers for the features of AVX-512 depend on the thread that
detects. "On machines with AVX512 support, by default, threads are created with
AVX512 masked off in XCR0", and the first such instruction of a thread turns it
on. So a positive answer is right on every thread. But if two threads are the
first to detect, each stores its own answers, and one run can see both. Capture
therefore refuses a macOS program in which a run can ask for one of these
features twice (`asks_twice` in `trusted/rustc-capture/src/ir/detection.rs`). A
claim that compares two runs still assumes that both get the same answers. The
kernels of macOS 10.15.6 to 12.1 do not meet the assumption about the machine:
they "have a bug that can cause corruption of the AVX512 mask registers (K0-K7)
upon signal return".
https://github.com/apple-oss-distributions/xnu/blob/ac9718fb1af618d5ce8678d0dc6e8a58f252216f/osfmk/i386/fpu.c#L214-L238
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/cache.rs#L95-L101
https://github.com/golang/sys/blob/15129aafc3056028aa2694528ac20373f8cd34e4/cpu/cpu_darwin_x86.go#L22-L26 -/
noncomputable def onX86Machine (p : Program) (has : X86Feature → Bool) :
    Program :=
  { p with bodies := p.bodies.map (fun b =>
    { b with basicBlocks := b.basicBlocks.map (fun bb =>
      match bb.terminator with
      | .coreCall (.x86Detect f _) args dst target unwind =>
        { bb with
          terminator := .coreCall (.x86Detect f (has f)) args dst target unwind }
      | _ => bb) }) }

noncomputable def usesX86Detection (p : Program) : Bool :=
  p.bodies.any (fun b => b.basicBlocks.any (fun bb =>
    match bb.terminator with
    | .coreCall (.x86Detect _ _) _ _ _ _ => true
    | _ => false))

/-- Capture emits `false` for every detector. Check that instance and quantify
in the trusted claim over the machines, given by one independent answer for each
feature. This also checks the specification, call-site obligations and step
bounds with the same answers as the execution. Without detection the claim is
unchanged. -/
@[reducible] noncomputable def everyX86Machine (p : Program)
    (claim : Program → Prop) : Prop :=
  match usesX86Detection p with
  | false => claim p
  | true => claim p ∧ ∀ has : X86Feature → Bool, claim (onX86Machine p has)

/-- Profile v2 top-level one-argument verification obligation for a whole-crate
capture (`c.program.scope = .crate`). Completeness of `c.program.bodies` is the
same external producer obligation as for `CrateTheorem`.

The program runs with the byte order and the data layout of the target that it
names, so no proof or specification chooses them. If a body can store a
reference in the memory of its caller, its calls must also leave that memory
safe to use (`withCallersSafeV2`). -/
noncomputable def CrateTheoremV2 (c : CrateV2) : Prop :=
  c.program.scope = .crate ∧
    everyX86Machine c.program (fun p =>
      withCallersSafeV2 c.program
        (@LeavesCallersSafeV2 (targetByteOrder c.program.target)
          c.program.target.layoutProfile p c.specs.safety)
        (@ProgramVerifiedV2 (targetByteOrder c.program.target)
          c.program.target.layoutProfile p c.specs))

/-- Profile v2 top-level one-argument verification obligation for a selected
proof-unit (`Trusted.MirSemantics.UnitTheoremV2`), with the byte order and the
data layout of `c.program.target` and with `withCallersSafeV2` as in
`CrateTheoremV2`. -/
noncomputable def UnitTheoremV2 (c : CrateV2) : Prop :=
  c.program.scope = .unit ∧
    everyX86Machine c.program (fun p =>
      withCallersSafeV2 c.program
        (@LeavesCallersSafeV2 (targetByteOrder c.program.target)
          c.program.target.layoutProfile p c.specs.safety)
        (@ProgramVerifiedV2 (targetByteOrder c.program.target)
          c.program.target.layoutProfile p c.specs))

/-- Allowed terminal-effect mask for Profile v2 postcondition contracts
(fail-closed by default: unwinding and aborting paths are forbidden unless
explicitly enabled; termination is expressed separately via `¬ DivergesV2`). -/
structure EffectMaskV2 where
  allowAbort : Bool := false
  noUnwind : Bool := true

/-- Effect mask that rejects unwinding and aborting paths
(`allowAbort := false`, `noUnwind := true`). -/
def EffectMaskV2.noAbort : EffectMaskV2 :=
  { allowAbort := false, noUnwind := true }

/-- Profile v2 contract specification for partial-domain functions. The six
contract vocabulary declarations (`EffectMaskV2`, `EffectMaskV2.noAbort`,
`SafeContractV2`, `SafeContractV2.post`, `SatisfiesSafeContractV2`, and
`BodySatisfiesSafeContractV2`) are rooted in `TrustedBoundary.lean` via
`Trusted.MirSemantics.SafeContractSoundnessClaimV2` and instantiated by user
specifications in `SpecsV2.property`:
- `behaviorPre q`: behavioral / non-panic domain precondition;
- `effects`: terminal-effect mask controlling whether `.unwound` / `.aborted`
  are permitted (defaults fail-closed to `EffectMaskV2.noAbort`);
- `postReturn q out`: postcondition when execution returns `out`;
- `postAbort q callerMem`: postcondition on post-mutation `CallerMemory` when
  execution aborts (defaults fail-closed to `False`);
- `postUnwind q callerMem`: postcondition on post-mutation `CallerMemory` when
  execution unwinds under `--panic unwind` (defaults fail-closed to `False`). -/
structure SafeContractV2 where
  behaviorPre : Query → Prop := fun _ => True
  effects : EffectMaskV2 := { allowAbort := false }
  postReturn : Query → Out → Prop := fun _ _ => True
  postAbort : Query → CallerMemory → Prop := fun _ _ => False
  postUnwind : Query → CallerMemory → Prop := fun _ _ => False

/-- Terminal-outcome predicate induced by `contract : SafeContractV2` on entry
query `q`. -/
noncomputable def SafeContractV2.post (contract : SafeContractV2)
    (q : Query) : TerminalOut → Prop
  | .returned out => contract.postReturn q out
  | .unwound callerMem =>
    contract.effects.noUnwind = false ∧ contract.postUnwind q callerMem
  | .aborted callerMem =>
    contract.effects.allowAbort = true ∧ contract.postAbort q callerMem

/-- Satisfaction of `contract : SafeContractV2` by `p` at entry `q` under
`contract.behaviorPre q`. -/
noncomputable def SatisfiesSafeContractV2 (p : Program) (q : Query)
    (contract : SafeContractV2) : Prop :=
  contract.behaviorPre q → SatisfiesPostV2 p q (contract.post q)

/-- Body-level `SafeContractV2` judgment quantifying over all
`ValidEntryArgsV2` inputs for `body` at `defId` in `p`. -/
noncomputable def BodySatisfiesSafeContractV2 (p : Program) (defId : DefId)
    (body : Body) (contract : SafeContractV2) : Prop :=
  getElem? p.bodies defId = some body ∧
  BodyStaticAdmittedV2 p body = true ∧
  ∀ q : Query,
    ValidEntryArgsV2 body q →
    SatisfiesSafeContractV2 (entryProgForBody p defId) q contract

/-! ## Tree Borrows Execution Predicates (`MirProfileV3Tb`)

Outer theorem-stating boundary for Profile v3 Tree Borrows
(`mirProfileVersion = 3`), lifting Profile v2's static
`!bodyMixesRefsAndRawPtrsV2` prohibition while keeping all other static
well-formedness checks and fail-closed boundaries intact. -/

/-- Static admission for executable Tree Borrows bodies
(`mirProfileVersion = 3`): identical to `BodyStaticAdmittedV2` except lifting
`!bodyMixesRefsAndRawPtrsV2` (while still rejecting
`bodyMixesHeapHandleAndRawPtrTb` for `Vec`/`Box` encapsulation), permitting
`isSupportedTbLocalTy`, and lifting `!bodyReturnsNestedRefV2`: entry and
return validity (`entryRefsValidTb`) follows references stored behind
references (`tbEntryNestedRefsValid`), so `&mut &mut T` and
`&mut StructWithRef` signatures keep complete pointee validity checks. -/
noncomputable def BodyStaticAdmittedTb (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion 3 &&
    !stringIsEmpty body.identity &&
    !(body.isExternal || body.basicBlocks.isEmpty) &&
    Nat.blt body.argumentCount body.locals.length &&
    storageAnnotationsInBounds body &&
    discriminantTypesValidV2 body &&
    castTypesValid body &&
    assertConditionTypesValid body &&
    (!body.locals.any isTxnLocal || transactionLocalsWith isServiceBufferTb body.argumentCount body.locals) &&
    bodyFakeAddressOfValidV2 body &&
    body.locals.all isSupportedTbLocalTy &&
    bodyIteratorUsesValidV2 body &&
    !bodyMixesHeapHandleAndRawPtrTb body &&
    !(bodyHasRawPtrLocalTb body && vtablesHaveHeapHandleTb p.vtables) &&
    programRecTysAndVTablesAdmittedV2 p body

/-- Static admission for external stub bodies under `mirProfileVersion = 3`. -/
noncomputable def StubBodyStaticAdmittedTb (p : Program) (body : Body) : Bool :=
  Nat.beq p.pointerWidthBits 64 &&
    Nat.beq p.mirProfileVersion 3 &&
    !stringIsEmpty body.identity &&
    body.isExternal && body.basicBlocks.isEmpty &&
    !body.locals.any isTxnLocal &&
    Nat.beq body.locals.length (body.argumentCount + 1) &&
    body.locals.all isSupportedTbLocalTy &&
    bodyIteratorUsesValidV2 body &&
    !bodyMixesHeapHandleAndRawPtrTb body &&
    !(bodyHasRawPtrLocalTb body && vtablesHaveHeapHandleTb p.vtables) &&
    programRecTysAndVTablesAdmittedV2 p body

/-- Unified body admission under Tree Borrows (`MirProfileV3Tb`). -/
noncomputable def MirBodyAdmittedTb (p : Program) (body : Body) : Bool :=
  if body.isExternal then StubBodyStaticAdmittedTb p body
  else BodyStaticAdmittedTb p body

/-- Choice admissibility under `StateTb`. The step of a state is deterministic
(`c = 0`) unless it calls `CoreCallOp.ptrAlignOffset`, for which every other
choice is valid (`evalStepTbWith`). -/
noncomputable def ValidChoiceTb (p : Program) (s : StateTb) (c : Choice) :
    Prop :=
  if alignOffsetStepTb p s = true then c ≠ 0 else c = 0

variable [runs : RunWatch]

/-- Single-step relation under `StateTb`. -/
noncomputable def StepTbWith (p : Program) (progMeta : TbProgramMeta)
    (s : StateTb) (res : StepResult StateTb TerminalOut) : Prop :=
  ∃ c : Choice, ValidChoiceTb p s c ∧ evalStepTbWith p progMeta c s = res

/-- Finite-step reachability under `StateTb`. -/
inductive ReachesTbWith (p : Program) (progMeta : TbProgramMeta) :
    StateTb → StateTb → Prop where
  | refl (s : StateTb) : ReachesTbWith p progMeta s s
  | tail {s₁ s₂ s₃ : StateTb} :
      ReachesTbWith p progMeta s₁ s₂ →
      StepTbWith p progMeta s₂ (.step s₃) →
      ReachesTbWith p progMeta s₁ s₃

/-- Outcome reachability under `StateTb`. -/
noncomputable def ReachesResultTbWith (p : Program) (progMeta : TbProgramMeta)
    (q : Query) (res : StepResult StateTb TerminalOut) : Prop :=
  match initStateTbWith p progMeta q with
  | .error k => res = .fault k
  | .ok s₀ =>
    ∃ s : StateTb, ReachesTbWith p progMeta s₀ s ∧ StepTbWith p progMeta s res

/-- All-prefix well-formedness under Tree Borrows. -/
noncomputable def WellFormedTbWith (p : Program) (progMeta : TbProgramMeta)
    (q : Query) : Prop :=
  (∃ s₀ : StateTb, initStateTbWith p progMeta q = .ok s₀ ∧
    ∀ s : StateTb, ReachesTbWith p progMeta s₀ s →
      ∃ c : Choice, ValidChoiceTb p s c) ∧
  (∀ k : FaultKind, ¬ ReachesResultTbWith p progMeta q (.fault k))

/-- Terminal behavior under `StateTb`. -/
noncomputable def BehaviorTbWith (p : Program) (progMeta : TbProgramMeta)
    (q : Query) (out : TerminalOut) : Prop :=
  ReachesResultTbWith p progMeta q (.done out)

/-- Divergence predicate under `StateTb`. -/
noncomputable def DivergesTbWith (p : Program) (progMeta : TbProgramMeta)
    (q : Query) : Prop :=
  ∃ s₀ : StateTb,
    initStateTbWith p progMeta q = .ok s₀ ∧
    ∃ trace : Nat → StateTb,
      trace 0 = s₀ ∧
      ∀ n : Nat, StepTbWith p progMeta (trace n) (.step (trace (n + 1)))

/-- Whether no run of `p` from `q` that never ends has done something, in any of
its states, that is undefined behavior for a safe caller (`tbUsesKept`). `step`
is the relation between a state of the machine and what follows. The machine
itself asks this of all other runs at their end (`tbEndRun`). -/
def EndlessRunsKeptTb
    (step : StateTb → StepResult StateTb TerminalOut → Prop)
    (p : Program) (progMeta : TbProgramMeta) (q : Query) : Prop :=
  ∀ trace : Nat → StateTb,
    initStateTbWith p progMeta q = .ok (trace 0) →
    (∀ n : Nat, step (trace n) (.step (trace (n + 1)))) →
    ∀ n : Nat, tbUsesKept p.vtables (trace n) = true

mutual
  /-- Whether no value of type `ty` in memory contains a pointer. `false` for a
  type whose memory this model does not know. -/
  noncomputable def tyPlainBytesTb : MirTy → Bool
    | .bool | .int _ _ | .nonZero _ _ | .float _ | .simd _ _ _ | .unit
    | .never | .char | .str | .ordering | .enum _ => true
    | .array e _ | .slice e | .option e | .rangeTo e | .rangeFrom e | .range e
    | .unsafeCell e | .atomic e => tyPlainBytesTb e
    | .tuple fs | .struct_ _ fs | .union_ _ fs | .adtEnum _ fs =>
      tyListPlainBytesTb fs
    | .ref _ _ | .rawPtr _ _ | .vec _ | .box _ | .recAdt _ _ | .recSelf _
    | .dynTrait _ | .dynMetadata _ | .fmtFormatter | .opaqueBoxedError
    | .opaquePanicLocation | .opaqueHandle _ | .fnDef _ | .fnPtr _
    | .unsupported => false

  noncomputable def tyListPlainBytesTb : List MirTy → Bool
    | [] => true
    | t :: ts => tyPlainBytesTb t && tyListPlainBytesTb ts
end

mutual
  /-- Whether every pointer in a value of type `ty` points to memory whose type
  is `tyPlainBytesTb`. -/
  noncomputable def tyPlainPointeesTb : MirTy → Bool
    | .ref _ pt | .rawPtr _ pt | .box pt | .vec pt => tyPlainBytesTb pt
    | .tuple fs | .struct_ _ fs | .adtEnum _ fs => tyListPlainPointeesTb fs
    | ty => tyPlainBytesTb ty

  noncomputable def tyListPlainPointeesTb : List MirTy → Bool
    | [] => true
    | t :: ts => tyPlainPointeesTb t && tyListPlainPointeesTb ts
end

mutual
  /-- The offsets at which a value of type `ty` in memory stores the pointers of
  `Vec`s. `none` if it stores any other pointer, if one of these points to
  memory whose type is not `tyPlainBytesTb`, or if this model does not know its
  memory. -/
  noncomputable def tyPtrWordsTb : MirTy → Option (List Nat)
    | .vec elem => if tyPlainBytesTb elem then some [vecPtrOffsetV2] else none
    | .struct_ l fs => tyListPtrWordsTb l.fieldOffsets fs
    | ty => if tyPlainBytesTb ty then some [] else none

  noncomputable def tyListPtrWordsTb :
      List Nat → List MirTy → Option (List Nat)
    | off :: offs, t :: ts =>
      match tyPtrWordsTb t, tyListPtrWordsTb offs ts with
      | some here, some rest => some (here.map (fun w => off + w) ++ rest)
      | _, _ => none
    | [], [] => some []
    | _, _ => none
end

/-- Whether the model knows which pointers the memory behind a parameter of type
`ty` stores: none, or only those of `Vec`s (`tyPtrWordsTb`). -/
noncomputable def tyKnownPtrWordsTb : MirTy → Bool
  | .ref _ pt | .rawPtr _ pt => (tyPtrWordsTb pt).isSome
  | ty => tyPlainPointeesTb ty

/-- Where the memory behind the arguments `vs : tys` stores the pointers of
`Vec`s, if all the types are `tyKnownPtrWordsTb`. -/
noncomputable def argPtrWordsTb : List MirTy → List Val → List MemPlace
  | ty :: tys, v :: vs =>
    let here : List MemPlace :=
      match ty, v with
      | .ref _ pt, .ptr p | .rawPtr _ pt, .ptr p =>
        match tyPtrWordsTb pt, p.allocId with
        | some ws, some aid =>
          ws.map (fun w => ⟨aid, p.offsetBytes.toNat + w⟩)
        | _, _ => []
      | _, _ => []
    here ++ argPtrWordsTb tys vs
  | _, _ => []

/-- Whether no byte of `bs`, which are the bytes of allocation `aid` from `off`
on, carries provenance outside the pointers at `ptrWords`. -/
noncomputable def provOnlyInWordsTb (ptrWords : List MemPlace) (aid : AllocId) :
    Nat → List AllocByte → Bool
  | _, [] => true
  | off, b :: rest =>
    (tbBytesHaveNoProv [b] ||
        ptrWords.any (fun w =>
          Nat.beq w.allocId aid && Nat.ble w.offset off &&
            Nat.blt off (w.offset + (intLayout .isize).size))) &&
      provOnlyInWordsTb ptrWords aid (off + 1) rest

/-- Check that entry arguments match `body`'s parameter list under Tree Borrows
(`ValidEntryArgsTbWith`), supporting `&dyn Tr` pointee sizes and `UnsafeCell`
metadata while enforcing `spansPairwiseDisjoint` over `Unpin` mutable
reference and heap-handle parameters (matching `initStateTbWith`) and
`ownedTreeOkV2` over `Vec`/`Box` heap buffers (matching `ValidEntryArgsV2`).
References stored behind a reference must be valid (`entryRefsValidTb`), but may
overlap anything (`storedRefsAsRawV2`). -/
noncomputable def ValidEntryArgsTbWith (entryMeta : TbTypeMeta)
    (body : Body) (q : Query) : Prop :=
  let paramTys := (body.locals.drop 1).take body.argumentCount
  let tbEntryMem := entryMemoryForArgsV2 q.callerMem paramTys q.args
  validCallerMemory q.callerMem = true ∧
  checkArgsMatchV2 q.args paramTys = true ∧
  entryRefsValidTb entryMeta tbEntryMem 1 paramTys q.args body.vtables = true ∧
  ((entryMeta.implicitWrites ||
      paramTys.any tyReachesHeapTb ||
      (tyListHasDynV2 paramTys && vtablesHaveHeapHandleTb body.vtables)) = true →
    spansPairwiseDisjoint
      (tbEntryValueSpans entryMeta tbEntryMem 1 paramTys q.args body.vtables) = true) ∧
  if !tyListHasDynV2 paramTys then
    ownedTreeOkV2 tbEntryMem paramTys q.args = true
  else
    ownedTreeOkWithVTablesV2 body.vtables tbEntryMem paramTys q.args = true

/-- Entry domain predicate used by `MirProfileV3Tb`, reading per-body Tree
Borrows type metadata directly from `body.tbMeta`. -/
noncomputable def ValidEntryArgsTb (body : Body) (q : Query) : Prop :=
  ValidEntryArgsTbWith body.tbMeta body q

/-- Whether a claim about `body` has the condition `callerBytesPlainTb`: `body`
is a safe function that gets at the memory of its caller through a parameter,
and the model knows which pointers are stored there. -/
noncomputable def asksPlainBytesTb (body : Body) : Bool :=
  let paramTys := (body.locals.drop 1).take body.argumentCount
  !body.isUnsafe && paramTys.all tyKnownPtrWordsTb &&
    !tyListPlainBytesTb paramTys

/-- A byte of caller memory carries provenance only in the pointer of a `Vec`
that a parameter leads to (`argPtrWordsTb`).

A byte with provenance is part of a pointer, and its value is that of an offset
in the allocation. The bytes that Rust prescribes are those of an address, so
every load at an integer type refuses such a byte.
`compiler/rustc_middle/src/mir/interpret/pointer.rs:61-66`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
> "- If `false`, the offset *must* be relative. This means the bytes
>   representing a pointer are different from what the Abstract Machine
>   prescribes, so the interpreter must prevent any operation that would
>   inspect the underlying bytes of a pointer, such as ptr-to-int
>   transmutation. A `ReadPointerAsBytes` error will be raised in such
>   situations.
> - If `true`, the interpreter will permit operations to inspect the
>   underlying bytes of a pointer, and implement ptr-to-int transmutation by
>   stripping provenance."

(Rewrapped here.)

For a function as in `asksPlainBytesTb`, this leaves out no caller. One that
keeps the bytes of a pointer in an integer array has the state with the bytes of
its address and without provenance. That is a valid entry too, and a run from it
has undefined behavior if the real one does:

- A load at an integer type has the same result in both.
- A load at a pointer type gives a pointer without provenance, which permits
  fewer accesses.
- Such a pointer has the same address, so a cast to an integer gives the same
  number. The cast exposes no provenance then, so a pointer made from this
  number permits fewer accesses, too. `is_null` and `is_aligned` also depend on
  the address only.
- The machine compares no raw pointers (`evalBinOp`). Whoever adds that must
  give the same result for both.

So a claim does not say what provenance such bytes have after the run. The
argument needs a state without provenance to be valid. Where the type of a
parameter stores a pointer, it need not be, so those bytes can have it. The
model knows these places only for `Vec`s, so a claim has no such condition if a
parameter leads to another stored pointer.

The contract of an unsafe function can require that other bytes are a pointer
too, and they are not in the state without provenance. So a claim about one does
not have this condition. If the proof needs it, the contract must state it. -/
noncomputable def callerBytesPlainTb (paramTys : List MirTy)
    (args : List Val) (cm : CallerMemory) : Bool :=
  let ptrWords := argPtrWordsTb paramTys args
  cm.allocations.all (fun a =>
    provOnlyInWordsTb ptrWords a.allocId 0 a.bytes)

/-- Whether a claim about `body` has the condition `emptyVecsPlainTb`: `body` is
a safe function, a parameter can lead to a `Vec`, and a run gives the pointers
of its caller no tags of their own (`tbNeedsTracking`). If it does, the end of
the run can tell what it used the pointer of such a `Vec` for
(`tbPointersKept`). The run decides that with the same metadata, because a claim
gives its first body no other than `body.tbMeta` (`lookupBodyTbMeta`). -/
noncomputable def asksPlainVecsTb (body : Body) : Bool :=
  let paramTys := (body.locals.drop 1).take body.argumentCount
  !body.isUnsafe &&
    paramTys.any (tyReachesTb (fun ty => match ty with
      | .vec _ => true
      | _ => false)) &&
    !tbNeedsTracking body body.tbMeta paramTys

/-- Whether the pointer of each `Vec` without a buffer (`vecIsEmptyTb`) that the
arguments `args : paramTys` have or lead to has no provenance. The tags of the
pointers do not matter here.

Such a pointer only has to be aligned and not null, so it can lead into memory
that belongs to something else. For a function as in `asksPlainVecsTb`, the
machine cannot tell whether a run used it. So a claim leaves out a caller with
such a pointer. Another caller stands for it, for the reason that
`callerBytesPlainTb` gives: the state with the same address and without
provenance is a valid entry too. A function that accesses that memory through
the pointer has undefined behavior there. One that gives the `Vec` a capacity
leaves its caller a pointer to no buffer, which the end of the run refuses
(`tbOwnedBuffers`).

The same goes for the callers of this kind that the entry domain leaves out for
every function. The pointer of such a caller leads to an allocation that is
freed or absent, or to a place in one that is out of bounds or not aligned
(`zeroCapPtrValidInMem`). Or it leads into an allocation that another argument
owns or refers to, where one of the two is mutable (`ownedTreeOkWithVTablesV2`).

The places here need no vtables, because a function with a trait object gives
its pointers tags (`tbNeedsTracking`). They need no type metadata either, which
does not say what the caller reaches.

The contract of an unsafe function can ask for provenance here too. So a claim
about one does not have this condition. If the proof needs it, the contract must
state it. -/
noncomputable def emptyVecsPlainTb (paramTys : List MirTy) (args : List Val)
    (cm : CallerMemory) : Bool :=
  (tbPlaces [] { localFacts := [] } (fun _ _ _ => tbStampValFromRoots [])
    (entryMemoryForArgsV2 cm paramTys args) 1 args paramTys []).all
      (fun p => !p.path.empty)

/-- Whether `tmeta` has a place with an `UnsafeCell`. -/
def tbHasCells (tmeta : TbTypeMeta) : Bool :=
  let has (facts : MiriTypeFacts) : Bool :=
    !facts.isFreeze || !facts.freezeSpans.isEmpty
  tmeta.localFacts.any (fun x => has x.2) ||
    tmeta.structFieldFacts.any (fun x => has x.2)

/-- Whether a claim about `body` has the condition `safeRefsTb`: `body` is a
safe function, and a parameter can lead to a reference that is stored in memory,
or the body knows a place with an `UnsafeCell`.

The contract of an external function does not have the condition, because a call
that uses the contract does not check it
(`Trusted.Framework.Instances.runQueryTb`). -/
noncomputable def asksSafeRefsTb (body : Body) : Bool :=
  let isRef : MirTy → Bool
    | .ref _ _ => true
    | _ => false
  let storesRef : MirTy → Bool
    | .ref _ t | .box t | .vec t => tyReachesTb isRef t
    | _ => false
  let paramTys := (body.locals.drop 1).take body.argumentCount
  !body.isUnsafe && !body.isExternal &&
    (paramTys.any (tyReachesTb storesRef) || tbHasCells body.tbMeta)

/-- Whether the place `p`, if it can have an `UnsafeCell`, has what safe code
needs there: a valid value, and memory that `m` permits to write. This is also
true if the model cannot check the value.

Only a place with `hasCell` has to be writable. Another one can lead to a
constant. That includes the value behind a trait object, whose `UnsafeCell`s the
model does not know. -/
noncomputable def placeSafeTb (vtables : List VTableDesc) (m : MemoryState)
    (p : TbPlace) : Bool :=
  let valid (v : Val) : Bool :=
    match refValidInMemTb m .shared p.ty v { isFreeze := true } none vtables with
    | .error .undefined => false
    | _ => true
  match p.span with
  | none => true
  | some (aid, off, size) =>
    p.facts.isFreeze || Nat.beq size 0 ||
      (match p.ty, layoutOfTyV2 p.elemTy with
        | .slice _, some l =>
          valid (.slicePtr ⟨some aid, .ofNat off, .isize⟩
            (.ofNat (Nat.div size l.size)))
        | _, some _ => valid (.ptr ⟨some aid, .ofNat off, .isize⟩)
        | _, none => true) &&
        (!p.facts.hasCell ||
          match findAllocation aid m.allocations with
          | some a => Mutability.beq a.mutability .mut
          | none => true)

/-- Whether the references in the arguments `q.args` of `body` are as safe code
makes them, beyond the rules for the start of a run (`ValidEntryArgsTb`):

- A mutable reference is the only way to its bytes, also if it is stored behind
  another one (`tbPlacesClash`). Without this, a caller could pass `p: &mut &mut
  u8` where `*p` leads to the bytes of `*p` itself. A write to `**p` would then
  change the reference, although `**p = 5` is safe code.
- A place with an `UnsafeCell` has a valid value, in memory that can be written
  (`placeSafeTb`). `Cell::get` and `Cell::set` rely on that.

Safe code cannot make anything else, and `unsafe` code may not pass it to a safe
function. So no sound program has a caller that this leaves out.
`src/behavior-considered-undefined.md:12-14`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`:
> "It is the programmer's responsibility when writing `unsafe` code to ensure
> that any safe code interacting with the `unsafe` code cannot trigger these
> behaviors."

A module can keep other values in an `UnsafeCell` than its type has, and rely on
that in its own functions. A claim about such a function does not cover these
callers.

The contract of an unsafe function can permit such arguments, so a claim about
one does not have this condition. If the proof needs it, the contract must state
it. -/
noncomputable def safeRefsTb (body : Body) (q : Query) : Bool :=
  let paramTys := (body.locals.drop 1).take body.argumentCount
  let m := entryMemoryForArgsV2 q.callerMem paramTys q.args
  let places := tbPlaces body.vtables body.tbMeta (fun _ _ _ _ => .none) m 1
    q.args paramTys []
  tbAllPairs (fun p r => !tbPlacesClash p r) places &&
    places.all (placeSafeTb body.vtables m)

/-- The valid entries of `body`, for some functions only with plain bytes
(`asksPlainBytesTb`) or only with plain pointers in the `Vec`s without a buffer
(`asksPlainVecsTb`). For all other functions this is `ValidEntryArgsTb` by
reduction. -/
@[reducible] def PlainEntryTb (body : Body) (q : Query) : Prop :=
  let paramTys := (body.locals.drop 1).take body.argumentCount
  match asksPlainBytesTb body, asksPlainVecsTb body with
  | false, false => ValidEntryArgsTb body q
  | true, false => ValidEntryArgsTb body q ∧
      callerBytesPlainTb paramTys q.args q.callerMem = true
  | false, true => ValidEntryArgsTb body q ∧
      emptyVecsPlainTb paramTys q.args q.callerMem = true
  | true, true => ValidEntryArgsTb body q ∧
      callerBytesPlainTb paramTys q.args q.callerMem = true ∧
      emptyVecsPlainTb paramTys q.args q.callerMem = true

/-- The entries that a claim about `body` covers: the plain ones
(`PlainEntryTb`), for some functions only with references as safe code makes
them (`asksSafeRefsTb`). -/
@[reducible] def ClaimEntryTb (body : Body) (q : Query) : Prop :=
  match asksSafeRefsTb body with
  | false => PlainEntryTb body q
  | true => PlainEntryTb body q ∧ safeRefsTb body q = true

/-- Call-site safety-precondition discharge obligation for Profile v3 Tree
Borrows (`MirProfileV3Tb`): whenever a reachable step `s → s'` from `(p, q)`
pushes a new frame `calleeTb` for an intra-crate `unsafe fn` body `calleeBody`,
the evaluated call-site arguments and current memory (`⟨s'.mem.allocations⟩`)
must satisfy `safetyFn calleeBody.identity callQ`. -/
noncomputable def callSiteSafetyForTb
    (reach : StateTb → StateTb → Prop)
    (step : StateTb → StepResult StateTb TerminalOut → Prop)
    (p : Program) (progMeta : TbProgramMeta)
    (safetyFn : String → Query → Prop) (q : Query) : Prop :=
  ∀ s₀ s s' : StateTb,
    initStateTbWith p progMeta q = .ok s₀ →
    reach s₀ s →
    step s (.step s') →
    Nat.blt s.frames.length s'.frames.length = true →
    ∀ calleeTb rest,
      s'.frames = calleeTb :: rest →
      ∀ calleeBody,
        getElem? p.bodies calleeTb.frame.defId = some calleeBody →
        calleeBody.isUnsafe = true →
        match extractImmediateArgs
            ((calleeTb.frame.locals.drop 1).take calleeBody.argumentCount) with
        | some argVals =>
          safetyFn calleeBody.identity
            { args := argVals, callerMem := ⟨s'.mem.allocations⟩ }
        | none => False

/-- Use ordinary Profile v3 reachability when no stub contract is in scope. -/
noncomputable def CallSiteSafetyTbWith (p : Program) (progMeta : TbProgramMeta)
    (safetyFn : String → Query → Prop) (q : Query) : Prop :=
  callSiteSafetyForTb (ReachesTbWith p progMeta) (StepTbWith p progMeta) p progMeta
    safetyFn q

-- The machine that specifications and proofs speak about unless they declare
-- another instance. It follows every definition of the semantics, so none of
-- them can use it by accident. The captured module of a program for a
-- big-endian target declares `bigEndian`, which reaches every module that
-- imports it. A specification cannot import a captured module and declares
-- `attribute [instance] bigEndian` itself. The theorems of `theory/` are about
-- the default machine.
attribute [instance] littleEndian

-- The default data layout. No definition of the semantics above has an instance
-- in scope, so one that depends on the layout and omits the parameter does not
-- compile. Where this module is imported, a statement that names no layout is
-- about 64-bit targets.
attribute [instance] Trusted.MirAst.lp64Layout

end Trusted.MirSemantics

end

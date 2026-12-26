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
# Negative Refutations for `Trusted.MirSemantics.Equivalence`

Each theorem refutes an equivalence claim that lacks one of the conditions of
`ReplacesV2` and of the definitions that it uses. Dropping that condition from
the definition makes the proof fail. The last section refutes claims about
concrete functions.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- If the original has undefined behavior on the machine that the claim names,
the claim is false, whatever is true on the default machine. -/
theorem refute_equivalence_machine {old new : Program} {f g : String}
    (hUb : ∀ i a,
      ¬ @BodyVerifiedV2 bigEndian arm32Layout old i a (fun _ => True)) :
    ¬ @ReplacesOnMachineV2 bigEndian arm32Layout old f new g :=
  fun ⟨_, _, _, i, a, _, _, _, _, _, ha, _⟩ => hUb i a ha.1

/-- Another outcome refutes `AlwaysReturnsV2`. -/
theorem refute_equivalence_other_outcome {p : Program} {q : Query}
    {out : Out} {other : TerminalOut} (hOther : BehaviorV2 p q other)
    (hNe : other ≠ .returned out) : ¬ AlwaysReturnsV2 p q out :=
  fun h => hNe (h.1.2 other hOther)

/-- Undefined behavior refutes `AlwaysReturnsV2`. -/
theorem refute_equivalence_undefined_behavior {p : Program} {q : Query}
    {out : Out} (hUb : ¬ WellFormedV2 p q) : ¬ AlwaysReturnsV2 p q out :=
  fun h => hUb (And.left h.1)

/-- An endless execution refutes `AlwaysReturnsV2`. -/
theorem refute_equivalence_divergence {p : Program} {q : Query} {out : Out}
    (hDiv : DivergesV2 p q) : ¬ AlwaysReturnsV2 p q out :=
  fun h => h.2.1 hDiv

/-- Never returning refutes `AlwaysReturnsV2`. -/
theorem refute_equivalence_no_return {p : Program} {q : Query} {out : Out}
    (hNo : ¬ BehaviorV2 p q (.returned out)) : ¬ AlwaysReturnsV2 p q out :=
  fun h => hNo h.2.2

/-- Undefined behavior refutes `AlwaysSafeV2`. -/
theorem refute_equivalence_undefined_call {p : Program} {i : DefId} {a : Body}
    (hUb : ¬ BodyVerifiedV2 p i a (fun _ => True)) : ¬ AlwaysSafeV2 p i a :=
  fun h => hUb h.1

/-- Two programs for different targets are no `SameBuildV2`. -/
theorem refute_equivalence_target {old new : Program}
    (h : old.target ≠ new.target) : ¬ SameBuildV2 old new :=
  fun hb => h hb.1

/-- Two programs with different CPU features are no `SameBuildV2`. -/
theorem refute_equivalence_target_feature {old new : Program}
    (h : old.targetFeature ≠ new.targetFeature) : ¬ SameBuildV2 old new :=
  fun hb => h hb.2.1

/-- Overflow checks in only one of two programs are no `SameBuildV2`. -/
theorem refute_equivalence_overflow_checks {old new : Program}
    (h : old.overflowChecks ≠ new.overflowChecks) : ¬ SameBuildV2 old new :=
  fun hb => h hb.2.2.1

/-- Two programs with different panic strategies are no `SameBuildV2`. -/
theorem refute_equivalence_panic_strategy {old new : Program}
    (h : old.panicStrategy ≠ new.panicStrategy) : ¬ SameBuildV2 old new :=
  fun hb => h hb.2.2.2

/-- Functions of different arity have no common interface. -/
theorem refute_equivalence_arity {a b : Body}
    (h : a.argumentCount ≠ b.argumentCount) : ¬ SameInterfaceV2 a b :=
  fun hi => h hi.1

/-- Functions with different parameter or return types have no common
interface. -/
theorem refute_equivalence_types {a b : Body}
    (h : a.locals.take (a.argumentCount + 1) ≠
      b.locals.take (b.argumentCount + 1)) : ¬ SameInterfaceV2 a b :=
  fun hi => h hi.2.1

/-- Trait objects are refused in an interface. -/
theorem refute_equivalence_trait_object {a b : Body}
    (h : tyListHasDynV2 (a.locals.take (a.argumentCount + 1)) = true) :
    ¬ SameInterfaceV2 a b :=
  fun hi => Bool.noConfusion (h.symm.trans hi.2.2.1)

/-- A function that returns a pointer to the first body of its program. -/
noncomputable def pickBody : Body where
  argumentCount := 0
  identity := "rust-path-v1::pick"
  locals := [.fnPtr 0]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩
      (.reifyFnPtr 0 (.constant ⟨.fnDef 0, .zeroSized⟩) (.fnPtr 0))]
    terminator := .return_
  }]

/-- `pick` returns the same value in every program, although the first body can
be another function. So it does not replace itself. -/
theorem refute_equivalence_function_pointer {b : Body} :
    ¬ SameInterfaceV2 pickBody b :=
  fun hi => Bool.noConfusion
    ((show tyListHasIncomparableV2 [.fnPtr 0] = true from rfl).symm.trans
      hi.2.2.2.1)

/-- Function items, function pointers and formatters are refused. -/
theorem refute_equivalence_function_pointer_leaf :
    [.fnDef 0, .fnPtr 0, .fmtFormatter].all tyHasIncomparableV2 = true :=
  rfl

/-- An atomic pointer is refused, although a raw pointer alone is not. -/
theorem refute_equivalence_atomic :
    tyHasIncomparableV2 (.atomic (.rawPtr .mut .bool)) = true ∧
    tyHasIncomparableV2 (.rawPtr .mut .bool) = false :=
  ⟨rfl, rfl⟩

/-- An opaque handle is refused. An opaque boxed error and a panic location are
not. -/
theorem refute_equivalence_handle {l : StructLayout} :
    tyHasIncomparableV2 (.ref .shared (.opaqueHandle l)) = true ∧
    tyHasIncomparableV2 .opaqueBoxedError = false ∧
    tyHasIncomparableV2 .opaquePanicLocation = false :=
  ⟨rfl, rfl, rfl⟩

/-- Function pointers are also refused inside another type. -/
theorem refute_equivalence_function_pointer_inside :
    [.ref .mut .fmtFormatter, .rawPtr .shared (.fnPtr 0), .slice (.fnPtr 0),
      .array (.fnPtr 0) 1, .vec (.fnPtr 0), .box (.fnPtr 0),
      .rangeTo (.fnPtr 0), .rangeFrom (.fnPtr 0), .range (.fnPtr 0),
      .option (.fnPtr 0), .recAdt 0 (.fnPtr 0)].all tyHasIncomparableV2 =
        true :=
  rfl

/-- They are also refused in a field or a variant. -/
theorem refute_equivalence_function_pointer_field {l : StructLayout}
    {e : AdtEnumLayout} :
    [.tuple [.unit, .fnPtr 0], .struct_ l [.unit, .fnPtr 0],
      .union_ l [.unit, .fnPtr 0], .adtEnum e [.unit, .fnPtr 0]].all
        tyHasIncomparableV2 = true :=
  rfl

/-- Functions with different calling conventions have no common interface. -/
theorem refute_equivalence_abi {a b : Body} (h : a.abi ≠ b.abi) :
    ¬ SameInterfaceV2 a b :=
  fun hi => h hi.2.2.2.2.1

/-- A replacement must not need more CPU features. -/
theorem refute_equivalence_cpu_feature {a b : Body}
    (h : coversX86 a.targetFeature b.targetFeature = false) :
    ¬ SameInterfaceV2 a b :=
  fun hi => Bool.noConfusion (h.symm.trans hi.2.2.2.2.2)

section
variable {old new : Program} {f g : String}

/-- Programs of different builds are not compared. -/
theorem refute_equivalence_build (h : ¬ SameBuildV2 old new) :
    ¬ ReplacesOnMachineV2 old f new g :=
  fun hr => h hr.1

/-- An ambiguous name in the original program is refused. -/
theorem refute_equivalence_unique_original
    (h : bodiesHaveUniqueIdentities old.bodies = false) :
    ¬ ReplacesOnMachineV2 old f new g :=
  fun hr => Bool.noConfusion (h.symm.trans hr.2.1)

/-- An ambiguous name in the new program is refused. -/
theorem refute_equivalence_unique_replacement
    (h : bodiesHaveUniqueIdentities new.bodies = false) :
    ¬ ReplacesOnMachineV2 old f new g :=
  fun hr => Bool.noConfusion (h.symm.trans hr.2.2.1)

/-- The original must have the name `f`. -/
theorem refute_equivalence_original_name
    (h : ∀ i a, getElem? old.bodies i = some a →
      stringBeq a.identity f = false) : ¬ ReplacesOnMachineV2 old f new g :=
  fun hr => hr.2.2.2.elim fun i hi => hi.elim fun a ha => ha.elim fun _ hj =>
    hj.elim fun _ hb =>
      Bool.noConfusion ((h i a hb.2.2.2.1.1.1).symm.trans hb.1)

/-- The replacement must have the name `g`. -/
theorem refute_equivalence_replacement_name
    (h : ∀ j b, getElem? new.bodies j = some b →
      stringBeq b.identity g = false) : ¬ ReplacesOnMachineV2 old f new g :=
  fun hr => hr.2.2.2.elim fun _ hi => hi.elim fun _ ha => ha.elim fun j hj =>
    hj.elim fun b hb =>
      Bool.noConfusion ((h j b hb.2.2.2.2.1.1.1).symm.trans hb.2.1)

/-- A call of the original that is not safe refutes the claim. -/
theorem refute_equivalence_unsafe_original (h : ∀ i a, ¬ AlwaysSafeV2 old i a) :
    ¬ ReplacesOnMachineV2 old f new g :=
  fun hr => hr.2.2.2.elim fun i hi => hi.elim fun a ha => ha.elim fun _ hj =>
    hj.elim fun _ hb => h i a hb.2.2.2.1

/-- A call of the replacement that is not safe refutes the claim. -/
theorem refute_equivalence_unsafe_replacement
    (h : ∀ j b, ¬ AlwaysSafeV2 new j b) : ¬ ReplacesOnMachineV2 old f new g :=
  fun hr => hr.2.2.2.elim fun _ hi => hi.elim fun _ ha => ha.elim fun j hj =>
    hj.elim fun b hb => h j b hb.2.2.2.2.1

end

/-! ### Concrete functions -/

/-- A program with the functions `f` and `g`. -/
noncomputable def pair (f g : Body) : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [f, g]

/-- `fn() -> u8`, which returns `x`. -/
noncomputable def constFn (name : String) (x : Nat) (abi : AbiKind := .rust) :
    Body where
  argumentCount := 0
  locals := [u8Ty]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩
      (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 x)⟩))]
    terminator := .return_
  }]
  identity := name
  abi := abi

/-- `unsafe fn(slot: &mut &'static u8)`, which stores a reference to a constant
with the value `x` there. -/
noncomputable def storeFn (name : String) (x : UInt8) : Body where
  argumentCount := 1
  locals := [.unit, .ref .mut (.ref .shared u8Ty)]
  basicBlocks := [{
    statements := [.assign ⟨1, [.deref]⟩
      (.use (.constant ⟨.ref .shared u8Ty, .rodataRef [.init x] 0 0 none⟩))]
    terminator := .return_
  }]
  isUnsafe := true
  identity := name

/-- `fn() -> UnsafeCell<&'static u8>`, which returns `UnsafeCell::new(&x)`. -/
noncomputable def cellFn (name : String) (x : UInt8) : Body where
  argumentCount := 0
  locals := [.unsafeCell (.ref .shared u8Ty)]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.unsafeCellNew (.ref .shared u8Ty))
        [.constant ⟨.ref .shared u8Ty, .rodataRef [.init x] 0 0 none⟩] ⟨0, []⟩
        (some 1) .continue_ },
    { statements := [], terminator := .return_ }]
  identity := name

/-- An `unsafe fn()` with undefined behavior in every call. -/
noncomputable def undefinedFn (name : String) : Body where
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{ statements := [], terminator := .unreachable }]
  isUnsafe := true
  identity := name

/-- `unsafe fn() -> usize`, which returns the address of a local. -/
noncomputable def addrFn (name : String) : Body where
  argumentCount := 0
  locals := [.int .isize false, u8Ty, .rawPtr .shared u8Ty]
  basicBlocks := [{
    statements := [
      .assign ⟨1, []⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 0)⟩)),
      .assign ⟨2, []⟩ (.addressOf .shared ⟨1, []⟩),
      .assign ⟨0, []⟩ (.cast .ptrToInt (.move ⟨2, []⟩) (.int .isize false))]
    terminator := .return_
  }]
  isUnsafe := true
  identity := name

/-- A claim about the name `f` in `pair f g` and the name `g` in `pair f' g'` is
about these bodies. -/
theorem pair_bodies {f g f' g' a b : Body} {i j : DefId}
    (ha : Trusted.MirSemantics.getElem? (pair f g).bodies i = some a)
    (hb : Trusted.MirSemantics.getElem? (pair f' g').bodies j = some b)
    (hf : stringBeq a.identity "f" = true)
    (hg : stringBeq b.identity "g" = true)
    (hgf : stringBeq g.identity "f" = false)
    (hfg : stringBeq f'.identity "g" = false) :
    i = 0 ∧ a = f ∧ j = 1 ∧ b = g' := by
  have hA : i = 0 ∧ a = f := by
    cases i with
    | zero => injection ha with ha; exact ⟨rfl, ha.symm⟩
    | succ i =>
      cases i with
      | zero =>
        injection ha with ha
        subst ha
        exact Bool.noConfusion (hf.symm.trans hgf)
      | succ i => injection ha
  have hB : j = 1 ∧ b = g' := by
    cases j with
    | zero =>
      injection hb with hb
      subst hb
      exact Bool.noConfusion (hg.symm.trans hfg)
    | succ j =>
      cases j with
      | zero => injection hb with hb; exact ⟨rfl, hb.symm⟩
      | succ j => injection hb
  exact ⟨hA.1, hA.2, hB.1, hB.2⟩

/-- A claim is also about the machine without any CPU feature. Two programs
without detectors are unchanged there. -/
theorem without_features {old new : Program} {f g : String}
    (h : ReplacesV2 old f new g) :
    ReplacesOnMachineV2 (onX86Machine old (fun _ => false)) f
      (onX86Machine new (fun _ => false)) g :=
  h _

/-- Functions with different calling conventions are not compared, even if they
do the same. -/
theorem refute_equivalence_interface :
    ¬ ReplacesV2 (pair (constFn "f" 1) (constFn "g" 1 (.c false))) "f"
      (pair (constFn "f" 1) (constFn "g" 1 (.c false))) "g" :=
  fun h => by
    exact match without_features h with
    | ⟨_, _, _, _, _, _, _, hf, hg, hI, ha, hb, _⟩ => by
      exact match pair_bodies ha.1.1 hb.1.1 hf hg rfl rfl with
      | ⟨_, hA, _, hB⟩ => by
        subst hA
        subst hB
        exact AbiKind.noConfusion
          (show AbiKind.rust = .c false from hI.2.2.2.2.1)

/-- The functions `f`, which returns 1, and `g`, which returns 2. -/
noncomputable def oneTwo : Program := pair (constFn "f" 1) (constFn "g" 2)

theorem one_returns : BehaviorV2 (entryProgForBody oneTwo 0) queryEmpty
    (.returned ⟨u8Val 1, ⟨[]⟩⟩) := by
  change ∃ s : State, ReachesV2 oneTwo _ s ∧
    StepV2 oneTwo s (.done (.returned ⟨u8Val 1, ⟨[]⟩⟩))
  exact ⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩

theorem two_returns : BehaviorV2 (entryProgForBody oneTwo 1) queryEmpty
    (.returned ⟨u8Val 2, ⟨[]⟩⟩) := by
  change ∃ s : State, ReachesV2 (entryProgForBody oneTwo 1) _ s ∧
    StepV2 (entryProgForBody oneTwo 1) s (.done (.returned ⟨u8Val 2, ⟨[]⟩⟩))
  exact ⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩

/-- Another result refutes the claim. -/
theorem refute_equivalence_result : ¬ ReplacesV2 oneTwo "f" oneTwo "g" :=
  fun h => by
    exact match without_features h with
    | ⟨_, _, _, _, _, _, _, hf, hg, _, ha, hb, h⟩ => by
      exact match pair_bodies ha.1.1 hb.1.1 hf hg rfl rfl with
      | ⟨hI, hA, hJ, _⟩ => by
        subst hI
        subst hA
        subst hJ
        have hOut := (h queryEmpty ⟨u8Val 1, ⟨[]⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
          one_returns).1.2 _ two_returns
        injection hOut with hOut
        injection hOut with hOut
        exact Bool.noConfusion (congrArg
          (fun v => match v with
            | .scalar s => Nat.beq s.bits.toNat 1
            | _ => false) hOut)

/-- `fn() -> bool`, which returns `false`. -/
noncomputable def falseFn (name : String) : Body where
  argumentCount := 0
  locals := [.bool]
  basicBlocks := [{
    statements := [.assign ⟨0, []⟩
      (.use (.constant ⟨.bool, .scalar (BitVec.ofNat 128 0)⟩))]
    terminator := .return_
  }]
  identity := name

/-- `fn() -> bool { is_x86_feature_detected!("avx2") }` with the recorded answer
`yes`. Capture records `false`. -/
noncomputable def detectFn (name : String) (yes : Bool) : Body where
  argumentCount := 0
  locals := [.bool]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.x86Detect .avx2 yes) [] ⟨0, []⟩ (some 1)
        .continue_ },
    { statements := [], terminator := .return_ }]
  identity := name

/-- Two functions that return `false`. -/
noncomputable def falsePair : Program := pair (falseFn "f") (falseFn "g")

/-- Two functions that detect AVX2, with the recorded answer `yes`. -/
noncomputable def detectPair (yes : Bool) : Program :=
  pair (detectFn "f" yes) (detectFn "g" yes)

theorem falsePair_returns :
    BehaviorV2 (entryProgForBody falsePair 0) queryEmpty
      (.returned ⟨.bool false, ⟨[]⟩⟩) ∧
    BehaviorV2 (entryProgForBody falsePair 1) queryEmpty
      (.returned ⟨.bool false, ⟨[]⟩⟩) := by
  change (∃ s : State, ReachesV2 (entryProgForBody falsePair 0) _ s ∧
      StepV2 (entryProgForBody falsePair 0) s
        (.done (.returned ⟨.bool false, ⟨[]⟩⟩))) ∧
    ∃ s : State, ReachesV2 (entryProgForBody falsePair 1) _ s ∧
      StepV2 (entryProgForBody falsePair 1) s
        (.done (.returned ⟨.bool false, ⟨[]⟩⟩))
  exact ⟨⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩,
    ⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩⟩

theorem detectPair_returns :
    BehaviorV2 (entryProgForBody (detectPair true) 0) queryEmpty
      (.returned ⟨.bool true, ⟨[]⟩⟩) ∧
    BehaviorV2 (entryProgForBody (detectPair true) 1) queryEmpty
      (.returned ⟨.bool true, ⟨[]⟩⟩) := by
  change (∃ s : State, ReachesV2 (entryProgForBody (detectPair true) 0) _ s ∧
      StepV2 (entryProgForBody (detectPair true) 0) s
        (.done (.returned ⟨.bool true, ⟨[]⟩⟩))) ∧
    ∃ s : State, ReachesV2 (entryProgForBody (detectPair true) 1) _ s ∧
      StepV2 (entryProgForBody (detectPair true) 1) s
        (.done (.returned ⟨.bool true, ⟨[]⟩⟩))
  exact ⟨⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩,
    ⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩⟩

/-- A function that detects AVX2 is not one that returns `false`, although this
is the answer that capture records. On a machine with AVX2 it returns `true`. -/
theorem refute_equivalence_detection_original :
    ¬ ReplacesV2 (detectPair false) "f" falsePair "g" :=
  fun h => by
    have hOn : ReplacesOnMachineV2 (detectPair true) "f" falsePair "g" :=
      h (fun _ => true)
    exact match hOn with
    | ⟨_, _, _, _, _, _, _, hf, hg, _, ha, hb, h⟩ => by
      exact match pair_bodies ha.1.1 hb.1.1 hf hg rfl rfl with
      | ⟨hI, hA, hJ, _⟩ => by
        subst hI
        subst hA
        subst hJ
        have hOut := (h queryEmpty ⟨.bool true, ⟨[]⟩⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
          detectPair_returns.1).1.2 _ falsePair_returns.2
        injection hOut with hOut
        injection hOut with hOut
        injection hOut with hOut
        exact Bool.noConfusion hOut

/-- The same with the function that detects AVX2 as the replacement. -/
theorem refute_equivalence_detection_replacement :
    ¬ ReplacesV2 falsePair "f" (detectPair false) "g" :=
  fun h => by
    have hOn : ReplacesOnMachineV2 falsePair "f" (detectPair true) "g" :=
      h (fun _ => true)
    exact match hOn with
    | ⟨_, _, _, _, _, _, _, hf, hg, _, ha, hb, h⟩ => by
      exact match pair_bodies ha.1.1 hb.1.1 hf hg rfl rfl with
      | ⟨hI, hA, hJ, _⟩ => by
        subst hI
        subst hA
        subst hJ
        have hOut := (h queryEmpty ⟨.bool false, ⟨[]⟩⟩
          ⟨rfl, rfl, rfl, rfl, rfl⟩ falsePair_returns.1).1.2 _
            detectPair_returns.2
        injection hOut with hOut
        injection hOut with hOut
        injection hOut with hOut
        exact Bool.noConfusion hOut

/-- The functions `f`, which returns a cell with a reference to 1, and `g`,
which returns one with a reference to 2. -/
noncomputable def cellOneTwo : Program := pair (cellFn "f" 1) (cellFn "g" 2)

/-- `f` and `g` return the same value, the number of the first allocation. -/
theorem cellFn_returns :
    BehaviorV2 (entryProgForBody cellOneTwo 0) queryEmpty
      (.returned ⟨.ptr ⟨some 2, 0, .isize⟩, ⟨[]⟩⟩) ∧
    BehaviorV2 (entryProgForBody cellOneTwo 1) queryEmpty
      (.returned ⟨.ptr ⟨some 2, 0, .isize⟩, ⟨[]⟩⟩) := by
  change (∃ s : State, ReachesV2 (entryProgForBody cellOneTwo 0) _ s ∧
      StepV2 (entryProgForBody cellOneTwo 0) s
        (.done (.returned ⟨.ptr ⟨some 2, 0, .isize⟩, ⟨[]⟩⟩))) ∧
    ∃ s : State, ReachesV2 (entryProgForBody cellOneTwo 1) _ s ∧
      StepV2 (entryProgForBody cellOneTwo 1) s
        (.done (.returned ⟨.ptr ⟨some 2, 0, .isize⟩, ⟨[]⟩⟩))
  exact ⟨⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩,
    ⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩⟩

/-- So the claim is refused because of the type of the result. -/
theorem refute_equivalence_cell :
    ¬ ReplacesV2 cellOneTwo "f" cellOneTwo "g" :=
  fun h => by
    exact match without_features h with
    | ⟨_, _, _, _, _, _, _, hf, hg, hI, ha, hb, _⟩ => by
      exact match pair_bodies ha.1.1 hb.1.1 hf hg rfl rfl with
      | ⟨_, hA, _, _⟩ => by
        subst hA
        exact Bool.noConfusion (show true = false from hI.2.2.2.1)

/-- The functions `f`, which stores a reference to 1, and `g`, which stores a
reference to 2. -/
noncomputable def storeOneTwo : Program := pair (storeFn "f" 1) (storeFn "g" 2)

/-- The byte 7 in allocation 1, and in allocation 2 a slot with a pointer to
`target`. -/
noncomputable def slotMem (target : AllocId) : CallerMemory := ⟨[
  { allocId := 1, alignLog2 := 0, mutability := .mut, live := true
    bytes := [.init 7 none] },
  { allocId := 2, alignLog2 := 3, mutability := .mut, live := true
    bytes := List.replicate 8 (.init 0 (some target)) }]⟩

/-- A call with the slot. -/
noncomputable def slotQuery : Query := ⟨[.ptr ⟨some 2, 0, .isize⟩], slotMem 1⟩

/-- `f` and `g` leave the same memory, in which the slot refers to allocation 3.
The memory does not have this allocation, so it does not show that a caller
reads 1 after `f` and 2 after `g`. -/
theorem storeFn_returns :
    BehaviorV2 (entryProgForBody storeOneTwo 0) slotQuery
      (.returned ⟨.unit, slotMem 3⟩) ∧
    BehaviorV2 (entryProgForBody storeOneTwo 1) slotQuery
      (.returned ⟨.unit, slotMem 3⟩) := by
  change (∃ s : State, ReachesV2 (entryProgForBody storeOneTwo 0) _ s ∧
      StepV2 (entryProgForBody storeOneTwo 0) s
        (.done (.returned ⟨.unit, slotMem 3⟩))) ∧
    ∃ s : State, ReachesV2 (entryProgForBody storeOneTwo 1) _ s ∧
      StepV2 (entryProgForBody storeOneTwo 1) s
        (.done (.returned ⟨.unit, slotMem 3⟩))
  exact ⟨⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩,
    ⟨_, .tail (.refl _) ⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩⟩

/-- So the claim is refused because `f` leaves such a reference, also in a call
that the safety precondition of an `unsafe fn` excludes. -/
theorem refute_equivalence_dangling :
    ¬ ReplacesV2 storeOneTwo "f" storeOneTwo "g" :=
  fun h => by
    exact match without_features h with
    | ⟨_, _, _, _, _, _, _, hf, hg, _, ha, hb, _⟩ => by
      exact match pair_bodies ha.1.1 hb.1.1 hf hg rfl rfl with
      | ⟨hI, hA, _, _⟩ => by
        subst hI
        subst hA
        exact Bool.noConfusion (ha.2 rfl slotQuery ⟨rfl, rfl, rfl, rfl, rfl⟩
          (fun _ => trivial) _ storeFn_returns.1)

/-- The calls that the safety precondition of an `unsafe fn` excludes are not
left out. -/
theorem refute_equivalence_unsafe_fn :
    ¬ AlwaysSafeV2 (pair (undefinedFn "f") (constFn "g" 1)) 0
      (undefinedFn "f") :=
  fun h => (h.1.2.2 queryEmpty ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => trivial)).2
    .undefined ⟨_, .refl _, ⟨0, rfl, rfl⟩⟩

/-- A call from a caller that has an allocation with the number `2^32`. -/
noncomputable def farQuery : Query := ⟨[], ⟨[
  { allocId := Nat.pow 2 32, alignLog2 := 0, mutability := .mut, live := true
    bytes := [] }]⟩⟩

/-- Such callers are not left out either. So the address that the model gives to
a local cannot be part of a claim. -/
theorem refute_equivalence_address :
    ¬ AlwaysSafeV2 (pair (addrFn "f") (constFn "g" 1)) 0 (addrFn "f") :=
  fun h => (h.1.2.2 farQuery ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => trivial)).2
    .unsupported ⟨_, .tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩,
      ⟨0, rfl, rfl⟩⟩

end GuardMutation

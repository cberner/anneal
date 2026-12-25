-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import StepCoreDispatchSanity

/-!
# Negative Refutations for Core Calls of Tree Borrows on Stored References

These theorems have a module of their own. Mutants of other guards break some of
them, too, and the harness accepts a failed `decide`, which many theorems of
`StepCoreDispatchRefutations` use, only without another failure. Here each proof
is `rfl`, which may fail next to others.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `ref_holders_tb_option_enum`: under Tree Borrows, `Option<&u64>` is a
payload enum, although the sequential model has a layout for the option
itself. -/
theorem refute_tb_option_enum :
    let ref : MirTy := .ref .shared (.int .i64 false)
    tbOptionMatches ref
      (.adtEnum ⟨1, 8, 3, .isize, true, [0, 1], 0, .isize, false, 0,
          18446744073709551615, .niche 1 0 0 0⟩
        [.struct_ ⟨2, 8, 3, []⟩ [], .struct_ ⟨3, 8, 3, [0]⟩ [ref]]) = true :=
  rfl

private def twoArms (id size : Nat) (ok err : MirTy) : MirTy :=
  .adtEnum ⟨id, size, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨id + 1, size, 3, [8]⟩ [ok], .struct_ ⟨id + 2, size, 3, [8]⟩ [err]]

/-- Guard `ref_holders_tb_contract`: Tree Borrows refuses `size_of_val(&word)`
for a `word: Word` of type `struct Word<'a>(&'a mut u64)`, whose contract
follows the stored reference. A reference that is no longer live is undefined
there, as for any other type. -/
theorem refute_tb_ref_holder_calls :
    let u64 : MirTy := .int .i64 false
    let word : MirTy := .struct_ ⟨11, 8, 3, [0]⟩ [.ref .mut u64]
    let slot (aid target : AllocId) (live : Bool) : Allocation :=
      { allocId := aid, alignLog2 := 3, mutability := .mut, live := live
        bytes := List.replicate 8 (.init 0 (some target)) }
    let run (ty : MirTy) (live : Bool) : CoreCallOutcome :=
      let st : StateTb := {
        frames := []
        nextFrameId := 1
        nextTag := 1
        tbState := { frames := [], allocTrees := [] }
        memTags := []
        allocRootTags := []
        callerMem := ⟨[]⟩
        mem := { nextAllocId := 4, allocations := [slot 2 3 live, slot 3 3 true] }
      }
      let st1 := tbRegisterMissingAllocs st st.mem.allocations
      let p : Val := .ptr ⟨some 2, 0, .isize⟩
      (execCoreCallTb {} 0 { isFreeze := true } st1 (.memSizeOfVal ty)
        [(.ref .shared ty, p)] [tbStampValFromRoots st1.allocRootTags p]
        (.int .isize false)).1
    run word true = .fault .unsupported ∧
    run word false = .fault .undefined ∧
    (match run (.ref .mut u64) true with
      | .ok (.scalar v) _ => Nat.beq v.bits.toNat 8
      | _ => false) = true :=
  ⟨rfl, rfl, rfl⟩

/-- What `op` gives for the argument `v : ty` in Tree Borrows. Allocation 2
holds a pointer to allocation 3, which points to itself. -/
private noncomputable def runHolderTb (op : CoreCallOp) (ty : MirTy) (v : Val)
    (dst : MirTy) : CoreCallOutcome :=
  let slot (aid : AllocId) : Allocation :=
    { allocId := aid, alignLog2 := 3, mutability := .mut
      bytes := List.replicate 8 (.init 0 (some 3)) }
  let st : StateTb := {
    frames := []
    nextFrameId := 1
    nextTag := 1
    tbState := { frames := [], allocTrees := [] }
    memTags := []
    allocRootTags := []
    callerMem := ⟨[]⟩
    mem := { nextAllocId := 4, allocations := [slot 2, slot 3] }
  }
  let st1 := tbRegisterMissingAllocs st st.mem.allocations
  (execCoreCallTb {} 0 { isFreeze := true } st1 op [(ty, v)]
    [tbStampValFromRoots st1.allocRootTags v] dst).1

/-- Guard `ref_holders_tb_branch`: in Tree Borrows, `?` does not pass on a valid
`&word` for a `word: Word` of type `struct Word<'a>(&'a u64)`, because its
contract follows the reference stored there. It passes on a `&[u64; 1]`. -/
theorem refute_tb_ref_holder_branch :
    let u64 : MirTy := .int .i64 false
    let word : MirTy := .struct_ ⟨11, 8, 3, [0]⟩ [.ref .shared u64]
    let run (ok : MirTy) : CoreCallOutcome :=
      runHolderTb (.tryBranchResult ok .bool) (twoArms 90 16 ok .bool)
        (.adtVal 0 (.tuple [.ptr ⟨some 2, 0, .isize⟩]))
        (twoArms 93 16 ok (twoArms 96 16 .never .bool))
    run (.ref .shared word) = .fault .unsupported ∧
    (match run (.ref .shared (.array u64 1)) with
      | .ok (.adtVal 0 _) _ => true
      | _ => false) = true :=
  ⟨rfl, rfl⟩

/-- Guard `ref_holders_tb_size`: Tree Borrows has the size of a `bool`, but not
of an `Option<&bool>` that is not a payload enum. -/
theorem refute_tb_size_only_sequential :
    let st : StateTb := {
      frames := []
      nextFrameId := 1
      nextTag := 1
      tbState := { frames := [], allocTrees := [] }
      memTags := []
      allocRootTags := []
      callerMem := ⟨[]⟩
      mem := { nextAllocId := 1, allocations := [] }
    }
    let run (ty : MirTy) : CoreCallOutcome :=
      (execCoreCallTb {} 0 { isFreeze := true } st (.memSizeOf ty) [] []
        (.int .isize false)).1
    run (.option (.ref .shared .bool)) = .fault .unsupported ∧
    run .bool = .ok (.scalar ⟨.isize, false, 1⟩) st.mem :=
  ⟨rfl, rfl⟩

/-- `Option<e>` of `size` bytes, as the payload enum with a niche in `e`. -/
private def nicheOption (e : MirTy) (size : Nat) : MirTy :=
  .adtEnum ⟨4, size, 3, .isize, true, [0, 1], 0, .isize, false,
    0, 18446744073709551615, .niche 1 0 0 0⟩
    [.struct_ ⟨5, size, 3, []⟩ [], .struct_ ⟨6, size, 3, [0]⟩ [e]]
/-- Guards `ref_holders_tb_try`, `ref_holders_tb_try_enum`,
`ref_holders_tb_try_ref`, and `ref_holders_tb_try_types`: in Tree Borrows, `?`
passes on an `Option<&mut NonZeroU8>` that is a payload enum without a look at
the place that it leads to, which holds a 0 here. It has no check for a
reference to such an enum, nor for one to a `struct Start<'a>(Bound<&'a [u8]>)`.
So one that is only an address has no verdict. The result must have the same
payload type as the argument, not one that `hideUnfollowedRefsTb` makes of
it. -/
theorem refute_tb_ref_enum_branch :
    let opt := nicheOption (.ref .mut (.nonZero .i8 false)) 8
    let key : MirTy := .ref .shared (.slice (.int .i8 false))
    let start : MirTy := .struct_ ⟨80, 24, 3, [0]⟩
      [.adtEnum ⟨81, 24, 3, .isize, true, [0, 1, 2], 0, .i8, false, 0, 1, .direct⟩
        [.struct_ ⟨82, 24, 3, [8]⟩ [key], .struct_ ⟨83, 24, 3, [8]⟩ [key],
          .struct_ ⟨84, 24, 3, []⟩ []]]
    let run (ok made : MirTy) (v : Val) : CoreCallOutcome :=
      runHolderTb (.tryBranchResult ok .bool) (twoArms 90 16 ok .bool)
        (.adtVal 0 (.tuple [v])) (twoArms 93 16 made (twoArms 96 16 .never .bool))
    let some_ := Val.adtVal 1 (.tuple [.ptr ⟨some 3, 0, .isize⟩])
    let otherEnum : MirTy :=
      .adtEnum ⟨4, 8, 3, .isize, true, [0, 1], 0, .isize, false,
        0, 18446744073709551615, .niche 1 0 0 0⟩
        [.unsafeCell (.struct_ ⟨5, 8, 3, []⟩ []),
          .unsafeCell (.struct_ ⟨6, 8, 3, [0]⟩ [.ref .mut (.nonZero .i8 false)])]
    (match run opt opt some_ with
      | .ok (.adtVal 0 (.tuple [.adtVal 1 _])) _ => true
      | _ => false) = true ∧
    run (.ref .shared opt) (.ref .shared opt) (.ptr ⟨some 2, 0, .isize⟩) =
      .fault .unsupported ∧
    run (.ref .shared start) (.ref .shared start) (.ptr ⟨none, 8, .isize⟩) =
      .fault .unsupported ∧
    (match twoArms 90 16 opt .bool with
      | .adtEnum l vs =>
        tryBranchUnfollowedTb { nextAllocId := 4, allocations := [] } opt .bool l vs
          (.adtVal 0 (.tuple [some_]))
          (twoArms 93 16 otherEnum (twoArms 96 16 .never .bool))
      | _ => .panicked) = .fault .unsupported :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A payload enum with two references, `a` and `b`, in its first variant. -/
private noncomputable def twoRefs (a b : MirTy) : MirTy :=
  .adtEnum ⟨85, 24, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨86, 24, 3, [8, 16]⟩ [a, b], .struct_ ⟨87, 24, 3, []⟩ []]

/-- Canary: in Tree Borrows, `?` has a result for an enum with a
`&struct Word<'a>(&'a u64)` and a `&mut u64` that meet only behind the stored
reference, which Tree Borrows does not follow (`tryBranchUnfollowedTb`). The
sequential model follows it and has none. The step would not see the buffer of a
`Vec` behind a reference in such an enum either (`hideUnfollowedRefsTb`), but no
body has a local of that type. -/
theorem canary_tb_branch_hidden_overlap :
    let u64 : MirTy := .int .i64 false
    let word : MirTy := .struct_ ⟨11, 8, 3, [0]⟩ [.ref .shared u64]
    let ok := twoRefs (.ref .shared word) (.ref .mut u64)
    let v := Val.adtVal 0 (.tuple [.adtVal 0
      (.tuple [.ptr ⟨some 2, 0, .isize⟩, .ptr ⟨some 3, 0, .isize⟩])])
    let flow := twoArms 93 32 ok (twoArms 96 16 .never .bool)
    let slot (aid : AllocId) : Allocation :=
      { allocId := aid, alignLog2 := 3, mutability := .mut
        bytes := List.replicate 8 (.init 0 (some 3)) }
    let m : MemoryState := { nextAllocId := 4, allocations := [slot 2, slot 3] }
    (match twoArms 90 32 ok .bool with
      | .adtEnum l vs =>
        match tryBranchUnfollowedTb m ok .bool l vs v flow with
        | .ok (.adtVal 0 (.tuple [.adtVal 0 _])) _ => true
        | _ => false
      | _ => false) = true ∧
    execCoreCallOpWithMemOutcome m (.tryBranchResult ok .bool)
      [(twoArms 90 32 ok .bool, v)] flow = .fault .unsupported ∧
    isSupportedTbLocalTy (twoArms 90 32 ok .bool) = true ∧
    isSupportedTbLocalTy (twoArms 90 32 (twoRefs (.ref .shared
      (.vec (.int .i8 false))) (.ref .mut (.int .i8 false))) .bool) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `ref_holders_tb_query`: in Tree Borrows, `Option::is_some` refuses a
reference to a payload enum with a reference, which its contract would follow.
It answers for a payload without one. -/
theorem refute_tb_ref_holder_query :
    let u64 : MirTy := .int .i64 false
    let run (payload : MirTy) : CoreCallOutcome :=
      runHolderTb (.optionIsSome payload) (.ref .shared (nicheOption payload 8))
        (.ptr ⟨some 2, 0, .isize⟩) .bool
    run (.ref .shared u64) = .fault .unsupported ∧
    (match run u64 with
      | .ok (.bool answer) _ => answer
      | _ => false) = true :=
  ⟨rfl, rfl⟩

end GuardMutation

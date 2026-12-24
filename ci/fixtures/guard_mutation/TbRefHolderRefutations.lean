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

end GuardMutation

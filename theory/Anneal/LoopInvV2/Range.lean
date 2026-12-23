-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.LeBytesBridge
public import Anneal.MirWp.V2StepShield

public section

namespace Anneal.LoopInvV2.Range

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-!
# Termination of a captured forward `Range<usize>` loop

`runs` takes the MIR state just before the `rangeNext` call as its cutpoint.
`callAndBranch` checks the call and its Option switch against the captured
MIR. The loop proof supplies the exit path for `None` and one path for
`Some i` back to the cutpoint. Both run in the Profile v2 machine.

This rule handles a single stack-resident range with no other allocations
and empty caller memory. The first borrow allocates the iterator at id 2
after the reserved return slot. Every later borrow reuses that allocation.
-/

abbrev u := MirTy.int .isize false
abbrev ty := MirTy.range u
abbrev num (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩

/-- Canonical little-endian memory at the polling site. -/
noncomputable abbrev mem (i n : Nat) : MemoryState :=
  { nextAllocId := 3, allocations := [
    {allocId := 2, alignLog2 := 3, mutability := .mut,
     bytes := (encodeUInt .little 8 i ++ encodeUInt .little 8 n).map
        (fun b => .init b none)}] }

abbrev ptr : PtrVal := ⟨some 2, 0, .isize⟩

private theorem valid {i n : Nat} :
    refValidInMem (mem i n) .mut ty (.ptr ptr) = .ok () := rfl

abbrev fits (n : Nat) := n < Nat.pow 2 64
private abbrev lay : LayoutData := ⟨16, 3⟩
abbrev point : MemPlace := ⟨2, 0⟩

theorem bits {n : Nat} (hn : fits n) : (BitVec.ofNat 128 n).toNat = n :=
  toNat_bvOfNat_128 (Nat.lt_trans hn (by decide))

theorem checked {n : Nat} (hn : fits n) : checkValV2 (num n) u = true :=
  checkVal_scalar_of_toNat_lt (w := .isize) (s := false)
    (x := BitVec.ofNat 128 n) (by rw [bits hn]; exact hn)

private theorem decode {n : Nat} (hn : fits n) :
    decodeUInt .little (encodeUInt .little 8 n) = n := by
  rw [LeBytesBridge.decodeUInt_encodeUInt]
  exact Nat.mod_eq_of_lt hn

private theorem load {i n : Nat} (hi : fits i) (hn : fits n) :
    loadMutSwapEndpointV2 (mem i n) ty lay ptr =
      .ok (some point, .range (UInt64.ofNat i) (UInt64.ofNat n)) := by
  change Except.ok (some point, Val.range
      (UInt64.ofNat (decodeUInt .little (encodeUInt .little 8 i)))
      (UInt64.ofNat (decodeUInt .little (encodeUInt .little 8 n)))) = _
  rw [decode hi, decode hn]

private theorem encoded {j : Nat} (hj : fits j) :
    encodeValV2 profileV2TargetEndian u (num j) =
      .ok ((encodeUInt .little 8 j).map (fun b => .init b none)) := by
  change (if !checkValV2 (num j) u then Except.error FaultKind.unsupported
    else if !checkVal (num j) u then Except.error FaultKind.unsupported
    else Except.ok ((encodeUInt .little 8 (BitVec.ofNat 128 j).toNat).map
      (fun b => AllocByte.init b none))) = _
  rw [checked hj, show checkVal (num j) u = true from checked hj, bits hj]
  rfl

private theorem stored {i n j : Nat} (hj : fits j) :
    storeRangeProgress (mem i n) ty point
      (.range (UInt64.ofNat j) (UInt64.ofNat n)) = .ok (mem j n) := by
  change storeIndirectV2 (mem i n) u point (num (UInt64.ofNat j).toNat) = _
  rw [toNat_uint64_ofNat_lt hj]
  unfold storeIndirectV2
  rw [encoded hj]
  rfl

private theorem poll {i n : Nat} (hi : i ≤ n) (hn : fits n) :
    execIteratorNext (mem i n) ty ptr rangeIteratorNextValue
      (storeRangeProgress (mem i n) ty) =
    if Nat.blt i n then .ok (.optionVal (some (num i)), mem (i + 1) n)
    else .ok (.optionVal none, mem i n) := by
  have hi' := Nat.lt_of_le_of_lt hi hn
  unfold execIteratorNext
  rw [valid, show layoutOfTyV2 ty = some lay from rfl]
  dsimp only
  rw [load hi' hn]
  dsimp only [rangeIteratorNextValue, rangeNextValue]
  rw [toNat_uint64_ofNat_lt hi', toNat_uint64_ofNat_lt hn]
  cases h : Nat.blt i n with
  | false => simp [rangeIteratorStep, h]
  | true =>
    have hj : fits (i + 1) := Nat.lt_of_le_of_lt (lt_of_blt_true h) hn
    simp [rangeIteratorStep, h, stored hj]
    rfl

private theorem callEq (m : MemoryState) :
    execCoreCallWithMemOutcome m .rangeNext [(.ref .mut ty, .ptr ptr)] (.option u) =
      CoreCallOutcome.ofExcept (execIteratorNext m ty ptr rangeIteratorNextValue
        (storeRangeProgress m ty)) := rfl

/-- Discriminant produced by the MIR read of the returned Option. -/
abbrev tag (v : Option Val) : Val :=
  .scalar ⟨.isize, true, BitVec.ofNat 128 (match v with | none => 0 | some _ => 1)⟩

/-- The continuation of a typical rustc `Iterator::next` call. -/
abbrev dispatch (src dst d empty more bad : Nat) : BasicBlock := {
  statements := [.storageDead src, .nop, .assign ⟨d, []⟩ (.discriminant ⟨dst, []⟩)]
  terminator := .switchInt (.move ⟨d, []⟩)
    ⟨[(BitVec.ofNat 128 0, empty), (BitVec.ofNat 128 1, more)], bad⟩
}

private theorem branch (v : Option Val) (empty more bad : Nat) :
    evalSwitchBranches .isize (BitVec.ofNat 128 (match v with | none => 0 | some _ => 1))
      bad [(BitVec.ofNat 128 0, empty), (BitVec.ofNat 128 1, more)] =
      .ok (if v.isSome then more else empty) := by
  have hz : truncateBits .isize (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 :=
    truncateBits_i64_ofNat_lt (by decide)
  have ho : truncateBits .isize (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 :=
    truncateBits_i64_ofNat_lt (by decide)
  cases v <;> simp only [evalSwitchBranches, hz, ho] <;> rfl

/-- Connect the polling rule to the generated call and Option switch.
Supply the call site, local numbers and branch targets. The boundary
states determine the slots. The remaining checks reduce on the captured
MIR, independent of the bound. The cursor type `R` and item type `T` are
arbitrary, for `Anneal.LoopInvV2.IntRange`, and so is the unwind action, which
differs between `-Cpanic=unwind` and `-Cpanic=abort`: the call never unwinds. -/
theorem callAndBranchAny {p : Program} {m m' : MemoryState} {v : Option Val}
    {R T : MirTy} {uw : UnwindAction}
    (body : Body) (bb : BasicBlock) (b j target src dst d empty more bad : Nat)
    {before moved assigned retired tagged : List LocalSlot}
    (h : execCoreCallWithMemOutcome m .rangeNext
        [(.ref .mut R, .ptr ptr)] (.option T) = .ok (.optionVal v) m')
    (hv : checkValV2 (.optionVal v) (.option T) = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body := by rfl)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb := by rfl)
    (hEnd : Trusted.MirSemantics.getElem? bb.statements j = none := by rfl)
    (hLen : Nat.beq j bb.statements.length = true := by rfl)
    (hTerm : bb.terminator = .coreCall .rangeNext [.move ⟨src, []⟩] ⟨dst, []⟩
      (some target) uw := by rfl)
    (hNext : Trusted.MirSemantics.getElem? body.basicBlocks target =
      some (dispatch src dst d empty more bad) := by rfl)
    (hAdm : coreCallOperandsAdmittedV2 before .rangeNext [.move ⟨src, []⟩]
      ⟨dst, []⟩ = true := by rfl)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst = some (.option T) := by rfl)
    (hArgs : evalArgOperandsV2 body.locals before m [.move ⟨src, []⟩] =
      .ok ([(.ref .mut R, .ptr ptr)], moved, m) := by rfl)
    (hSlot : Trusted.MirSemantics.getElem? moved dst = some (.immediate none) := by rfl)
    (hWrite : Trusted.MirSemantics.setElem? moved dst (.immediate (some (.optionVal v))) =
      some assigned := by rfl)
    (hNonRet : Nat.beq src 0 = false := by rfl)
    (hOld : Trusted.MirSemantics.getElem? assigned src = some (.immediate none) := by rfl)
    (hDead : Trusted.MirSemantics.setElem? assigned src .dead = some retired := by rfl)
    (hTy : placeStaticTyV2 body.locals ⟨d, []⟩ = some (.int .isize true) := by rfl)
    (hRead : evalRvalueV2 body.locals retired m' (.int .isize true)
      (.discriminant ⟨dst, []⟩) body.vtables = .ok (tag v, retired, m') := by rfl)
    (hTag : Trusted.MirSemantics.getElem? retired d = some (.immediate none) := by rfl)
    (hSet : Trusted.MirSemantics.setElem? retired d (.immediate (some (tag v))) =
      some tagged := by rfl)
    (hMove : evalPrimitiveOperandV2 body.locals tagged m' (.move ⟨d, []⟩) =
      .ok (tag v, retired, m') := by rfl) :
    RunsToV2 p (stateV2 (frameV2 p.entryDefId b j before) ⟨[]⟩ m)
      (stateV2 (frameV2 p.entryDefId (if v.isSome then more else empty) 0 retired) ⟨[]⟩ m') := by
  let atDispatch (i : Nat) (l : List LocalSlot) :=
    stateV2 (frameV2 p.entryDefId target i l) ⟨[]⟩ m'
  refine .step (s' := atDispatch 0 assigned) ?_ ?_
  · exact evalStepV2_coreCall_contract_ok (p := p)
      (f := frameV2 p.entryDefId b j before) (callers := []) (cm := ⟨[]⟩)
      hBody hBB hEnd hLen hTerm rfl hDst hArgs h
      (writePlaceV2_immediate_ok hv hSlot hWrite) rfl hAdm
  refine .step (s' := atDispatch 1 retired) ?_ ?_
  · exact evalStepV2_storageDead hBody hNext rfl hNonRet hOld hDead rfl
  refine .step (s' := atDispatch 2 retired) (evalStepV2_nop hBody hNext rfl) ?_
  refine .step (s' := atDispatch 3 tagged) ?_ ?_
  · have ok : checkValV2 (tag v) (.int .isize true) = true := by
      cases v with
      | none => exact checkVal_scalar_truncateBits .isize true (BitVec.ofNat 128 0)
      | some _ => exact checkVal_scalar_truncateBits .isize true (BitVec.ofNat 128 1)
    exact evalStepV2_assign_local hBody hNext rfl hTy hRead
      (writePlaceDestV2_immediate_ok ok hTag hSet)
  refine .step ?_ (.refl _)
  rw [evalStepV2_term hBody hNext rfl rfl]
  unfold evalTerminatorV2
  dsimp only [dispatch]
  rw [hMove]
  dsimp only [tag]
  rw [branch]
  rfl

/-- `callAndBranchAny` for a loop over a `Range<usize>` under
`-Cpanic=unwind`. -/
theorem callAndBranch {p : Program} {m m' : MemoryState} {v : Option Val}
    (body : Body) (bb : BasicBlock) (b j target src dst d empty more bad : Nat)
    {before moved assigned retired tagged : List LocalSlot}
    (h : execCoreCallWithMemOutcome m .rangeNext
        [(.ref .mut ty, .ptr ptr)] (.option u) = .ok (.optionVal v) m')
    (hv : checkValV2 (.optionVal v) (.option u) = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body := by rfl)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb := by rfl)
    (hEnd : Trusted.MirSemantics.getElem? bb.statements j = none := by rfl)
    (hLen : Nat.beq j bb.statements.length = true := by rfl)
    (hTerm : bb.terminator = .coreCall .rangeNext [.move ⟨src, []⟩] ⟨dst, []⟩
      (some target) .continue_ := by rfl)
    (hNext : Trusted.MirSemantics.getElem? body.basicBlocks target =
      some (dispatch src dst d empty more bad) := by rfl)
    (hAdm : coreCallOperandsAdmittedV2 before .rangeNext [.move ⟨src, []⟩]
      ⟨dst, []⟩ = true := by rfl)
    (hDst : Trusted.MirSemantics.getElem? body.locals dst = some (.option u) := by rfl)
    (hArgs : evalArgOperandsV2 body.locals before m [.move ⟨src, []⟩] =
      .ok ([(.ref .mut ty, .ptr ptr)], moved, m) := by rfl)
    (hSlot : Trusted.MirSemantics.getElem? moved dst = some (.immediate none) := by rfl)
    (hWrite : Trusted.MirSemantics.setElem? moved dst (.immediate (some (.optionVal v))) =
      some assigned := by rfl)
    (hNonRet : Nat.beq src 0 = false := by rfl)
    (hOld : Trusted.MirSemantics.getElem? assigned src = some (.immediate none) := by rfl)
    (hDead : Trusted.MirSemantics.setElem? assigned src .dead = some retired := by rfl)
    (hTy : placeStaticTyV2 body.locals ⟨d, []⟩ = some (.int .isize true) := by rfl)
    (hRead : evalRvalueV2 body.locals retired m' (.int .isize true)
      (.discriminant ⟨dst, []⟩) body.vtables = .ok (tag v, retired, m') := by rfl)
    (hTag : Trusted.MirSemantics.getElem? retired d = some (.immediate none) := by rfl)
    (hSet : Trusted.MirSemantics.setElem? retired d (.immediate (some (tag v))) =
      some tagged := by rfl)
    (hMove : evalPrimitiveOperandV2 body.locals tagged m' (.move ⟨d, []⟩) =
      .ok (tag v, retired, m') := by rfl) :
    RunsToV2 p (stateV2 (frameV2 p.entryDefId b j before) ⟨[]⟩ m)
      (stateV2 (frameV2 p.entryDefId (if v.isSome then more else empty) 0 retired) ⟨[]⟩ m') :=
  callAndBranchAny body bb b j target src dst d empty more bad h hv hBody hBB hEnd hLen hTerm
    hNext hAdm hDst hArgs hSlot hWrite hNonRet hOld hDead hTy hRead hTag hSet hMove

/-- Discharge the iterator protocol and its decreasing variant. `site`
can use `callAndBranch` for the standard rustc layout. The body can compute
any new accumulator, including a dependent pair carrying an invariant. -/
theorem runs {X : Type} {p : Program} {post : TerminalOut → Prop}
    {n : Nat} (hn : fits n)
    (head : Nat → X → State) (after : Nat → X → Option Val → State)
    (site : ∀ i j x v,
      execCoreCallWithMemOutcome (mem i n) .rangeNext
          [(.ref .mut ty, .ptr ptr)] (.option u) =
        .ok (.optionVal v) (mem j n) →
      checkValV2 (.optionVal v) (.option u) = true →
      RunsToV2 p (head i x) (after j x v))
    (exit : ∀ x, RunsV2 p post (after n x none))
    (body : ∀ i, i < n → ∀ x, ∃ y,
      RunsToV2 p (after (i + 1) x (some (num i))) (head (i + 1) y)) :
    ∀ i, i ≤ n → ∀ x, RunsV2 p post (head i x) := by
  have go : ∀ k i, i + k = n → ∀ x, RunsV2 p post (head i x) := by
    intro k
    induction k with
    | zero =>
      intro i eq x
      rw [Nat.add_zero] at eq
      subst i
      refine runsToV2_runsV2 (site n n x none ?_ rfl) (exit x)
      rw [callEq, poll (Nat.le_refl n) hn,
        (Anneal.InitLemmas.nat_blt_false_iff n n).2 (Nat.le_refl n)]
      rfl
    | succ k ih =>
      intro i eq x
      have hi : i < n := by
        rw [← eq]
        exact Nat.succ_le_succ (Nat.le_add_right i k)
      let ⟨y, path⟩ := body i hi x
      have ok : checkValV2 (.optionVal (some (num i))) (.option u) = true :=
        checked (Nat.lt_trans hi hn)
      refine runsToV2_runsV2 (site i (i + 1) x (some (num i)) ?_ ok)
        (runsToV2_runsV2 path (ih _ ?_ y))
      · rw [callEq, poll (Nat.le_of_lt hi) hn, blt_true_of_lt hi]
        rfl
      · rw [Nat.succ_add]
        exact eq
  intro i hi
  exact go (n - i) i (Nat.add_sub_of_le hi)

end Anneal.LoopInvV2.Range

end

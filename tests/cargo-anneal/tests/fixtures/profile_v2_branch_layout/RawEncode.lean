-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawMir
import SharedReturn
import Anneal.InitLemmas
import RawContext
import WriterFrame

namespace RawPage
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open RawMir SharedFrame TbTrace
open Anneal.MirWp Anneal.NatBitwise Anneal.InitLemmas

variable {p : Spec.Page} {n : Nat}

private abbrev uint (w : IntWidth) (n : Nat) : Val :=
  .scalar ⟨w, false, BitVec.ofNat 128 n⟩

private theorem typed (w : IntWidth) (h : n < intWidthModulus w) :
    checkValV2 (uint w n) (.int w false) = true :=
  checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_ofNat_of_lt w h⟩

private theorem index_lt (ok : p.valid) : p.index < 1048576 := by
  have h := Nat.mul_le_mul_left (p.index + 1)
    (Nat.pow_pos (n := p.order) (by decide : 0 < 2))
  rw [Nat.mul_one] at h
  exact Nat.lt_of_succ_le (Nat.le_trans h ok.2.2)

theorem plain (ok : p.valid) : SharedReturn.Plain ty_6 (Spec.pageVal p) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩
  exact (bool_and_iff _ _).mpr
    ⟨typed .i32 (Nat.lt_trans ok.1 (by decide)),
      (bool_and_iff _ _).mpr
        ⟨typed .i32 (Nat.lt_trans (index_lt ok) (by decide)),
          (bool_and_iff _ _).mpr
            ⟨typed .i8 (Nat.lt_of_le_of_lt ok.2.1 (by decide)), rfl⟩⟩⟩

private theorem bits (h : n < intWidthModulus .i64) :
    (BitVec.ofNat 128 n).toNat = n :=
  toNat_bvOfNat_128 (Nat.lt_trans h (by decide))

private theorem fits (h : n < intWidthModulus .i64) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus .i64 :=
  Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

private theorem widen {w : IntWidth} {st : StateTb} {dst : Nat} {tv : TbTagVal}
    (h : n < intWidthModulus w) (wide : n < intWidthModulus .i64)
    (ok : intFromPairAdmitted w false .i64 false = true) :
    execCoreCallTb {} dst {} st (.intFrom w false .i64 false)
      [(.int w false, uint w n)] [tv] (.int .i64 false) [] =
      (.ok (uint .i64 n) st.mem, .none, st) := by
  have eq : IntWidth.beq w w = true := by cases w <;> rfl
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntFrom, uint]
  rw [ok, eq, evalIntToIntCast_unsigned, bits wide, nat_mod_eq_of_lt h,
    nat_mod_eq_of_lt wide]
  rfl

private theorem mask (k : Nat) (h : n < Nat.pow 2 k)
    (bound : Nat.pow 2 k < intWidthModulus .i64) :
    evalBinOp .bitAnd (uint .i64 (Nat.pow 2 k - 1)) (uint .i64 n) =
      .ok (uint .i64 n) := by
  have m : Nat.pow 2 k - 1 < intWidthModulus .i64 :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) bound
  have small := Nat.lt_trans h bound
  have step := evalBinOp_bitAnd_eq .i64 false _ _ (fits m) (fits small)
  rw [bits m, bits small, land_comm, land_two_pow_sub_one_eq_mod,
    nat_mod_eq_of_lt h, truncateBits_ofNat_of_lt .i64 small] at step
  exact step

private theorem shift {k : Nat} (h : n < intWidthModulus .i64) (count : k < 64)
    (bound : Nat.pow 2 k * n < intWidthModulus .i64) :
    evalBinOp .shl (uint .i64 n) (.scalar ⟨.i32, true, BitVec.ofNat 128 k⟩) =
      .ok (uint .i64 (Nat.pow 2 k * n)) := by
  have hk : k < intWidthModulus .i64 := Nat.lt_trans count (by decide)
  have signed : (BitVec.ofNat 128 k).toNat < intWidthHalfModulus .i32 := by
    rw [bits hk]
    exact Nat.lt_trans count (by decide)
  have step := evalBinOp_shl_unsigned_signed_rhs_eq .i64 .i32 (fits h) signed
  have mul : Nat.shiftLeft n k = Nat.pow 2 k * n :=
    (Nat.shiftLeft_eq n k).trans (Nat.mul_comm _ _)
  rw [bits h, bits hk, show IntWidth.i64.bitWidth = 64 from rfl,
    nat_mod_eq_of_lt count, mul, nat_mod_eq_of_lt bound] at step
  exact step

-- The low field cannot set any bit of the shifted field. This also
-- accounts for the reserved bits between the region and the order.
private theorem disjoint {x k : Nat} (low : x < Nat.pow 2 k) (y : Nat) :
    Nat.lor x (Nat.pow 2 k * y) = x + Nat.pow 2 k * y := by
  have h : Nat.land x (Nat.shiftLeft y k) = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [testBit_land, testBit_shiftLeft, zero_testBit]
    cases Nat.lt_or_ge i k with
    | inl lt =>
      rw [decide_eq_false (Nat.not_le_of_gt lt), Bool.false_and, Bool.and_false]
    | inr ge =>
      have bound := Nat.pow_le_pow_right (by decide : 0 < 2) ge
      rw [testBit_eq_false_of_lt (Nat.lt_of_lt_of_le low bound), Bool.false_and]
  rw [show Nat.shiftLeft y k = Nat.pow 2 k * y from
    (Nat.shiftLeft_eq y k).trans (Nat.mul_comm _ _)] at h
  have eq := lor_add_land x (Nat.pow 2 k * y)
  rw [h, Nat.add_zero] at eq
  exact eq

private theorem combine {x y k : Nat} (low : x < Nat.pow 2 k)
    (bound : x + Nat.pow 2 k * y < intWidthModulus .i64) :
    evalBinOp .bitOr (uint .i64 x) (uint .i64 (Nat.pow 2 k * y)) =
      .ok (uint .i64 (x + Nat.pow 2 k * y)) := by
  have a := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) bound
  have b := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound
  have step := evalBinOp_bitOr_eq .i64 false _ _ (fits a) (fits b)
  rw [bits a, bits b, disjoint low, truncateBits_ofNat_of_lt .i64 bound] at step
  exact step

private theorem littleBytes (k n : Nat) :
    (leBytesOfNat k n).map (fun b => uint .i8 b.toNat) =
      (Spec.little k n).map Spec.byteVal := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [leBytesOfNat, Spec.little, List.map_cons, List.map_cons,
      u8_toNat_ofNat_of_lt (nat_mod_lt _ (by decide)), ih]
    rfl

theorem plainBytes (p : Spec.Page) :
    SharedReturn.Plain (.array (.int .i8 false) 8)
      (Spec.arrayVal p.encode) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩
  have uniform (bs : Spec.Bytes) :
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
        (bs.map Spec.byteVal) = true := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      exact (bool_and_iff _ _).mpr ⟨typed .i8 b.isLt, ih⟩
  exact (bool_and_iff _ _).mpr ⟨rfl, uniform _⟩

private theorem toBytes {st : StateTb} (small : n < intWidthModulus .i64) :
    execCoreCallTb {} 0 {} st (.intToLeBytes .i64 false)
      [(.int .i64 false, uint .i64 n)] [.none] (.array (.int .i8 false) 8) [] =
      (.ok (Spec.arrayVal (Spec.little 8 n)) st.mem, .none, st) := by
  have wf : (ScalarVal.mk .i64 false (BitVec.ofNat 128 n)).wf = true := by
    dsimp only [ScalarVal.wf]
    rw [truncateBits_ofNat_of_lt .i64 small, beq_self_eq_true]
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome, execCoreCallOp,
    execIntToBytes, uint]
  rw [wf, bits small]
  dsimp only [encodeUInt]
  rw [littleBytes]
  rfl

private theorem binary {tys : List MirTy} {dst : Nat} {st : StateTb}
    {ls ls₁ ls₂ : Slots} {ts ts₁ ts₂ : TbTrace.Tags}
    {op : BinOp} {a b : Operand} {l r : ScalarVal} {v : Val}
    (lhs : evalPrimitiveOperandTb tys ls ts st a =
      .ok (.scalar l, ls₁, ts₁, st))
    (rhs : evalPrimitiveOperandTb tys ls₁ ts₁ st b =
      .ok (.scalar r, ls₂, ts₂, st))
    (result : evalBinOp op (.scalar l) (.scalar r) = .ok v) :
    evalRvalueTb {} (some dst) tys ls ts st (.int .i64 false)
      (.binaryOp op a b) [] = .ok (v, .none, ls₂, ts₂, st) := by
  rw [evalRvalueTb]
  · simp only [lhs, rhs, result]
  · intro h
    subst op
    dsimp only [evalBinOp] at result
    cases same : IntWidth.beq l.width r.width && (l.signed == r.signed) <;>
      rw [same] at result <;> cases result

private abbrev low (p : Spec.Page) := p.index + Nat.pow 2 20 * p.region
private abbrev word (p : Spec.Page) := low p + Nat.pow 2 59 * p.order

private theorem low_lt (ok : p.valid) : low p < Nat.pow 2 59 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt (index_lt ok))
    (Nat.mul_le_mul_left (Nat.pow 2 20) (Nat.le_of_lt ok.1))) (by decide)

private theorem word_lt (ok : p.valid) : word p < intWidthModulus .i64 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_of_lt (low_lt ok))
    (Nat.mul_le_mul_left (Nat.pow 2 59) ok.2.1)) (by decide)

variable {s : StateTb} {x : Loans} {stack : Stack} {root : Nat}
  {post : TerminalOut → Prop}

-- The page contains no references. Parameter retagging preserves its
-- incoming tag, and the three integer conversions discard the field tags.
private theorem runWithTag (tv : TbTagVal) (ok : p.valid)
    (next : SharedReturn.AtReturn (entryProgForBody program root) tbProgramMeta
      post s stack x 6 body_6 (Spec.arrayVal p.encode) .none) :
    Runs (entryProgForBody program root) tbProgramMeta post
      (first s stack x 6 body_6 [Spec.pageVal p] [tv]) := by
  have index32 : p.index < intWidthModulus .i32 :=
    Nat.lt_trans (index_lt ok) (by decide)
  have index64 : p.index < intWidthModulus .i64 :=
    Nat.lt_trans index32 (by decide)
  refine steps 3 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (typed .i32 index32) rfl rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (widen index32 index64 rfl) rfl (typed .i64 index64) rfl ?_
  refine steps 1 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mask 20 (index_lt ok) (by decide)))
    (typed .i64 index64) rfl rfl ?_

  have region32 : p.region < intWidthModulus .i32 :=
    Nat.lt_trans ok.1 (by decide)
  have region64 : p.region < intWidthModulus .i64 :=
    Nat.lt_trans region32 (by decide)
  have lo : low p < intWidthModulus .i64 := Nat.lt_trans (low_lt ok) (by decide)
  have region : Nat.pow 2 20 * p.region < intWidthModulus .i64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ p.index) lo
  refine steps 5 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (typed .i32 region32) rfl rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (widen region32 region64 rfl) rfl (typed .i64 region64) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mask 20 ok.1 (by decide))) (typed .i64 region64) rfl rfl ?_
  -- Each shift checks its constant count against the 64-bit width.
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (shift region64 (by decide) region))
    (typed .i64 region) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (combine (k := 20) (y := p.region) (index_lt ok) lo))
    (typed .i64 lo) rfl rfl ?_

  have small : p.order < Nat.pow 2 5 := Nat.lt_of_le_of_lt ok.2.1 (by decide)
  have order8 : p.order < intWidthModulus .i8 := Nat.lt_trans small (by decide)
  have order64 : p.order < intWidthModulus .i64 :=
    Nat.lt_trans order8 (by decide)
  have order : Nat.pow 2 59 * p.order < intWidthModulus .i64 :=
    Nat.lt_of_le_of_lt (Nat.le_add_left _ (low p)) (word_lt ok)
  refine steps 5 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl (typed .i8 order8) rfl rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (widen order8 order64 rfl) rfl (typed .i64 order64) rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (mask 5 small (by decide))) (typed .i64 order64) rfl rfl ?_
  refine steps 4 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (shift order64 (by decide) order))
    (typed .i64 order) rfl rfl ?_
  refine steps 1 rfl ?_
  refine TbTrace.assign rfl rfl rfl rfl rfl
    (binary rfl rfl (combine (y := p.order) (low_lt ok) (word_lt ok)))
    (typed .i64 (word_lt ok)) rfl rfl ?_

  refine steps 2 rfl ?_
  dsimp only [TbTrace.advance, TbTrace.jump, WriterHeap.Heap.apply]
  refine TbTrace.assign rfl rfl rfl rfl rfl rfl
    (typed .i64 (word_lt ok)) rfl rfl ?_
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (toBytes (word_lt ok)) rfl (plainBytes p).typed rfl ?_
  refine steps 2 rfl ?_
  exact next 6 2 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

/-- Run `PageNumber::to_le_bytes` with the tag from struct construction.
The return continuation receives the encoded bytes and unchanged loans. -/
theorem run (ok : p.valid)
    (next : SharedReturn.AtReturn (entryProgForBody program root) tbProgramMeta
      post s stack x 6 body_6 (Spec.arrayVal p.encode) .none) :
    Runs (entryProgForBody program root) tbProgramMeta post
      (first s stack x 6 body_6 [Spec.pageVal p]
        [.seq [.none, .none, .none]]) :=
  runWithTag _ ok next

/-- A page passed without a structured tag produces the same bytes. -/
theorem runNone (ok : p.valid)
    (next : SharedReturn.AtReturn (entryProgForBody program root) tbProgramMeta
      post s stack x 6 body_6 (Spec.arrayVal p.encode) .none) :
    Runs (entryProgForBody program root) tbProgramMeta post
      (first s stack x 6 body_6 [Spec.pageVal p] [.none]) :=
  runWithTag _ ok next

end RawPage

namespace RawEncode
open SharedHeap Trusted.MirAst Trusted.MirSemantics
open RawContext RawMir WriterHeap TbTrace

/-- Execute the call to `PageNumber::to_le_bytes` in a branch writer.
Use `structured := true` for a page stamped at root entry. The move passes
the tag to the callee and clears the temporary that held the page.
The caller resumes with the encoded bytes and no tag in the destination. -/
theorem call {s : StateTb} {x : Heap} {p : Spec.Page}
    {fn pc stmt src dst target : Nat} {parent : Body} {bb : BasicBlock}
    {ls xs ys : Slots} {ts us vs : TbTrace.Tags} {old : Option Val}
    {post : TerminalOut → Prop}
    (valid : WriterHeap.Valid s.mem x) (ok : p.valid) (structured : Bool)
    (body : Trusted.MirSemantics.getElem? program.bodies fn = some parent)
    (block : Trusted.MirSemantics.getElem? parent.basicBlocks pc = some bb)
    (last : stmt = bb.statements.length)
    (term : bb.terminator = .call 6 [.move ⟨src, []⟩] ⟨dst, []⟩
      (some target) .unreachable)
    (place : (!moveDefinitelyDisjoint [.move ⟨src, []⟩] ⟨dst, []⟩ ||
      callInPlaceArgsV2 ls [.move ⟨src, []⟩] ||
      localIsIndirectV2 ls dst) = false)
    (dest : Trusted.MirSemantics.getElem? parent.locals dst =
      some (.array (.int .i8 false) 8))
    (actual : evalArgOperandsTb parent.locals ls ts
      (atFrame s {id := 1} x fn pc stmt ls ts) [.move ⟨src, []⟩] =
        .ok ([(ty_6, Spec.pageVal p)],
          [if structured then .seq [.none, .none, .none] else .none],
          xs, us, atFrame s {id := 1} x fn pc stmt ls ts))
    (live : Trusted.MirSemantics.getElem? xs dst = some (.immediate old))
    (saved : put dst xs us (Spec.arrayVal p.encode) .none = some (ys, vs))
    (next : ∀ y, WriterHeap.Valid s.mem y → Preserves x y →
      Runs (api fn) tbProgramMeta post
        (atFrame s {id := 1} y fn target 0 ys vs)) :
    Runs (api fn) tbProgramMeta post
      (atFrame s {id := 1} x fn pc stmt ls ts) := by
  let y := beginHeap x
  let ⟨start, good⟩ := beginFrame valid
  have check : checkArgsMatchV2 [Spec.pageVal p] [ty_6] = true :=
    Bool.and_eq_true_iff.mpr ⟨(RawPage.plain ok).typed, rfl⟩
  refine .step (SharedCall.dispatch (x := loans x) (y := loans y)
    (callee := body_6) (actuals := [(ty_6, Spec.pageVal p)])
    rfl rfl body block last term rfl place dest
    rfl rfl rfl rfl rfl rfl rfl rfl actual live
    rfl rfl rfl check rfl rfl rfl start rfl) ?_
  -- The page holds only integers. Entry opens an empty protector frame,
  -- and the body leaves the caller's loans intact.
  let ⟨tree, exit, frames, valid', fresh⟩ :=
    WriterExit.exit (x := y) (tags := []) rules good rfl valid.frames
      (fun _ _ hp => nomatch hp)
  let z := {y with tree}
  have kept : Preserves x z :=
    ⟨frames, Nat.le_succ _, fun _ => rfl, fun _ _ w => w,
      fun _ _ r => r, fresh⟩
  let caller := SharedFrame.Stack.frame {id := 1} fn pc stmt xs us
  let stack : SharedFrame.Stack :=
    ⟨x.frame, some ⟨dst, []⟩, some target, [caller]⟩
  have resume : SharedReturn.AtReturn (api fn) tbProgramMeta post s stack
      (loans y) 6 body_6 (Spec.arrayVal p.encode) .none := by
    have bytes := RawPage.plainBytes p
    refine SharedReturn.transfer (x := loans x) (caller := caller)
      (callerBody := parent) rfl rfl rfl rfl bytes.typed (bytes.valid _)
      (bytes.spans _) (bytes.owned _) body block last term rfl dest ?_
    exact ⟨loans z, exit, rfl, rfl, fun st _ =>
      ⟨loans z, .none, ys, vs, bytes.reborrow _ _, saved, next z valid' kept⟩⟩
  cases structured with
  | false => exact RawPage.runNone ok resume
  | true => exact RawPage.run ok resume

end RawEncode

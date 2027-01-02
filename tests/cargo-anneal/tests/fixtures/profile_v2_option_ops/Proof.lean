-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import Anneal.MirSymExec.V2.Program.Function
import Anneal.MirSymExec.V2.Program.Read
import Anneal.MirWp.V2UnwindShield
import Anneal.Stdlib.Common
import Anneal.VecOpsV2

/-!
A symbolic execution proves the functions whose values stay out of memory. The
others take these steps by hand:

* `map` moves the payload out of the tuple of the closure's arguments, which
  goes through a stack slot.
* `expect` and `unwrap` panic with a message, which is a constant in memory.
* `as_ref` borrows the vector in the option, and `is_some` then reads the new
  option through a reference to a stack slot.
-/

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.MirSymExec.V2 Anneal.MirSymExec.V2.ProgramExec
open Anneal.CallSummaryV2 Anneal.VecBufV2 Anneal.VecFrameV2
open Anneal.MirWp.V2Memory.Internal Captured

/-! ## Runs and stack slots -/

local macro "finish_frame " ret:term " from " mem:term : tactic =>
  `(tactic|
    (apply close_frame $ret <;>
      first
      | rfl
      | apply cleanup_now $mem <;> rfl
      | apply cleanup_one $mem <;> rfl))

/-- Run `n` steps of a function that is not called by another one. -/
local macro "run " n:num : tactic =>
  `(tactic| refine segment_sound (stop := fun _ => false) (fuel := $n) ?_)

/-- Run function `n` to its return. -/
local macro "run_to_return " n:num : tactic =>
  `(tactic| refine segment_sound
    (stop := atReturn (entryProgForBody program $n)) (fuel := 40) ?_)

/-- Read the variant `n` of an enum, and branch on it. -/
local macro "branch " n:num : tactic =>
  `(tactic|
    (refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
       (v := .scalar ⟨.isize, true, BitVec.ofNat 128 $n⟩) rfl rfl) ?_
     refine runsV2_step rfl ?_))

/-- The result of a function that is not called by another one. -/
theorem returns {p : Program} {out : TerminalOut} {s : State}
    (h : Accepts p root (fun o => o = out) out → RunsV2 p (fun o => o = out) s) :
    RunsV2 p (fun o => o = out) s :=
  h (accepts_root rfl)

/-- Write all bytes of a new stack slot. -/
theorem write_slot {m : MemoryState} {l : LayoutData} {bs bs' : List AllocByte}
    (hf : Fresh m) (hz : Nat.beq l.size 0 = false) (hl : bs.length = l.size)
    (hl' : bs'.length = l.size) :
    writeBytes (extend m l bs true) (address m) l.alignLog2 bs' =
      .ok (extend m l bs' true) := by
  have hdrop : bs.drop l.size = [] := by rw [← hl]; exact drop_all bs
  unfold writeBytes
  rw [show (address m).allocId = m.nextAllocId from rfl, find_extend hf]
  dsimp only
  rw [hl', hz, ite_bool_false rfl, show (address m).offset = 0 from rfl,
    stack_bounds m l bs hl, stack_aligned]
  rw [ite_bool_false (show
    (!(stackAlloc m l bs true).live || !true || !true) = false from rfl)]
  dsimp only [stackAlloc]
  rw [List.take_zero, List.nil_append, Nat.zero_add, hdrop, List.append_nil]
  exact congrArg (fun xs => Except.ok (MemoryState.mk (m.nextAllocId + 1)
    xs m.exposedAllocs)) (replace_extend hf l bs bs' true true)

/-- Read all bytes of a new stack slot. -/
theorem read_slot {m : MemoryState} {l : LayoutData} {bs : List AllocByte}
    (hf : Fresh m) (hz : Nat.beq l.size 0 = false) (hl : bs.length = l.size) :
    readBytes (extend m l bs true) (address m) l.size l.alignLog2 = .ok bs := by
  unfold readBytes
  rw [show (address m).allocId = m.nextAllocId from rfl, find_extend hf]
  dsimp only
  rw [hz, ite_bool_false rfl, show (address m).offset = 0 from rfl,
    stack_bounds m l bs hl, stack_aligned]
  rw [ite_bool_false (show
    (!(stackAlloc m l bs true).live || !true || !true) = false from rfl)]
  dsimp only [stackAlloc]
  rw [List.drop_zero, ← hl, take_all]

/-- Free a stack slot. -/
theorem spill_freed {m : MemoryState} (hf : Fresh m) (l : LayoutData)
    (bs : List AllocByte) :
    deallocateStack (extend m l bs true) (address m) =
      .ok (released (extend m l bs true) (address m)) := by
  have h := deallocate_extend hf l bs
  exact h.trans (congrArg Except.ok (afterFree_eq h).symm)

/-- The caller's memory after a stack slot is freed. -/
theorem spill_restored {cm : CallerMemory} {m : MemoryState}
    (hm : Restored cm m) (l : LayoutData) (bs : List AllocByte) :
    Restored cm (released (extend m l bs true) (address m)) := by
  rw [show released (extend m l bs true) (address m) = _ from
    afterFree_eq (deallocate_extend hm.2.1 l bs)]
  exact hm.extend_dead _ _

/-- A struct with one field. -/
theorem field_ok {v : Val} {t : MirTy} (h : checkValV2 v t = true) :
    checkValV2List [v] [t] = true :=
  checkValV2List_cons_iff.mpr ⟨_, _, rfl, h, rfl⟩

/-! ## `u8::from(bool)` and the identity `Into` -/

theorem from_bool_ok : VerifiedFn program 5 body_5 Spec.fromBool := by
  apply verify_function rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro i cm m hm
  apply ForArgs.cons
  intro v hv
  apply ForArgs.nil
  let ⟨b, hb⟩ := checkValV2_bool_iff.mp hv
  subst hb
  refine prove_segment 40 (atReturn (entryProgForBody program i)) rfl
    fun _ _ h => ?_
  cases b <;> (repeat (refine ⟨rfl, ?_⟩)) <;> finish_frame h from hm

theorem convert_ok : VerifiedFn program 7 body_7 Spec.same := by
  apply verify_function rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro i cm m hm
  apply ForArgs.uint
  intro x hx
  apply ForArgs.nil
  refine prove_segment 40 (atReturn (entryProgForBody program i)) rfl
    fun _ _ h => ?_
  repeat (refine ⟨unsigned_ok hx, ?_⟩)
  finish_frame h from hm

theorem into_same_ok : VerifiedFn program 6 body_6 Spec.same := by
  apply verify_function rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro i cm m hm
  apply ForArgs.uint
  intro x hx
  apply ForArgs.nil
  have args := (PlainArgs.nil m).uint hx
  refine prove_segment 6 (reached 7) rfl fun link post h => ?_
  -- The function never aborts, so the check is constant.
  apply checked_direct (w := .i8) (n := 0) (fuel := 6)
    (ret := unsigned .i32 x) (result := unsigned .i32 x)
    args (convert_ok.call hm args rfl) h <;>
    first | rfl | exact unsigned_ok hx | intro mem live _ hr
  finish_frame hr from live

/-! ## `Option::map` -/

theorem four {α : Type} {bs : List α} (h : bs.length = 4) :
    ∃ a b c d, bs = [a, b, c, d] := by
  match bs, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- The bytes of a one-field struct are the ones of its field. -/
theorem field_bytes {x : BitVec 128} (hx : x.toNat < intWidthModulus .i32) :
    RoundTrip ty_0 (.tuple [unsigned .i32 x]) ⟨4, 2⟩ ∧
    decodeValV2 profileV2TargetEndian (.int .i32 false)
      (stored ty_0 (.tuple [unsigned .i32 x])) =
      .ok (some (unsigned .i32 x)) := by
  have hv : checkValV2 (.scalar ⟨.i32, false, x⟩) (.int .i32 false) = true :=
    unsigned_ok hx
  have hs : checkValV2 (.tuple [unsigned .i32 x]) ty_0 = true :=
    checkValV2_struct_iff.mpr ⟨_, rfl, field_ok (unsigned_ok hx)⟩
  refine Exists.elim (decodeValV2_encodeValV2_int hv) fun bs hbs => ?_
  have he := hbs.1
  have hl : bs.length = 4 := hbs.2.1
  have hd := hbs.2.2
  clear hbs
  match bs, hl with
  | [a, b, c, d], _ =>
  have h : encodeValV2 profileV2TargetEndian ty_0 (.tuple [unsigned .i32 x]) =
      .ok [a, b, c, d] := by
    change (if !checkValV2 (.tuple [unsigned .i32 x]) ty_0 then
      Except.error FaultKind.unsupported
      else encodeStructFieldsV2 profileV2TargetEndian (List.replicate 4 .uninit)
        [0] [.int .i32 false] [unsigned .i32 x]) = _
    rw [ite_bool_false (by rw [hs]; rfl)]
    unfold encodeStructFieldsV2
    rw [show unsigned .i32 x = .scalar ⟨.i32, false, x⟩ from rfl, he]
    rfl
  have g : decodeValV2 profileV2TargetEndian ty_0 [a, b, c, d] =
      .ok (some (.tuple [unsigned .i32 x])) := by
    change (match decodeStructFieldsV2 profileV2TargetEndian [a, b, c, d]
        [0] [.int .i32 false] with
      | .error k => Except.error k
      | .ok none => .ok none
      | .ok (some vs) => .ok (some (Val.tuple vs))) = _
    unfold decodeStructFieldsV2
    rw [show layoutOfTyV2 (.int .i32 false) = some ⟨4, 2⟩ from rfl]
    dsimp only
    rw [show List.take 4 (List.drop 0 [a, b, c, d]) = [a, b, c, d] from rfl, hd]
    rfl
  refine ⟨⟨rfl, rfl, _, h, rfl, g⟩, ?_⟩
  unfold stored
  rw [h]
  exact hd

/-- The slot of a struct whose only field was moved out. -/
noncomputable def emptied (m : MemoryState) : MemoryState :=
  extend m ⟨4, 2⟩ (List.replicate 4 .uninit) true

/-- Moving the only field out of a struct local goes through memory. -/
theorem move_field {b : Body} {ls ls' : List LocalSlot} {m : MemoryState}
    {x : BitVec 128} {id : LocalId} (hf : Fresh m)
    (hx : x.toNat < intWidthModulus .i32)
    (ht : Trusted.MirSemantics.getElem? b.locals id = some ty_0)
    (hs : Trusted.MirSemantics.getElem? ls id =
      some (.immediate (some (.tuple [unsigned .i32 x]))))
    (hs' : Trusted.MirSemantics.setElem? ls id (.indirect (address m)) =
      some ls') :
    evalRvalueV2 b.locals ls m (.int .i32 false)
      (.use (.move ⟨id, [.field 0 (.int .i32 false)]⟩)) b.vtables =
      .ok (unsigned .i32 x, ls', emptied m) := by
  have hb := field_bytes hx
  have hp : promoteLocalToMemory b.locals ls m id =
      .ok (ty_0, address m, ls',
        spill m ty_0 (.tuple [unsigned .i32 x]) ⟨4, 2⟩) := by
    unfold promoteLocalToMemory
    rw [ht, hs]
    dsimp only
    rw [show layoutOfTyV2 ty_0 = some ⟨4, 2⟩ from rfl]
    change (match storeIndirectV2 (allocateStack m ⟨4, 2⟩).1 ty_0 (address m)
        (.tuple [unsigned .i32 x]) with
      | .error k => Except.error k
      | .ok mem2 =>
        match Trusted.MirSemantics.setElem? ls id (.indirect (address m)) with
        | some locals1 => .ok (ty_0, address m, locals1, mem2)
        | none => .error .unsupported) = _
    rw [store_fresh hf hb.1]
    dsimp only
    rw [hs']
  have hm : moveLocalPlaceV2 b.locals ls m ⟨id, [.field 0 (.int .i32 false)]⟩ =
      .ok (.int .i32 false, some (unsigned .i32 x), ls', emptied m) := by
    unfold moveLocalPlaceV2
    dsimp only
    rw [hp]
    dsimp only
    rw [show projectMemoryPlaceV2 _ (address m).allocId (address m).offset ty_0
      [] [.field 0 (.int .i32 false)] = .ok (.int .i32 false, 0) from rfl]
    dsimp only
    have hr : loadPlaceLeafAtV2
        (spill m ty_0 (.tuple [unsigned .i32 x]) ⟨4, 2⟩) ty_0
        [.field 0 (.int .i32 false)] (.int .i32 false) (address m) =
        .ok (some (unsigned .i32 x)) := by
      change (match readBytes (extend m ⟨4, 2⟩ _ true) (address m) 4 2 with
        | .error k => Except.error k
        | .ok bytes => decodeValV2 profileV2TargetEndian (.int .i32 false) bytes) = _
      rw [read_slot hf rfl hb.1.bytes.2.1]
      exact hb.2
    have hw : deinitPlaceLeafAtV2
        (spill m ty_0 (.tuple [unsigned .i32 x]) ⟨4, 2⟩) ty_0
        [.field 0 (.int .i32 false)] (.int .i32 false) (address m) =
        .ok (emptied m) :=
      write_slot hf rfl hb.1.bytes.2.1 rfl
    rw [show MemPlace.mk (address m).allocId 0 = address m from rfl, hr]
    dsimp only
    rw [ite_bool_false (by rfl), hw]
  dsimp only [evalRvalueV2, evalOperandToSlotV2]
  have hp' : readPlaceV2 b.locals ls m true ⟨id, [.field 0 (.int .i32 false)]⟩ =
      .ok (.int .i32 false, some (unsigned .i32 x), ls', emptied m) := by
    unfold readPlaceV2
    dsimp only
    rw [ht, hs]
    dsimp only
    exact hm
  rw [hp']
  rfl

/-- `u64::from` of a `u32`. -/
theorem widened (m : MemoryState) {x : BitVec 128}
    (hx : x.toNat < intWidthModulus .i32) :
    execCoreCallOpWithMemOutcome m (.intFrom .i32 false .i64 false)
      [(.int .i32 false, unsigned .i32 x)] (.int .i64 false) =
      .ok (unsigned .i64 x) m := by
  have hb : truncateBits .i64 (BitVec.ofNat 128 x.toNat) = x := by
    have he : BitVec.ofNat 128 x.toNat = x := by
      cases x with
      | ofFin y =>
        exact congrArg BitVec.ofFin
          (Fin.eq_of_val_eq (Nat.mod_eq_of_lt y.isLt))
    rw [he, truncateBits_of_toNat_lt (Nat.lt_trans hx (by decide))]
  unfold execCoreCallOpWithMemOutcome
  dsimp only
  change execCoreCallWithMemOutcome m (.intFrom .i32 false .i64 false) _ _ = _
  unfold execCoreCallWithMemOutcome
  dsimp only
  change (match execIntFrom .i32 false .i64 false
      [(.int .i32 false, unsigned .i32 x)] (.int .i64 false) with
    | .ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  change (match evalIntToIntCast (unsigned .i32 x) (.int .i64 false) with
    | .ok v => CoreCallOutcome.ok v m
    | .error k => .fault k) = _
  change CoreCallOutcome.ok (.scalar ⟨.i64, false,
    truncateBits .i64 (BitVec.ofNat 128 (truncateBits .i32 x).toNat)⟩) m = _
  rw [truncateBits_of_toNat_lt hx, hb]
  rfl

/-- `map` of a `Some`. -/
theorem map_some {cm : CallerMemory} {m : MemoryState} (hm : Restored cm m)
    {x : BitVec 128} (hx : x.toNat < intWidthModulus .i32) :
    RunsV2 (entryProgForBody program 2)
      (fun o => o = .returned ⟨.optionVal (some (unsigned .i64 x)), cm⟩)
      (enter root 2 body_2 cm m [.optionVal (some (unsigned .i32 x))]) := by
  refine returns fun h => segment_sound (stop := fun _ => false) (fuel := 9) ?_
  refine ⟨unsigned_ok hx, unsigned_ok hx, rfl, ?_⟩
  branch 1
  run 7
  refine ⟨unsigned_ok hx, rfl, field_ok (unsigned_ok hx),
    field_ok (unsigned_ok hx), ?_⟩
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (move_field hm.2.1 hx rfl rfl rfl)
    (writePlaceDestV2_immediate_ok (unsigned_ok hx) rfl rfl)) ?_
  have hy : x.toNat < intWidthModulus .i64 := Nat.lt_trans hx (by decide)
  run 1
  refine ⟨?_, ?_⟩
  · exact widened _ hx
  refine ⟨unsigned_ok hy, ?_⟩
  run 1
  refine ⟨spill_freed hm.2.1 _ _, ?_⟩
  run 1
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (Anneal.Stdlib.stdlib_evalRvalueV2_aggregateOption_some_ok rfl rfl rfl
      (unsigned_ok hy))
    (writePlaceDestV2_immediate_ok
      (val := .optionVal (some (unsigned .i64 x))) (unsigned_ok hy) rfl rfl)) ?_
  run_to_return 2
  refine ⟨unsigned_ok hy, ?_⟩
  finish_frame h from spill_restored hm _ _

theorem map_ok : Establishes program 2 body_2 Spec.map := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have hm := restored_entry hq.1
  let ⟨v, hQ, hC⟩ := checkArgsMatchV2_singleton_inv hq.2.1
  unfold Spec.map
  rw [hQ]
  let ⟨o, hv, ho⟩ := option_inv hC
  subst hv
  cases o with
  | none =>
    refine ⟨_, rfl, returns fun h => ?_⟩
    run 10
    repeat (refine ⟨rfl, ?_⟩)
    refine runsV2_step rfl ?_
    run_to_return 2
    repeat (refine ⟨rfl, ?_⟩)
    finish_frame h from hm
  | some v =>
    let ⟨x, hv, hx⟩ := unsigned_inv
      (show checkValV2 v (.int .i32 false) = true from ho)
    subst hv
    exact ⟨_, rfl, map_some hm hx⟩

/-! ## `Result::unwrap` -/

/-- A value of `Result<t, e>`. -/
theorem result_inv {v : Val} {l : AdtEnumLayout} {s s' : StructLayout}
    {t e : MirTy}
    (h : checkValV2 v (.adtEnum l [.struct_ s [t], .struct_ s' [e]]) = true) :
    (∃ x, v = .adtVal 0 (.tuple [x]) ∧ checkValV2 x t = true) ∨
      ∃ x, v = .adtVal 1 (.tuple [x]) ∧ checkValV2 x e = true := by
  have one : ∀ {p : Val} {s : StructLayout} {t : MirTy},
      checkValV2 p (.struct_ s [t]) = true →
        ∃ x, p = .tuple [x] ∧ checkValV2 x t = true := by
    intro p s t h
    let ⟨vs, hp, hs⟩ := checkValV2_struct_iff.mp h
    let ⟨x, xs, hv, hx, hn⟩ := checkValV2List_cons_iff.mp hs
    cases xs with
    | nil => exact ⟨x, hp.trans (congrArg _ hv), hx⟩
    | cons _ _ => cases hn
  let ⟨i, p, hv, hp⟩ := checkValV2_adtEnum_iff.mp h
  subst hv
  match i, hp with
  | 0, hp =>
    let ⟨x, hx, hc⟩ := one hp
    exact Or.inl ⟨x, congrArg _ hx, hc⟩
  | 1, hp =>
    let ⟨x, hx, hc⟩ := one hp
    exact Or.inr ⟨x, congrArg _ hx, hc⟩
  | _ + 2, hp => cases hp

/-- `unwrap` of an `Ok`. -/
theorem unwrap_ok {cm : CallerMemory} {m : MemoryState} (hm : Restored cm m)
    {x : BitVec 128} (hx : x.toNat < intWidthModulus .i32)
    (hv : checkValV2 (.adtVal 0 (.tuple [unsigned .i32 x])) ty_6 = true) :
    RunsV2 (entryProgForBody program 4)
      (fun o => o = .returned ⟨unsigned .i32 x, cm⟩)
      (enter root 4 body_4 cm m [.adtVal 0 (.tuple [unsigned .i32 x])]) := by
  refine returns fun h => segment_sound (stop := fun _ => false) (fuel := 8) ?_
  refine ⟨hv, hv, ?_⟩
  branch 0
  run_to_return 4
  refine ⟨unsigned_ok hx, unsigned_ok hx, ?_⟩
  finish_frame h from hm

/-- The caller does not see the message of a panic. -/
theorem message_gone {cm : CallerMemory} {m m' : MemoryState}
    {ys : List Allocation} {bytes : List RodataByte} {align n : Nat}
    {exp : List (AllocId × Mutability)}
    (hm : Restored cm m) (hn : m.nextAllocId ≤ n)
    (he : m'.allocations =
      (messageMemoryV2 ⟨n, m.allocations ++ ys, exp⟩ bytes align).allocations) :
    extractCallerMemory cm m' = cm := by
  let ⟨xs, hx, _⟩ := hm.2.2
  cases cm with
  | mk allocs =>
    have hf : ∀ a, a ∈ allocs →
        findAllocation a.allocId m'.allocations = some a := by
      intro a ha
      have hlt : a.allocId < n := Nat.lt_of_lt_of_le
        (hm.2.1 a (by rw [hx]; exact List.mem_append_left _ ha)) hn
      rw [he]
      unfold messageMemoryV2
      dsimp only
      rw [findAllocation_cons_ne (Nat.ne_of_gt hlt), hx, List.append_assoc]
      exact findAllocation_append_left
        (findAllocation_in_allocIdsValid [] allocs [] (fun _ h => by cases h)
          (fun _ h => by cases h) hm.1 a ha)
    unfold extractCallerMemory
    rw [extractCallerAllocations_of_found _ allocs hf]

/-- A panic with a constant message, after a run that only added
allocations. -/
theorem panics {p : Program} {body : Body} {bb : BasicBlock} {f : FrameState}
    {callers : List FrameState} {cm : CallerMemory} {m : MemoryState}
    {bytes : List RodataByte} {align len : Nat} {dst : Place}
    {slot : LocalSlot} {ys : List Allocation} {n : Nat}
    {exp : List (AllocId × Mutability)}
    (hm : Restored cm m) (hn : m.nextAllocId ≤ n)
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall .panicAbort
      [.constant ⟨.ref .shared .str, .rodataRef bytes align 0 (some len)⟩]
      dst none .unreachable)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some .never)
    (hSlot : Trusted.MirSemantics.getElem? f.locals dst.localId = some slot)
    (hNotDead : (match slot with
      | .immediate _ | .indirect _ => true
      | .dead | .partialTuple _ | .movedEnumDiscr _ => false) = true)
    (hLocal : p.hasLocalPanicHandler = false)
    (hPs : p.panicStrategy = .abort)
    (hMessage : ∃ typedArgs : List (MirTy × Val),
      evalArgOperandsV2 body.locals f.locals ⟨n, m.allocations ++ ys, exp⟩
        [.constant ⟨.ref .shared .str, .rodataRef bytes align 0 (some len)⟩] =
        .ok (typedArgs, f.locals,
          messageMemoryV2 ⟨n, m.allocations ++ ys, exp⟩ bytes align) ∧
      validatePanicAbortArgs
        (messageMemoryV2 ⟨n, m.allocations ++ ys, exp⟩ bytes align) typedArgs =
        .ok ()) :
    RunsV2 p (fun o => o = .aborted cm)
      (stackStateV2 (f :: callers) cm ⟨n, m.allocations ++ ys, exp⟩) := by
  let ⟨_, hArgs, hVal⟩ := hMessage
  refine runsV2_done (out := .aborted cm) ?_ rfl
  rw [evalStepV2_coreCall_panicAbort_ok hBody hBB hStmt hLen hTerm hEmp hDstTy
    hSlot hNotDead hArgs hVal hLocal hPs rfl, message_gone hm hn rfl]

/-- `unwrap` of an `Err`. -/
theorem unwrap_err {cm : CallerMemory} {m : MemoryState} (hm : Restored cm m)
    {x : BitVec 128} (hx : x.toNat < intWidthModulus .i8)
    (hv : checkValV2 (.adtVal 1 (.tuple [unsigned .i8 x])) ty_6 = true) :
    RunsV2 (entryProgForBody program 4)
      (fun o => o = .aborted cm)
      (enter root 4 body_4 cm m [.adtVal 1 (.tuple [unsigned .i8 x])]) := by
  refine segment_sound (stop := fun _ => false) (fuel := 8) ?_
  refine ⟨hv, hv, ?_⟩
  branch 1
  run 6
  refine ⟨unsigned_ok hx, ⟨hm.2.1, readable_int (unsigned_ok hx)⟩, rfl, ?_⟩
  exact panics hm (Nat.le_succ _) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (panicMessage_ok rfl rfl rfl rfl rfl rfl)

theorem unwrap_all : Establishes program 4 body_4 Spec.value := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have hm := restored_entry hq.1
  let ⟨v, hQ, hC⟩ := checkArgsMatchV2_singleton_inv hq.2.1
  unfold Spec.value
  rw [hQ]
  cases result_inv hC with
  | inl h =>
    let ⟨v, he, hv⟩ := h
    subst he
    let ⟨x, he, hx⟩ := unsigned_inv hv
    subst he
    exact ⟨_, rfl, unwrap_ok hm hx hC⟩
  | inr h =>
    let ⟨v, he, hv⟩ := h
    subst he
    let ⟨x, he, hx⟩ := unsigned_inv hv
    subst he
    exact ⟨_, rfl, unwrap_err hm hx hC⟩

/-! ## `Result::expect` -/

/-- The bytes of `"a value"`. -/
abbrev valueText : List RodataByte :=
  [.init 97, .init 32, .init 118, .init 97, .init 108, .init 117, .init 101]

/-- The memory with the message of `expect`. -/
noncomputable abbrev withText (m : MemoryState) : MemoryState :=
  messageMemoryV2 m valueText 0

/-- The reference to the message. -/
noncomputable abbrev text (m : MemoryState) : Val :=
  .slicePtr (constantStrPtr m.nextAllocId 0) (UInt64.ofNat 7)

/-- The reference is valid in any memory that still has the message. -/
theorem text_valid {m m' : MemoryState}
    (h : findAllocation m.nextAllocId m'.allocations =
      findAllocation m.nextAllocId (withText m).allocations) :
    refValidInMem m' .shared .str (text m) = .ok () ∧
      strSliceUtf8InMem m' (constantStrPtr m.nextAllocId 0) (UInt64.ofNat 7) =
        true :=
  constantStr_valid (h.trans (find_messageMemoryV2 m _ _)) rfl rfl rfl rfl

/-- Two checks that pass. -/
theorem both_ok {α : Type} {a b : Bool} {x y z : α} (ha : a = false)
    (hb : b = true) :
    (if a = true then x else if (!b) = true then y else z) = z := by
  rw [ha, hb]
  rfl

/-- The evaluation of the message as a constant. -/
theorem text_loaded {b : Body} {ls : List LocalSlot} {m : MemoryState} :
    evalRvalueV2 b.locals ls m (.ref .shared .str)
      (.useRetag (.constant ⟨.ref .shared .str, .rodataRef
        valueText 0 0 (some 7)⟩))
      b.vtables = .ok (text m, ls, withText m) := by
  have h := text_valid (m := m) (m' := withText m) rfl
  unfold evalRvalueV2
  dsimp only
  rw [evalOperandToSlotV2_constantStr rfl rfl h.1 h.2]
  dsimp only
  have hr : refsValidInMem (withText m) (.ref .shared .str) (text m) = true := by
    unfold refsValidInMem
    rw [h.1]
  exact both_ok rfl hr

/-- The same as a check of an operand. -/
theorem text_ok {m m' : MemoryState}
    (h : findAllocation m.nextAllocId m'.allocations =
      findAllocation m.nextAllocId (withText m).allocations) :
    refsValidInMem m' (.ref .shared .str) (text m) = true := by
  unfold refsValidInMem
  rw [(text_valid h).1]

/-- The caller does not see the message. -/
theorem text_gone {cm : CallerMemory} (hc : validCallerMemory cm = true)
    {ls : List LocalSlot} :
    extractReturnMemoryV2 cm (withText (entryMemoryWithCaller cm)) ls = cm := by
  refine (extractReturnMemoryV2_cons_shared rfl).trans ?_
  exact message_gone (ys := []) (bytes := valueText) (align := 0) (exp := [])
    (restored_entry hc) (Nat.le_refl _) (by rw [List.append_nil]; rfl)

/-- The memory after a borrow of a local without a size. -/
noncomputable abbrev withUnit (m : MemoryState) : MemoryState :=
  ⟨m.nextAllocId + 1,
    m.allocations ++ [⟨m.nextAllocId, 0, .mut, [], true⟩], m.exposedAllocs⟩

/-- The next allocation is new in the memory with the message, too. -/
theorem fresh_text {m : MemoryState} (hf : Fresh m) : Fresh (withText m) := by
  intro a h
  cases h with
  | head => exact Nat.lt_succ_self _
  | tail _ h => exact Nat.lt_succ_of_lt (hf a h)

theorem unit_borrowed {b : Body} {ls ls' : List LocalSlot} {m : MemoryState}
    {id : LocalId} (hf : Fresh m)
    (ht : Trusted.MirSemantics.getElem? b.locals id = some .unit)
    (hs : Trusted.MirSemantics.getElem? ls id = some (.immediate (some .unit)))
    (hs' : Trusted.MirSemantics.setElem? ls id (.indirect ⟨m.nextAllocId, 0⟩) =
      some ls') :
    evalRvalueV2 b.locals ls m (.ref .shared .unit) (.ref .shared ⟨id, []⟩)
      b.vtables =
      .ok (.ptr ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩, ls', withUnit m) := by
  have hfind : findAllocation m.nextAllocId (withUnit m).allocations =
      some ⟨m.nextAllocId, 0, .mut, [], true⟩ :=
    find_extend (l := ⟨0, 0⟩) (bytes := []) (live := true) hf
  have hp : promoteLocalToMemory b.locals ls m id =
      .ok (.unit, ⟨m.nextAllocId, 0⟩, ls', withUnit m) := by
    unfold promoteLocalToMemory
    rw [ht, hs]
    have hw : storeIndirectV2 (withUnit m) .unit ⟨m.nextAllocId, 0⟩ .unit =
        .ok (withUnit m) := by
      show writeBytes (withUnit m) ⟨m.nextAllocId, 0⟩ 0 [] = _
      unfold writeBytes
      rw [hfind]
      rfl
    show (match storeIndirectV2 (withUnit m) .unit ⟨m.nextAllocId, 0⟩ .unit with
      | .error k => Except.error k
      | .ok mem2 =>
        match Trusted.MirSemantics.setElem? ls id (.indirect ⟨m.nextAllocId, 0⟩) with
        | some locals1 => .ok (MirTy.unit, _, locals1, mem2)
        | none => .error .unsupported) = _
    rw [hw, hs']
  show evalRefRvalueV2 b.locals ls m (.ref .shared .unit) .shared ⟨id, []⟩
    b.vtables = _
  unfold evalRefRvalueV2
  dsimp only
  rw [hp]
  have hr : refValidInMem (withUnit m) .shared .unit
      (.ptr ⟨some m.nextAllocId, UInt64.ofNat 0, .isize⟩) = .ok () := by
    unfold refValidInMem
    dsimp only
    rw [hfind]
    rfl
  dsimp only
  rw [hr]
  rfl

/-- Moving a value out of a local. -/
theorem moved {b : Body} {ls ls' : List LocalSlot} {m : MemoryState} {v : Val}
    {id : LocalId}
    (ht : Trusted.MirSemantics.getElem? b.locals id = some (.ref .shared .str))
    (hs : Trusted.MirSemantics.getElem? ls id = some (.immediate (some v)))
    (hs' : Trusted.MirSemantics.setElem? ls id (.immediate none) = some ls') :
    evalArgOperandsV2 b.locals ls m [.move ⟨id, []⟩] =
      .ok ([(.ref .shared .str, v)], ls', m) := by
  unfold evalArgOperandsV2
  rw [evalOperandToSlotV2_move_local_immediate_none ht hs rfl hs' rfl]
  rfl

/-- The panic of `expect`, after it made the message `text` and borrowed the
unit value. -/
theorem panics_later {p : Program} {body : Body} {bb : BasicBlock}
    {f : FrameState} {callers : List FrameState} {cm : CallerMemory}
    (hc : validCallerMemory cm = true) {dst : Place} {slot : LocalSlot}
    {id : LocalId} {ls : List LocalSlot}
    (hBody : activeFrameBody p f = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
      some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx = none)
    (hLen : Nat.beq f.stmtIdx bb.statements.length = true)
    (hTerm : bb.terminator =
      .coreCall .panicAbort [.move ⟨id, []⟩] dst none .unreachable)
    (hEmp : dst.projection.isEmpty = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dst.localId =
      some .never)
    (hSlot : Trusted.MirSemantics.getElem? f.locals dst.localId = some slot)
    (hNotDead : (match slot with
      | .immediate _ | .indirect _ => true
      | .dead | .partialTuple _ | .movedEnumDiscr _ => false) = true)
    (hTy : Trusted.MirSemantics.getElem? body.locals id =
      some (.ref .shared .str))
    (hText : Trusted.MirSemantics.getElem? f.locals id =
      some (.immediate (some (text (entryMemoryWithCaller cm)))))
    (hSet : Trusted.MirSemantics.setElem? f.locals id (.immediate none) =
      some ls)
    (hLocal : p.hasLocalPanicHandler = false)
    (hPs : p.panicStrategy = .abort) :
    RunsV2 p (fun o => o = .aborted cm)
      (stackStateV2 (f :: callers) cm
        (withUnit (withText (entryMemoryWithCaller cm)))) := by
  have hfind : findAllocation (entryMemoryWithCaller cm).nextAllocId
      (withUnit (withText (entryMemoryWithCaller cm))).allocations =
      findAllocation (entryMemoryWithCaller cm).nextAllocId
        (withText (entryMemoryWithCaller cm)).allocations := by
    have h := find_messageMemoryV2 (entryMemoryWithCaller cm)
      valueText 0
    exact (findAllocation_append_left h).trans h.symm
  let ⟨hr, hstr⟩ := text_valid hfind
  have hgone : extractCallerMemory cm
      (withUnit (withText (entryMemoryWithCaller cm))) = cm := by
    exact message_gone (ys := [_]) (bytes := valueText) (align := 0) (exp := [])
      (restored_entry hc) (Nat.le_refl _) rfl
  exact runsV2_done ((evalStepV2_coreCall_panicAbort_ok hBody hBB hStmt hLen hTerm
    hEmp hDstTy hSlot hNotDead (moved hTy hText hSet)
    (validatePanicAbortArgs_ok hr hstr) hLocal hPs rfl).trans
    (congrArg (fun c : CallerMemory =>
      (StepResult.done (TerminalOut.aborted c) : StepResult State TerminalOut))
      hgone)) rfl

/-- Run `expect` until it reads the variant of its argument. -/
local macro "start " hv:term : tactic =>
  `(tactic|
    (refine segment_sound (stop := fun _ => false) (fuel := 4) ?_
     refine ⟨$hv, ?_⟩
     refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl text_loaded
       (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
     refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
       (evalRvalueV2_ref_deref_ok rfl rfl rfl (text_valid rfl).1)
       (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
     refine segment_sound (stop := fun _ => false) (fuel := 6) ?_
     refine ⟨$hv, ?_⟩
     refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
       (evalRvalueV2_useRetag_move_immediate_none rfl rfl rfl (text_ok rfl) rfl)
       (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
     refine runsV2_step rfl ?_))

/-- `expect` of an `Ok`. -/
theorem expect_ok {cm : CallerMemory} (hc : validCallerMemory cm = true)
    {x : BitVec 128} (hx : x.toNat < intWidthModulus .i32)
    (hv : checkValV2 (.adtVal 0 (.tuple [unsigned .i32 x])) ty_3 = true) :
    RunsV2 (entryProgForBody program 3)
      (fun o => o = .returned ⟨unsigned .i32 x, cm⟩)
      (enter root 3 body_3 cm (entryMemoryWithCaller cm)
        [.adtVal 0 (.tuple [unsigned .i32 x])]) := by
  start hv
  branch 0
  run 12
  refine ⟨unsigned_ok hx, unsigned_ok hx, ?_⟩
  refine runsV2_done (out := .returned ⟨unsigned .i32 x, cm⟩) ?_ rfl
  exact (evalStepV2_return_ok rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by unfold refsValidInMem; rfl) rfl).trans
      (congrArg (fun c : CallerMemory =>
        (StepResult.done (TerminalOut.returned ⟨unsigned .i32 x, c⟩) :
          StepResult State TerminalOut)) (text_gone hc))

/-- A value of type `()`. -/
theorem unit_inv {v : Val} (h : checkValV2 v .unit = true) : v = .unit := by
  cases v with
  | unit => rfl
  | boxPtr _ o => cases o <;> cases h
  | optionVal o => cases o <;> cases h
  | _ => cases h

/-- `expect` of an `Err`. -/
theorem expect_err {cm : CallerMemory} (hc : validCallerMemory cm = true)
    (hv : checkValV2 (.adtVal 1 (.tuple [.unit])) ty_3 = true) :
    RunsV2 (entryProgForBody program 3)
      (fun o => o = .aborted cm)
      (enter root 3 body_3 cm (entryMemoryWithCaller cm)
        [.adtVal 1 (.tuple [.unit])]) := by
  start hv
  branch 1
  run 4
  refine ⟨rfl, ?_⟩
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (unit_borrowed (fresh_text (fresh_entry cm)) rfl rfl rfl)
    (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
  refine runsV2_step rfl ?_
  exact panics_later hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem expect_all : Establishes program 3 body_3 Spec.value := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  let ⟨v, hQ, hC⟩ := checkArgsMatchV2_singleton_inv hq.2.1
  unfold Spec.value
  rw [hQ]
  cases result_inv hC with
  | inl h =>
    let ⟨v, he, hv⟩ := h
    subst he
    let ⟨x, he, hx⟩ := unsigned_inv hv
    subst he
    exact ⟨_, rfl, expect_ok hq.1 hx hC⟩
  | inr h =>
    let ⟨v, he, hv⟩ := h
    subst he
    have he : v = .unit := unit_inv hv
    subst he
    exact ⟨_, rfl, expect_err hq.1 hC⟩

/-! ## An `Option<Vec<u8>>` behind a reference -/

abbrev bytes : MirTy := .vec (.int .i8 false)

/-- A reference to an `Option<Vec<u8>>` and the option in memory. -/
structure OptionAt (m : MemoryState) (p : PtrVal) (o : Option Val) : Prop where
  place : ∃ id a, p.allocId = some id ∧
    AccV2 m false id p.offsetBytes.toNat 24 3 a ∧
    decodeValV2 profileV2TargetEndian (.option bytes)
      ((a.bytes.drop p.offsetBytes.toNat).take 24) = .ok (some (.optionVal o)) ∧
    recOwnedValidFromV2 m false [id] (.option bytes) (.optionVal o) = .ok ()

/-- A valid reference to an `Option<Vec<u8>>`. -/
theorem option_at {m : MemoryState} {p : PtrVal}
    (h : refValidInMem m .shared (.option bytes) (.ptr p) = .ok ()) :
    ∃ o, OptionAt m p o := by
  have hR := h
  rw [refValidInMem_ptr_eq m .shared _ p rfl rfl] at hR
  unfold refPtrBody at hR
  rw [iteF _ (show isCursorOption (.option bytes) = false from rfl),
    iteF _ (show isKeyEnumReceiverV2 (.option bytes) = false from rfl),
    iteF _ (show unsupportedSizedRefV2 (.option bytes) = false from rfl)] at hR
  rw [show layoutOfTyV2 (.option bytes) = some ⟨24, 3⟩ from rfl] at hR
  dsimp only at hR
  cases hP : p.allocId with
  | none =>
    rw [hP] at hR
    dsimp only at hR
    rw [show Nat.blt 0 24 = true from rfl, Bool.or_true] at hR
    cases hR
  | some id =>
    rw [hP] at hR
    dsimp only at hR
    cases hF : findAllocation id m.allocations with
    | none => rw [hF] at hR; cases hR
    | some a =>
      rw [hF] at hR
      dsimp only at hR
      let ⟨hG, hR⟩ := of_err_ite hR
      let ⟨_, hR⟩ := of_err_ite hR
      rw [iteF (tyContainsUnsafeCellOrAtomic (.option bytes)) rfl] at hR
      let ⟨hG, hAl⟩ := or_false_of hG
      let ⟨hLv, hBd⟩ := or_false_of hG
      have hAcc : AccV2 m false id p.offsetBytes.toNat 24 3 a :=
        ⟨hF, not_false_true hLv, fun hM => (by cases hM),
          Nat.le_of_ble_eq_true (not_false_true hBd), not_false_true hAl⟩
      cases hD : decodeValV2 profileV2TargetEndian (.option bytes)
          ((a.bytes.drop p.offsetBytes.toNat).take 24) with
      | error k => rw [hD] at hR; cases hR
      | ok v =>
        cases v with
        | none => rw [hD] at hR; cases hR
        | some v =>
          rw [hD] at hR
          dsimp only at hR
          rw [iteF (isByteViewV2 (.option bytes)) rfl] at hR
          have hO : recOwnedValidFromV2 m false [id] (.option bytes) v = .ok () := by
            cases hK : keyBufferLoansV2 m (.option bytes) v with
            | error k => rw [hK] at hR; cases hR
            | ok _ => rw [hK] at hR; exact hR
          cases v with
          | optionVal o => exact ⟨o, ⟨id, a, hP, hAcc, hD, hO⟩⟩
          | _ =>
            let ⟨_, hW⟩ := walk_of_valid hO
            cases hW

/-- The value of the option. -/
theorem OptionAt.load {m : MemoryState} {p : PtrVal} {o : Option Val}
    (h : OptionAt m p o) :
    ∃ id, p.allocId = some id ∧
      loadIndirectV2 m (.option bytes) ⟨id, p.offsetBytes.toNat⟩ =
        .ok (some (.optionVal o)) := by
  let ⟨id, a, hp, ha, hd, _⟩ := h
  refine ⟨id, hp, ?_⟩
  unfold loadIndirectV2
  rw [show layoutOfTyV2 (.option bytes) = some ⟨24, 3⟩ from rfl]
  dsimp only
  rw [ha.read]
  exact hd

/-- The specification sees the same option. -/
theorem OptionAt.model {m : MemoryState} {p : PtrVal} {o : Option Val}
    (hv : refValidInMem m .shared (.option bytes) (.ptr p) = .ok ())
    (h : OptionAt m p o) :
    loadOptionRefV2 m .shared bytes p = .ok o := by
  let ⟨id, hp, hl⟩ := h.load
  unfold loadOptionRefV2
  dsimp only
  rw [iteF (!(isSizedNoRefV2Ty bytes && isOptionPayloadSupportedV2 bytes) &&
    !MirTy.beq bytes (.vec (.int .i8 false)) && !isPendingInsert bytes) rfl]
  rw [hv, hp]
  dsimp only
  rw [hl]

/-- The discriminant of an option. -/
def variant : Option Val → Nat
  | none => 0
  | some _ => 1

/-- The discriminant of the option that a local refers to. -/
theorem OptionAt.discriminant {b : Body} {ls : List LocalSlot} {m : MemoryState}
    {id : LocalId} {p : PtrVal} {o : Option Val} (h : OptionAt m p o)
    (ht : Trusted.MirSemantics.getElem? b.locals id =
      some (.ref .shared (.option bytes)))
    (hs : Trusted.MirSemantics.getElem? ls id =
      some (.immediate (some (.ptr p)))) :
    evalRvalueV2 b.locals ls m (.int .isize true)
      (.discriminant ⟨id, [.deref]⟩) b.vtables =
      .ok (.scalar ⟨.isize, true,
        BitVec.ofNat 128 (variant o)⟩, ls, m) := by
  let ⟨aid, hp, hl⟩ := h.load
  have hr : readPlaceV2 b.locals ls m false ⟨id, [.deref]⟩ =
      .ok (.option bytes, some (.optionVal o), ls, m) := by
    unfold readPlaceV2
    dsimp only
    rw [ht, hs]
    dsimp only
    rw [ite_bool_false rfl, iteF (!([] : List ProjectionElem).isEmpty) rfl,
      iteF (isUnsizedTy (.option bytes)) rfl,
      show layoutOfTyV2 (.option bytes) = some ⟨24, 3⟩ from rfl]
    dsimp only
    rw [hp]
    dsimp only
    rw [hl]
  unfold evalRvalueV2
  dsimp only
  rw [iteT (![ProjectionElem.deref].isEmpty) rfl, hr]
  cases o <;> rfl

/-- The argument of a function of an `&Option<Vec<u8>>`. -/
theorem option_arg {q : Query}
    (hc : checkArgsMatchV2 q.args [.ref .shared (.option bytes)] = true)
    (hr : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [.ref .shared (.option bytes)] q.args = true) :
    ∃ p o, q.args = [.ptr p] ∧
      checkValV2 (.ptr p) (.ref .shared (.option bytes)) = true ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) .shared (.option bytes)
        (.ptr p) = .ok () ∧
      OptionAt (entryMemoryWithCaller q.callerMem) p o ∧
      Spec.option q = some o := by
  let ⟨v, hQ, hC⟩ := checkArgsMatchV2_singleton_inv hc
  rw [hQ] at hr
  have hR := Anneal.VecOpsV2.refValid_of_refsValid
    (Anneal.InitLemmas.bool_and_left hr)
  let ⟨p, hp, _⟩ := (checkValV2_ref_sized_iff rfl rfl).mp hC
  subst hp
  let ⟨o, ho⟩ := option_at hR
  refine ⟨p, o, hQ, hC, hR, ho, ?_⟩
  unfold Spec.option
  rw [hQ]
  dsimp only
  rw [ho.model hR]

theorem is_none_ok : Establishes program 0 body_0 Spec.isNone := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have hm := restored_entry hq.1
  let ⟨p, o, hQ, hC, hR, ho, hs⟩ := option_arg hq.2.1 hq.2.2.1
  have hv : refsValidInMem (entryMemoryWithCaller q.callerMem)
      (.ref .shared (.option bytes)) (.ptr p) = true := by
    unfold refsValidInMem
    rw [hR]
  refine ⟨.returned ⟨.bool o.isNone, q.callerMem⟩, by
    unfold Spec.isNone; rw [hs]; rfl, ?_⟩
  rw [hQ]
  refine returns fun h => ?_
  run 1
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  run 2
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_useRetag_move_immediate_none rfl rfl rfl hv rfl)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step rfl ?_
  run 2
  cases o with
  | none =>
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (v := .scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
      (ho.discriminant rfl rfl) (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (v := .bool false) rfl rfl) ?_
    run_to_return 0
    repeat (refine ⟨rfl, ?_⟩)
    finish_frame h from hm
  | some _ =>
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (v := .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
      (ho.discriminant rfl rfl) (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (v := .bool true) rfl rfl) ?_
    run_to_return 0
    repeat (refine ⟨rfl, ?_⟩)
    finish_frame h from hm

/-! ## An `Option<&Vec<u8>>` in a local -/

/-- The vector in an option that is `Some`, at the same place. -/
theorem OptionAt.vec {m : MemoryState} {p : PtrVal} {v : Val}
    (h : OptionAt m p (some v)) :
    ∃ vm id a, VecAtV2 m false .i8 false p vm id a := by
  let ⟨id, a, hp, ha, hd, ho⟩ := h
  let ⟨_, hW⟩ := walk_of_valid ho
  have hdv : decodeValV2 profileV2TargetEndian bytes
      ((a.bytes.drop p.offsetBytes.toNat).take 24) = .ok (some v) := by
    generalize (a.bytes.drop p.offsetBytes.toNat).take 24 = bs at hd
    change (if !Nat.beq bs.length 24 then Except.error FaultKind.unsupported
      else match initBytes? (vecWordV2 bs vecCapOffsetV2) with
        | none => .ok none
        | some raw =>
          if Nat.beq (decodeUInt profileV2TargetEndian raw) vecNoneNicheV2 then
            .ok (some (Val.optionVal none))
          else
            match decodeValV2 profileV2TargetEndian bytes bs with
            | .ok (some v) => .ok (some (Val.optionVal (some v)))
            | .ok none => .ok none
            | .error k => .error k) = _ at hd
    let ⟨_, hd⟩ := of_err_ite hd
    cases hi : initBytes? (vecWordV2 bs vecCapOffsetV2) with
    | none => rw [hi] at hd; cases hd
    | some raw =>
      rw [hi] at hd
      dsimp only at hd
      cases hn : Nat.beq (decodeUInt profileV2TargetEndian raw) vecNoneNicheV2 with
      | true => rw [hn, iteT true rfl] at hd; cases hd
      | false =>
        rw [hn, iteF false rfl] at hd
        cases hv : decodeValV2 profileV2TargetEndian bytes bs with
        | error k => rw [hv] at hd; cases hd
        | ok o =>
          cases o with
          | none => rw [hv] at hd; cases hd
          | some _ => rw [hv] at hd; cases hd; rfl
  change recOwnedWalkV2 m false _ none [id] bytes v = _ at hW
  cases v with
  | vec bp c l =>
    let ⟨hc, hb, hn, _⟩ := vecWalk_inv hW
    refine ⟨⟨.int .i8 false, bp, c, l⟩, id, a, hp, ha, rfl, ?_, hc, hb, ?_⟩
    · unfold loadIndirectV2
      rw [show layoutOfTyV2 (.vec (.int .i8 false)) = some ⟨24, 3⟩ from rfl]
      dsimp only
      rw [ha.read]
      exact hdv
    · intro he
      have := hn id he
      rw [contains_self] at this
      cases this
  | _ => cases hW

/-- `&Vec<u8>` -/
abbrev vecRef : MirTy := .ref .shared bytes

/-- An `Option<&Vec<u8>>` in memory. -/
theorem ref_bytes {p : PtrVal} {id : AllocId} (hp : p.allocId = some id)
    (hw : p.width = .isize) :
    RoundTrip (.option vecRef) (.optionVal (some (.ptr p))) ⟨8, 3⟩ := by
  have hc : checkValV2 (.ptr p) vecRef = true := by
    change (!(MirTy.beq bytes .fmtFormatter && Mutability.beq .shared .shared) &&
      !isUnsizedTy bytes && IntWidth.beq p.width .isize) = true
    rw [hw]
    rfl
  let raw := encodeUInt profileV2TargetEndian 8 p.offsetBytes.toNat
  have hr : encodeValV2 profileV2TargetEndian vecRef (.ptr p) =
      .ok (raw.map fun b => AllocByte.init b (some id)) := by
    change (if !checkValV2 (.ptr p) vecRef then
      Except.error FaultKind.unsupported
      else if isUnsizedTy bytes then _ else Except.ok _) = _
    rw [iteF (!checkValV2 (.ptr p) vecRef) (by rw [hc]; rfl)]
    change (if isUnsizedTy bytes then _ else Except.ok _) = _
    rw [iteF (isUnsizedTy bytes) rfl, hp]
  let ⟨bs, he, hl, hd⟩ := decodeValV2_encodeValV2_ptr (isRef := true)
    (mutab := .shared) (pt := bytes) rfl hw
  have hb : raw.map (fun b => AllocByte.init b (some id)) = bs :=
    Except.ok.inj (hr.symm.trans he)
  refine ⟨rfl, rfl, bs, ?_, hl, ?_⟩
  · change (if !checkValV2 (.optionVal (some (.ptr p))) (.option vecRef) then
      Except.error FaultKind.unsupported
      else if p.allocId.isNone && Nat.beq p.offsetBytes.toNat 0 then
        Except.error FaultKind.unsupported
      else encodeValV2 profileV2TargetEndian vecRef (.ptr p)) = _
    rw [iteF (!checkValV2 (.optionVal (some (.ptr p))) (.option vecRef))
      (by change (!checkValV2 (.ptr p) vecRef) = false; rw [hc]; rfl)]
    change (if p.allocId.isNone && Nat.beq p.offsetBytes.toNat 0 then
      Except.error FaultKind.unsupported
      else encodeValV2 profileV2TargetEndian vecRef (.ptr p)) = _
    rw [hp]
    exact he
  · have hz : isAllZeroNoProv (bs.take 8) = false := by
      have first : ∀ r : List UInt8,
          (r.map fun b => AllocByte.init b (some id)).length = 8 →
          isAllZeroNoProv
            ((r.map fun b => AllocByte.init b (some id)).take 8) = false
        | [], h => by cases h
        | _ :: _, _ => rfl
      rw [← hb]
      exact first raw (by rw [hb]; exact hl)
    have hd : decodePtrLikeV2 profileV2TargetEndian bytes bs =
        .ok (some (.ptr p)) := by
      exact hd
    change decodeOptionRefV2 profileV2TargetEndian vecRef bs = _
    unfold decodeOptionRefV2
    rw [show layoutOfOptionRefV2 vecRef = some ⟨8, 3⟩ from rfl]
    dsimp only
    rw [iteF (!Nat.beq bs.length 8) (by rw [hl]; rfl)]
    change (if isAllZeroNoProv (bs.take 8) = true then _ else _) = _
    rw [hz, iteF false rfl, hd]
    dsimp only
    rw [hp]
    rfl

/-- All bytes of a slot of eight bytes. -/
theorem take_eight {α : Type} {xs : List α} (h : xs.length = 8) :
    xs.take 8 = xs := by
  rw [← h]
  exact take_all xs

/-- The two forms of "the next allocation is new". -/
theorem freshV2 {m : MemoryState} (h : Fresh m) : FreshV2 m :=
  fun _ a ha => by
    rw [← findAllocation_allocId ha]
    exact h a (findAllocation_mem ha)

/-- A reference to an `Option<&Vec<u8>>` in a new stack slot is valid. -/
theorem ref_slot {m : MemoryState} {v : Option Val} (hf : Fresh m)
    (hr : RoundTrip (.option vecRef) (.optionVal v) ⟨8, 3⟩)
    (hd : storedRefValidV2 (refDataValidV2
      (spill m (.option vecRef) (.optionVal v) ⟨8, 3⟩)
      [m.nextAllocId] (.option vecRef) (.optionVal v)) = .ok ()) :
    loadOptionRefV2 (spill m (.option vecRef) (.optionVal v) ⟨8, 3⟩)
      .shared vecRef (pointer m) = .ok v ∧
    refValidInMem (spill m (.option vecRef) (.optionVal v) ⟨8, 3⟩)
      .shared (.option vecRef) (.ptr (pointer m)) = .ok () := by
  have hread : readBytes (spill m (.option vecRef) (.optionVal v) ⟨8, 3⟩)
      (address m) 8 3 = .ok (stored (.option vecRef) (.optionVal v)) :=
    read_slot hf rfl hr.bytes.2.1
  have load : loadIndirectV2 (spill m (.option vecRef) (.optionVal v) ⟨8, 3⟩)
      (.option vecRef) (address m) = .ok (some (.optionVal v)) := by
    unfold loadIndirectV2
    rw [hr.1]
    dsimp only
    rw [hread]
    exact hr.bytes.2.2
  have holder : loadRefHolderV2
      (spill m (.option vecRef) (.optionVal v) ⟨8, 3⟩)
      (Mutability.beq .shared .mut) (.option vecRef) (pointer m) =
      .ok (m.nextAllocId, .optionVal v) := by
    unfold loadRefHolderV2
    rw [hr.1]
    rw [show (pointer m).allocId = some m.nextAllocId from rfl]
    dsimp only
    rw [show findAllocation m.nextAllocId
        (spill m (.option vecRef) (.optionVal v) ⟨8, 3⟩).allocations =
      some (stackAlloc m ⟨8, 3⟩ (stored (.option vecRef)
        (.optionVal v)) true) from find_extend hf _ _ _]
    dsimp only
    rw [show (pointer m).offsetBytes.toNat = 0 from rfl,
      iteF (!(stackAlloc m ⟨8, 3⟩ (stored (.option vecRef)
          (.optionVal v)) true).live ||
        !isInBounds (stackAlloc m ⟨8, 3⟩ (stored (.option vecRef)
          (.optionVal v)) true) 0 8 ||
        !isAligned (stackAlloc m ⟨8, 3⟩ (stored (.option vecRef)
          (.optionVal v)) true) 0 3)
        (by rw [stack_bounds m ⟨8, 3⟩ _ hr.bytes.2.1, stack_aligned m ⟨8, 3⟩]; rfl),
      iteF (Mutability.beq .shared .mut && _) rfl]
    dsimp only [stackAlloc]
    rw [List.drop_zero, take_eight hr.bytes.2.1, hr.bytes.2.2]
  have hv : refValidInMem (spill m (.option vecRef) (.optionVal v)
      ⟨8, 3⟩) .shared (.option vecRef) (.ptr (pointer m)) = .ok () := by
    rw [refValidInMem_ptr_eq _ .shared _ _ rfl rfl]
    unfold refPtrBody
    rw [iteF (isCursorOption (.option vecRef)) rfl,
      iteF (isKeyEnumReceiverV2 (.option vecRef)) rfl,
      iteT (unsupportedSizedRefV2 (.option vecRef)) rfl]
    unfold refHolderValidV2
    rw [iteF (!(isRefHolderTyV2 (.option vecRef) ||
      isIteratorTyV2 (.option vecRef))) rfl]
    rw [holder]
    exact hd
  refine ⟨?_, hv⟩
  unfold loadOptionRefV2
  rw [iteT (!(isSizedNoRefV2Ty vecRef && isOptionPayloadSupportedV2 vecRef) &&
    !MirTy.beq vecRef (.vec (.int .i8 false)) && !isPendingInsert vecRef) rfl]
  unfold loadOptionOfRefV2
  dsimp only
  rw [iteF (!isRefHolderTyV2 (.option vecRef)) rfl, hv]
  rw [show (pointer m).allocId = some m.nextAllocId from rfl]
  dsimp only
  rw [show (⟨m.nextAllocId, (pointer m).offsetBytes.toNat⟩ : MemPlace) =
    address m from rfl, load]

/-- A reference to an `Option<&Vec<u8>>` that is `Some` in a new stack slot. -/
theorem ref_valid {m : MemoryState} {p : PtrVal} {vm : VecModel} {id : AllocId}
    {a : Allocation} (hf : Fresh m) (h : VecAtV2 m false .i8 false p vm id a)
    (hw : p.width = .isize) :
    loadOptionRefV2 (spill m (.option vecRef) (.optionVal (some (.ptr p))) ⟨8, 3⟩)
      .shared vecRef (pointer m) = .ok (some (.ptr p)) ∧
    refValidInMem (spill m (.option vecRef) (.optionVal (some (.ptr p))) ⟨8, 3⟩)
      .shared (.option vecRef) (.ptr (pointer m)) = .ok () := by
  have hfr : FramedV2 (fun _ => False) m
      (spill m (.option vecRef) (.optionVal (some (.ptr p))) ⟨8, 3⟩) :=
    fun _ _ hfind _ => findAllocation_append_left hfind
  have h' := h.framed hfr (fun h => h) (fun _ _ h => h)
  refine ref_slot hf (ref_bytes h.id hw) ?_
  change storedRefValidV2 (refDataValidV2 _ [m.nextAllocId] vecRef (.ptr p)) = _
  have hd : refDataValidV2
      (spill m (.option vecRef) (.optionVal (some (.ptr p))) ⟨8, 3⟩)
      [m.nextAllocId] vecRef (.ptr p) = .ok () := by
    unfold refDataValidV2
    rw [iteF (isRefPlaceTyV2 bytes) rfl]
    unfold ptrValidInMemFromV2
    rw [iteF (!isSupportedV2PointeeTy bytes && !isOwnedDataTyV2 bytes) rfl,
      show layoutOfTyV2 bytes = some ⟨24, 3⟩ from rfl, h'.id]
    dsimp only
    rw [h'.acc.find]
    dsimp only
    rw [iteF (!a.live || !isInBounds a p.offsetBytes.toNat 24 ||
        !isAligned a p.offsetBytes.toNat 3) (by
          rw [h'.acc.live, h'.acc.aligned]
          unfold isInBounds
          rw [ble_of_le h'.acc.bounds]
          rfl),
      iteF (Mutability.beq .shared .mut && _ && _) rfl,
      iteF (tyContainsUnsafeCellOrAtomic bytes) rfl, h'.decode]
    refine valid_of_walk (vecWalk_ok false h'.buf fun b hb => ?_)
    unfold allocIdListContains
    rw [natBeq_false (fun he => h.ne (by rw [hb, he])), Bool.false_or]
    refine contains_ne fun he => ?_
    let ⟨_, hfound⟩ := h.buf.found hb
    rw [he, find_none_of_fresh (freshV2 hf)] at hfound
    cases hfound
  rw [hd]
  rfl

/-- The same for `None`. -/
theorem none_valid {m : MemoryState} (hf : Fresh m) :
    loadOptionRefV2 (spill m (.option vecRef) (.optionVal none) ⟨8, 3⟩)
      .shared vecRef (pointer m) = .ok none ∧
    refValidInMem (spill m (.option vecRef) (.optionVal none) ⟨8, 3⟩)
      .shared (.option vecRef) (.ptr (pointer m)) = .ok () :=
  ref_slot hf ⟨rfl, rfl, _, rfl, rfl, rfl⟩ rfl

/-- The borrow of an `Option<&Vec<u8>>` in a local. -/
theorem spill_borrow {b : Body} {ls ls' : List LocalSlot} {m : MemoryState}
    {id : LocalId} {v : Option Val} (hf : Fresh m)
    (hr : RoundTrip (.option vecRef) (.optionVal v) ⟨8, 3⟩)
    (hv : refValidInMem (spill m (.option vecRef) (.optionVal v) ⟨8, 3⟩)
      .shared (.option vecRef) (.ptr (pointer m)) = .ok ())
    (ht : Trusted.MirSemantics.getElem? b.locals id = some (.option vecRef))
    (hs : Trusted.MirSemantics.getElem? ls id =
      some (.immediate (some (.optionVal v))))
    (hw : Trusted.MirSemantics.setElem? ls id (.indirect (address m)) = some ls') :
    evalRvalueV2 b.locals ls m (.ref .shared (.option vecRef))
      (.ref .shared ⟨id, []⟩) b.vtables =
      .ok (.ptr (pointer m), ls', spill m (.option vecRef) (.optionVal v) ⟨8, 3⟩) := by
  have hp : promoteLocalToMemory b.locals ls m id =
      .ok (.option vecRef, address m, ls',
        spill m (.option vecRef) (.optionVal v) ⟨8, 3⟩) := by
    unfold promoteLocalToMemory
    rw [ht, hs]
    dsimp only
    rw [hr.1]
    change (match storeIndirectV2 (allocateStack m ⟨8, 3⟩).1 (.option vecRef)
        (address m) (.optionVal v) with
      | .error k => Except.error k
      | .ok m' =>
        match Trusted.MirSemantics.setElem? ls id (.indirect (address m)) with
        | some ls'' => Except.ok (MirTy.option vecRef, address m, ls'', m')
        | none => Except.error FaultKind.unsupported) = _
    rw [store_fresh hf hr, hw]
  unfold evalRvalueV2 evalRefRvalueV2
  dsimp only
  rw [hp]
  dsimp only
  rw [iteF (!MirTy.beq (.ref .shared (.option vecRef))
    (.ref .shared (.option vecRef))) rfl]
  change (match refValidInMem _ .shared (.option vecRef) (.ptr (pointer m)) with
    | .error k => Except.error k
    | .ok () => .ok (Val.ptr (pointer m), ls', _)) = _
  rw [hv]

/-- The borrow of the vector in an option that is `Some`. -/
theorem OptionAt.borrow {m : MemoryState} {p : PtrVal} {v : Val}
    (h : OptionAt m p (some v)) :
    ∃ p' vm id a, VecAtV2 m false .i8 false p' vm id a ∧ p'.width = .isize ∧
      ∀ ls, Trusted.MirSemantics.getElem? ls 6 =
        some (.immediate (some (.ptr p))) →
      evalRvalueV2 body_1.locals ls m vecRef
        (.ref .shared ⟨6, [.deref, .downcast 1, .field 0 bytes]⟩) body_1.vtables =
        .ok (.ptr p', ls, m) := by
  let ⟨vm, id, a, hv⟩ := h.vec
  let ⟨aid, hp, hl⟩ := h.load
  have he : aid = id := Option.some.inj (hp.symm.trans hv.id)
  subst he
  have hv' : VecAtV2 m false .i8 false ⟨some aid, p.offsetBytes, .isize⟩ vm aid a :=
    ⟨rfl, hv.acc, hv.elem, hv.load, hv.capLt, hv.buf, hv.ne⟩
  refine ⟨⟨some aid, p.offsetBytes, .isize⟩, vm, aid, a, hv', rfl, fun ls hs => ?_⟩
  have hplace : projectMemoryPlaceV2 m aid p.offsetBytes.toNat (.option bytes) []
      [.downcast 1, .field 0 bytes] = .ok (bytes, p.offsetBytes.toNat) := by
    unfold projectMemoryPlaceV2
    change (match loadIndirectV2 m (.option bytes) ⟨aid, p.offsetBytes.toNat⟩ with
      | .error k => _
      | .ok (some (.optionVal (some _))) => _
      | .ok (some (.optionVal none)) | .ok none => _
      | .ok (some _) => _) = _
    rw [hl]
    rfl
  have haddr : placeAddrV2 body_1.locals ls m true 6
      [.deref, .downcast 1, .field 0 bytes] =
      .ok (bytes, .shared, ⟨some aid, p.offsetBytes, .isize⟩, ls, m) := by
    unfold placeAddrV2
    rw [hs, show Trusted.MirSemantics.getElem? body_1.locals 6 =
      some (.ref .shared (.option bytes)) from rfl]
    dsimp only
    rw [iteF (isUnsizedTy (.option bytes)) rfl,
      show layoutOfTyV2 (.option bytes) = some ⟨24, 3⟩ from rfl,
      show projectMemoryLayoutV2 (.option bytes) [.downcast 1, .field 0 bytes] =
        .error .unsupported from rfl]
    dsimp only
    rw [hp]
    dsimp only
    rw [hplace, hv.acc.find]
    dsimp only
    rw [iteF (!a.live || !isInBounds a p.offsetBytes.toNat 24 ||
        !isAligned a p.offsetBytes.toNat 3) (by
          rw [hv.acc.live, hv.acc.aligned]
          unfold isInBounds
          rw [ble_of_le hv.acc.bounds]
          rfl), uint64_ofNat_toNat]
  unfold evalRvalueV2
  dsimp only
  unfold evalRefRvalueV2
  dsimp only
  rw [show resolveIndexProjsV2 body_1.locals ls m
      [.deref, .downcast 1, .field 0 bytes] =
      .ok [.deref, .downcast 1, .field 0 bytes] from rfl]
  dsimp only
  rw [iteF (pathIsUnderAlignedV2 _ _) rfl, iteF false rfl,
    iteF (Mutability.beq .shared .mut && _) rfl, haddr]
  dsimp only
  rw [iteF (Mutability.beq .shared .shared && Mutability.beq .shared .mut) rfl,
    iteF (!MirTy.beq vecRef (.ref .shared bytes)) rfl,
    hv'.refValid (r := .shared)]

/-- What the function needs to know of the pointer `p'` to the vector in the
option at `p`. -/
structure Payload (m : MemoryState) (p p' : PtrVal) : Prop where
  value : checkValV2 (.ptr p') vecRef = true
  valid : refsValidInMem m (.option vecRef) (.optionVal (some (.ptr p'))) = true
  borrow : ∀ ls, Trusted.MirSemantics.getElem? ls 6 =
      some (.immediate (some (.ptr p))) →
    evalRvalueV2 body_1.locals ls m vecRef
      (.ref .shared ⟨6, [.deref, .downcast 1, .field 0 bytes]⟩) body_1.vtables =
      .ok (.ptr p', ls, m)
  bytes : RoundTrip (.option vecRef) (.optionVal (some (.ptr p'))) ⟨8, 3⟩
  load : loadOptionRefV2
    (spill m (.option vecRef) (.optionVal (some (.ptr p'))) ⟨8, 3⟩)
      .shared vecRef (pointer m) = .ok (some (.ptr p'))
  slot : refValidInMem
    (spill m (.option vecRef) (.optionVal (some (.ptr p'))) ⟨8, 3⟩)
      .shared (.option vecRef) (.ptr (pointer m)) = .ok ()

/-- The pointer to the vector in an option that is `Some`. -/
theorem OptionAt.payload {m : MemoryState} {p : PtrVal} {v : Val}
    (hf : Fresh m) (h : OptionAt m p (some v)) : ∃ p', Payload m p p' := by
  let ⟨p', _, _, _, hv, hw, hb⟩ := h.borrow
  refine ⟨p', (checkValV2_ref_sized_iff rfl rfl).mpr ⟨p', rfl, hw⟩, ?_, hb,
    ref_bytes hv.id hw, (ref_valid hf hv hw).1, (ref_valid hf hv hw).2⟩
  change refsValidInMem _ (.ref .shared _) (.ptr p') = true
  unfold refsValidInMem
  rw [hv.refValid (r := .shared)]

/-- `Option::is_some` of an `Option<&Vec<u8>>`. -/
theorem is_some_ref {m : MemoryState} {p : PtrVal} {v : Option Val}
    (h : loadOptionRefV2 m .shared vecRef p = .ok v) :
    execCoreCallOpWithMemOutcome m (.optionIsSome vecRef)
      [(.ref .shared (.option vecRef), .ptr p)] .bool = .ok (.bool v.isSome) m := by
  change CoreCallOutcome.ofExcept (if !MirTy.beq vecRef vecRef ||
      !MirTy.beq .bool .bool then
      .error .unsupported
    else
      match loadOptionRefV2 m .shared vecRef p with
      | .error k => .error k
      | .ok optV => .ok (.bool optV.isSome, m)) = _
  rw [iteF (!MirTy.beq vecRef vecRef || !MirTy.beq .bool .bool) rfl, h]
  rfl

theorem as_ref_ok : Establishes program 1 body_1 Spec.isSome := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have hm := restored_entry hq.1
  let ⟨p, o, hQ, hC, hR, ho, hs⟩ := option_arg hq.2.1 hq.2.2.1
  have hv : refsValidInMem (entryMemoryWithCaller q.callerMem)
      (.ref .shared (.option bytes)) (.ptr p) = true := by
    unfold refsValidInMem
    rw [hR]
  refine ⟨.returned ⟨.bool o.isSome, q.callerMem⟩, by
    unfold Spec.isSome; rw [hs]; rfl, ?_⟩
  rw [hQ]
  refine returns fun h => ?_
  run 3
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hR)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  run 3
  refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_useRetag_move_immediate_none rfl rfl rfl hv rfl)
    (writePlaceDestV2_immediate_ok hC rfl rfl)) ?_
  refine runsV2_step rfl ?_
  cases o with
  | none =>
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (v := .scalar ⟨.isize, true, BitVec.ofNat 128 0⟩)
      (ho.discriminant rfl rfl) (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step rfl ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (v := .optionVal none) rfl rfl) ?_
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_useRetag_move_immediate_none rfl rfl rfl rfl rfl)
      (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    run 4
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (spill_borrow hm.2.1 ⟨rfl, rfl, _, rfl, rfl, rfl⟩ (none_valid hm.2.1).2
        rfl rfl rfl) rfl) ?_
    refine runsV2_step rfl ?_
    refine runsV2_step (evalStepV2_coreCall_ok (callers := [])
      (typedArgs := [(.ref .shared (.option vecRef), .ptr (pointer _))])
      rfl rfl rfl rfl rfl rfl rfl rfl (is_some_ref (none_valid hm.2.1).1)
      rfl rfl rfl) ?_
    run_to_return 1
    refine ⟨spill_freed hm.2.1 _ _, ?_⟩
    finish_frame h from spill_restored hm _ _
  | some v =>
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (v := .scalar ⟨.isize, true, BitVec.ofNat 128 1⟩)
      (ho.discriminant rfl rfl) (writePlaceDestV2_immediate_ok rfl rfl rfl)) ?_
    refine runsV2_step rfl ?_
    run 1
    refine Exists.elim (ho.payload hm.2.1) fun p' hp => ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl (hp.borrow _ rfl)
      (writePlaceDestV2_immediate_ok hp.value rfl rfl)) ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (Anneal.Stdlib.stdlib_evalRvalueV2_aggregateOption_some_ok rfl rfl rfl hp.value)
      (writePlaceDestV2_immediate_ok (val := .optionVal (some (.ptr p'))) hp.value
        rfl rfl)) ?_
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_useRetag_move_immediate_none rfl rfl rfl hp.valid rfl)
      (writePlaceDestV2_immediate_ok hp.value rfl rfl)) ?_
    run 4
    refine runsV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (spill_borrow hm.2.1 hp.bytes hp.slot rfl rfl rfl) rfl) ?_
    refine runsV2_step rfl ?_
    refine runsV2_step (evalStepV2_coreCall_ok (callers := [])
      (typedArgs := [(.ref .shared (.option vecRef), .ptr (pointer _))])
      rfl rfl rfl rfl rfl rfl rfl rfl (is_some_ref hp.load) rfl rfl rfl) ?_
    run_to_return 1
    refine ⟨spill_freed hm.2.1 _ _, ?_⟩
    finish_frame h from spill_restored hm _ _

/-! ## The crate -/

/-- Every function of the crate behaves as `Spec.specs` says. -/
theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    match i with
    | 0 => injection h with he; subst he; exact is_none_ok.safe
    | 1 => injection h with he; subst he; exact as_ref_ok.safe
    | 2 => injection h with he; subst he; exact map_ok.safe
    | 3 => injection h with he; subst he; exact expect_all.safe
    | 4 => injection h with he; subst he; exact unwrap_all.safe
    | 5 => injection h with he; subst he; exact from_bool_ok.entry.safe
    | 6 => injection h with he; subst he; exact into_same_ok.entry.safe
    | 7 => injection h with he; subst he; exact convert_ok.entry.safe
    | _ + 8 => cases h
  · exact ⟨⟨body_0, rfl, rfl, fun q hv => (is_none_ok.2.2 q hv).2⟩,
      ⟨body_1, rfl, rfl, fun q hv => (as_ref_ok.2.2 q hv).2⟩,
      ⟨body_2, rfl, rfl, fun q hv => (map_ok.2.2 q hv).2⟩,
      ⟨body_3, rfl, rfl, fun q hv => (expect_all.2.2 q hv).2⟩,
      ⟨body_4, rfl, rfl, fun q hv => (unwrap_all.2.2 q hv).2⟩,
      ⟨body_5, rfl, rfl, fun q hv => (from_bool_ok.entry.2.2 q hv).2⟩,
      ⟨body_6, rfl, rfl, fun q hv => (into_same_ok.entry.2.2 q hv).2⟩,
      ⟨body_7, rfl, rfl, fun q hv => (convert_ok.entry.2.2 q hv).2⟩⟩

end Proof

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BranchNewSpec
import WriteRun

namespace BranchNew
open Trusted.MirAst Trusted.MirSemantics Spec PageInput Write Captured
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

def result (a : Args) := initial a.page a.kw a.num

noncomputable def atReturn (cm after : CallerMemory) (a : Args) :=
  stateV2 (frameV2 0 8 16
    ([slot (result a), slot a.page, slot a.num, slot a.kw, .dead, .dead,
      .dead, .dead, .dead, empty, slot (word a.n.toNat), empty] ++
      List.replicate 15 .dead)) cm (released cm after a)

private theorem finish {cm after : CallerMemory} {a : Args}
    (hv : valid (entryMemoryWithCaller cm) a.ptr a.n)
    (hk : checkValV2 a.kw widthTy = true)
    (hc : Same cm after) (validNow : valid (released cm after a) a.ptr a.n) :
    RunsV2 caller (fun o => o = .returned ⟨result a, after⟩)
      (atReturn cm after a) := by
  let m := released cm after a
  have stayed := refsStayInCallerMem_of_refValid hv
  have good := refsValidInMem_of_refValid validNow
  let ⟨rk, ak, sk⟩ := plain_width hk m
  refine runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl
    rfl rfl rfl rfl ?_ ?_ ?_ rfl rfl) ?_
  · unfold refsStayInCallerMem
    change ((refAllocIds mutTy a.page ++ (refAllocIds widthTy a.kw ++ [])).all
      _) = true
    rw [ak]
    cases a with
    | mk id _ _ _ _ _ _ => cases id <;> exact stayed
  · change (refsValidInMem m mutTy a.page &&
      (refsValidInMem m widthTy a.kw && true)) = true
    rw [rk]
    exact Bool.and_eq_true_iff.mpr ⟨good, rfl⟩
  · change spansPairwiseDisjoint (refAccessSpans mutTy a.page ++
      (refAccessSpans widthTy a.kw ++ [])) = true
    rw [sk]
    cases a with
    | mk id _ _ _ _ _ _ => cases id <;> rfl
  · rw [hc.finish (extra := stackAlloc (heap cm after) pairLayout
      (storage [a.lo, a.hi]) false) _ rfl rfl]

private theorem pack {cm : CallerMemory} {a : Args}
    (hv : valid (entryMemoryWithCaller cm) a.ptr a.n)
    (hk : checkValV2 a.kw widthTy = true) (hn : checkValV2 a.num sizeTy = true)
    (after : CallerMemory) (hc : Same cm after)
    (ref : valid (released cm after a) a.ptr a.n) :
    RunsV2 caller (fun o => o = .returned ⟨result a, after⟩)
      (copied cm after a) := by
  have checked : checkValV2List [a.page, a.kw, a.num, word 0]
      [mutTy, widthTy, sizeTy, sizeTy] = true :=
    Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
      ⟨hk, Bool.and_eq_true_iff.mpr ⟨hn, rfl⟩⟩⟩
  have typed : checkValV2 (result a) ty_2 = true :=
    checkValV2_struct_iff.mpr ⟨_, rfl, checked⟩
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm)
    (m := released cm after a) rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .mut) rfl rfl rfl ref rfl)
    rfl rfl) ?_
  apply segment_sound (stop := fun _ => false) (fuel := 8)
  exact ⟨hk, hn, checked, typed, finish hv hk hc ref⟩

def arguments (a : Args) := [a.page, a.num, a.kw]

theorem inputs {q : Query} (h : ValidEntryArgsV2 body_0 q) :
    ∃ a : Args, q.args = arguments a ∧
      valid (entryMemoryWithCaller q.callerMem) a.ptr a.n ∧
      a.count.toNat < intWidthModulus .isize ∧
      checkValV2 a.kw widthTy = true := by
  have args : checkArgsMatchV2 q.args [mutTy, sizeTy, widthTy] = true := h.2.1
  have refs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [mutTy, sizeTy, widthTy] q.args = true := h.2.2.1
  let ⟨v, _, ev, tv, xs⟩ := checkArgsMatchV2_cons_iff.mp args
  let ⟨c, kw, ec, tc, tk⟩ := checkArgsMatchV2_pair_inv xs
  let ⟨x, ex, small⟩ := unsigned_inv tc
  let ⟨p, n, hv, hp⟩ := checkValV2_slice_u8_inv tv
  cases p
  rename_i id off w
  change w = .isize at hp
  subst w v c
  rw [ev] at refs
  exact ⟨⟨id, off, n, x, kw, .unit, .unit⟩, by rw [ev, ec]; rfl,
    valid_arg (bool_and_left refs), small, tk⟩

private theorem positive {ts : List MirTy} {ls ls' : List LocalSlot}
    {m : MemoryState} {a b : Operand} {x : BitVec 128} {ok : Bool}
    {vt : List VTableDesc}
    (h : x.toNat < intWidthModulus .isize)
    (test : decide (0 < x.toNat) = ok)
    (left : evalPrimitiveOperandV2 ts ls m a =
      .ok (unsigned .isize x, ls', m))
    (right : evalPrimitiveOperandV2 ts ls' m b =
      .ok (unsigned .isize 0, ls', m)) :
    evalRvalueV2 ts ls m .bool (.binaryOp .gt a b) vt =
      .ok (.bool ok, ls', m) := by
  have eq := gt_unsigned (y := 0) h (by decide)
  rw [show (0 : BitVec 128).toNat = 0 from rfl, test] at eq
  dsimp only [evalRvalueV2]
  rw [left]
  dsimp only
  rw [right]
  dsimp only
  rw [eq]

noncomputable def entry (cm : CallerMemory) (a : Args) :=
  enter root 0 body_0 cm (entryMemoryWithCaller cm) (arguments a)

noncomputable def testState (cm : CallerMemory) (a : Args) (ok : Bool) :=
  stateV2 (frameV2 0 0 5 ([empty, slot a.page, slot a.num, slot a.kw,
    slot .unit, slot (.bool ok), empty, .dead, .dead, empty, empty, empty] ++
    List.replicate 15 .dead)) cm (entryMemoryWithCaller cm)

private theorem test_count {cm : CallerMemory} {a : Args} {ok : Bool}
    {post : TerminalOut → Prop} (h : a.count.toNat < intWidthModulus .isize)
    (test : decide (0 < a.count.toNat) = ok)
    (next : RunsV2 caller post (testState cm a ok)) :
    RunsV2 caller post (entry cm a) := by
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm)
    (m := entryMemoryWithCaller cm) rfl rfl rfl rfl rfl
    (writePlaceDestV2_immediate_ok (unsigned_ok h) rfl rfl) rfl) ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm)
    (m := entryMemoryWithCaller cm) rfl rfl rfl rfl
    (positive h test rfl rfl) rfl rfl) ?_
  exact next

private theorem vacant {cm : CallerMemory} {a : Args}
    (hc : validCallerMemory cm = true) :
    RunsV2 caller (fun out => out = .aborted cm) (testState cm a false) := by
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  exact runsV2_done (evalStepV2_coreCall_panicAbort_rodata_entry_ok hc
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem constructor : Establishes program 0 body_0 model := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  let ⟨a, args, hv, small, hk⟩ := inputs hq
  by_cases zero : a.count.toNat = 0
  · refine ⟨.aborted q.callerMem, ?_, ?_⟩
    · unfold model
      rw [args]
      dsimp only [arguments, Args.num, unsigned, Args.page]
      rw [ite_eq_left zero]
    · rw [args]
      exact test_count small (show decide (0 < a.count.toNat) = false
        by rw [zero]; rfl) (vacant hq.1)
  let ⟨out, eq, run⟩ := initialize_header (a := a) hq.1 hv small (result a)
    (pack hv hk (unsigned_ok small))
  refine ⟨out, ?_, ?_⟩
  · unfold model
    rw [args]
    dsimp only [arguments, Args.num, unsigned, Args.page]
    rw [ite_eq_right zero]
    exact eq
  rw [args]
  refine test_count small (decide_eq_true (Nat.pos_of_ne_zero zero)) ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  exact run

end BranchNew

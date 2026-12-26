-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafNewSpec
import WriteRun

namespace LeafNew
open Trusted.MirAst Trusted.MirSemantics Spec PageInput Write Captured
open Anneal.MirWp Anneal.InitLemmas Anneal.MirSymExec.V2.ProgramExec

def result (a : Args) := initial a.page a.kw a.vw a.num a.budget

noncomputable def atReturn (cm after : CallerMemory) (a : Args) :=
  stateV2 (frameV2 0 6 22
    ([slot (result a), slot a.page, slot a.num, slot a.kw, slot a.vw,
      slot a.budget, .dead, empty, slot (word a.n.toNat), empty] ++
      List.replicate 17 .dead)) cm (released cm after a)

private theorem finish {cm after : CallerMemory} {a : Args}
    (hv : valid (entryMemoryWithCaller cm) a.ptr a.n)
    (hk : checkValV2 a.kw widthTy = true) (hw : checkValV2 a.vw widthTy = true)
    (hb : checkValV2 a.budget sizeTy = true)
    (hc : Same cm after) (validNow : valid (released cm after a) a.ptr a.n) :
    RunsV2 caller (fun o => o = .returned ⟨result a, after⟩)
      (atReturn cm after a) := by
  let m := released cm after a
  have stayed := refsStayInCallerMem_of_refValid hv
  have good := refsValidInMem_of_refValid validNow
  let ⟨rk, ak, sk⟩ := plain_width hk m
  let ⟨rv, av, sv⟩ := plain_width hw m
  let ⟨_, eb, _⟩ := unsigned_inv hb
  refine runsV2_done (evalStepV2_return_ok rfl rfl rfl rfl
    rfl rfl rfl rfl ?_ ?_ ?_ rfl rfl) ?_
  · unfold result initial
    rw [eb]
    unfold refsStayInCallerMem
    change ((refAllocIds mutTy a.page ++ (refAllocIds widthTy a.kw ++
      (refAllocIds widthTy a.vw ++ []))).all _) = true
    rw [ak, av]
    cases a with
    | mk id _ _ _ _ _ _ => cases id <;> exact stayed
  · unfold result initial
    rw [eb]
    change (refsValidInMem m mutTy a.page && (refsValidInMem m widthTy a.kw &&
      (refsValidInMem m widthTy a.vw && true))) = true
    rw [rk, rv]
    exact Bool.and_eq_true_iff.mpr ⟨good, rfl⟩
  · unfold result initial
    rw [eb]
    change spansPairwiseDisjoint (refAccessSpans mutTy a.page ++
      (refAccessSpans widthTy a.kw ++ (refAccessSpans widthTy a.vw ++ []))) =
        true
    rw [sk, sv]
    cases a with
    | mk id _ _ _ _ _ _ => cases id <;> rfl
  · rw [hc.finish (extra := stackAlloc (heap cm after) pairLayout
      (storage [a.lo, a.hi]) false) _ rfl rfl]

private theorem pack {cm : CallerMemory} {a : Args}
    (hv : valid (entryMemoryWithCaller cm) a.ptr a.n)
    (hk : checkValV2 a.kw widthTy = true) (hw : checkValV2 a.vw widthTy = true)
    (hn : checkValV2 a.num sizeTy = true) (hb : checkValV2 a.budget sizeTy = true)
    (after : CallerMemory) (hc : Same cm after)
    (ref : valid (released cm after a) a.ptr a.n) :
    RunsV2 caller (fun o => o = .returned ⟨result a, after⟩)
      (copied cm after a) := by
  have checked : checkValV2List [a.page, a.kw, a.vw, a.num, a.budget, word 0]
      [mutTy, widthTy, widthTy, sizeTy, sizeTy, sizeTy] = true :=
    Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
      ⟨hk, Bool.and_eq_true_iff.mpr ⟨hw, Bool.and_eq_true_iff.mpr
        ⟨hn, Bool.and_eq_true_iff.mpr ⟨hb, rfl⟩⟩⟩⟩⟩
  have typed : checkValV2 (result a) ty_2 = true :=
    checkValV2_struct_iff.mpr ⟨_, rfl, checked⟩
  refine runsV2_step rfl ?_
  refine runsV2_step (evalStepV2_assign_local (cm := cm)
    (m := released cm after a) rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok (srcMut := .mut) rfl rfl rfl ref rfl)
    rfl rfl) ?_
  apply segment_sound (stop := fun _ => false) (fuel := 14)
  exact ⟨hk, hw, hn, hb, checked, typed, finish hv hk hw hb hc ref⟩

def arguments (a : Args) := [a.page, a.num, a.kw, a.vw, a.budget]

theorem inputs {q : Query} (h : ValidEntryArgsV2 body_0 q) :
    ∃ a : Args, q.args = arguments a ∧
      valid (entryMemoryWithCaller q.callerMem) a.ptr a.n ∧
      a.count.toNat < intWidthModulus .isize ∧
      checkValV2 a.kw widthTy = true ∧ checkValV2 a.vw widthTy = true ∧
      checkValV2 a.budget sizeTy = true := by
  have args : checkArgsMatchV2 q.args
      [mutTy, sizeTy, widthTy, widthTy, sizeTy] = true := h.2.1
  have refs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [mutTy, sizeTy, widthTy, widthTy, sizeTy] q.args = true := h.2.2.1
  let ⟨v, _, ev, tv, xs⟩ := checkArgsMatchV2_cons_iff.mp args
  let ⟨c, _, ec, tc, ys⟩ := checkArgsMatchV2_cons_iff.mp xs
  let ⟨kw, _, ek, tk, zs⟩ := checkArgsMatchV2_cons_iff.mp ys
  let ⟨vw, budget, ew, tw, tb⟩ := checkArgsMatchV2_pair_inv zs
  let ⟨x, ex, small⟩ := unsigned_inv tc
  let ⟨p, n, hv, hp⟩ := checkValV2_slice_u8_inv tv
  cases p
  rename_i id off w
  change w = .isize at hp
  subst w v c
  rw [ev] at refs
  exact ⟨⟨id, off, n, x, kw, vw, budget⟩, by rw [ev, ec, ek, ew]; rfl,
    valid_arg (bool_and_left refs), small, tk, tw, tb⟩

theorem constructor : Establishes program 0 body_0 model := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  let ⟨a, args, hv, small, hk, hw, hb⟩ := inputs hq
  let ⟨out, eq, run⟩ := initialize_header (a := a) hq.1 hv small (result a)
    (pack hv hk hw (unsigned_ok small) hb)
  refine ⟨out, ?_, ?_⟩
  · unfold model
    rw [args]
    exact eq
  rw [args]
  refine runsV2_step rfl ?_
  refine runsV2_step rfl ?_
  exact run

end LeafNew

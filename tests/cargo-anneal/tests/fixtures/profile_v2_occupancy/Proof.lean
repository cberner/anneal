-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import Anneal.MirSymExec.V2.Program.Contract
import Anneal.MirSymExec.V2.Program.Checked
import Anneal.MirSymExec.V2.Program.Arguments
import Anneal.MirSymExec.V2.Program.Result
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.MirSymExec.V2.ProgramExec
open Anneal.InitLemmas
open Captured

-- Each summary works at entry and under another frame. Restored includes
-- the caller's memory and any dead stack slots left by earlier calls.
-- Arguments follow the Rust order. The first two words n and a count
-- entries and payload bytes. The options k and v specify column widths.
-- The last word z, where present, is the page size.

noncomputable abbrev M := intWidthModulus .isize
noncomputable abbrev word := unsigned .isize
noncomputable abbrev uint := MirTy.int .isize false
noncomputable abbrev opt := MirTy.option uint

noncomputable abbrev used := checkedSum .isize
abbrev four := BitVec.ofNat 128 4

-- Borrow each option for is_none, then use charge_scaled to sum the
-- four-byte header and the two offset arrays before adding the payload.
-- Each checked operation may abort. Since all terms are nonnegative, an
-- intermediate overflow also means the final mathematical sum is too big.
theorem required_frame (i : Nat)
    {cm : CallerMemory} {m : MemoryState} (hcm : Restored cm m)
    {n a : BitVec 128} {k v : Option Val}
    (hn : n.toNat < M) (ha : a.toNat < M)
    (hk : checkValV2 (.optionVal k) opt = true)
    (hv : checkValV2 (.optionVal v) opt = true) :
    Contract (entryProgForBody program i) 3 body_3 cm m
      [word n, word a, .optionVal k, .optionVal v]
      (used cm (Spec.size n.toNat a.toNat k v)) := by
  intro link post h
  have hw : four.toNat < M := by decide
  apply segment_sound (stop := atReturn (entryProgForBody program i)) (fuel := 96)
  refine ⟨rfl, borrow_none (Restored.prefix hcm) hk (fun sp => ?_)⟩
  apply charge_scaled k.isSome [Spec.offsets n.toNat v, a.toNat] hn hw hw sp h <;>
    intro prev hp h₁ <;> refine ⟨rfl, borrow_none sp hv (fun sp' => ?_)⟩ <;>
    apply charge_scaled v.isSome [a.toNat] hn hw hp sp' h₁ <;>
    intro next hnext h₂ <;> refine ⟨rfl, unsigned_ok ha, ?_⟩ <;>
    apply finish_add sp' hnext ha h₂ <;> intro hret <;>
    refine ⟨scalar_ok _ _, ?_⟩ <;> apply close_frame hret <;>
    first | rfl | apply cleanup_pair hcm <;> rfl

def Decision (id : Nat) (body : Body) (rule : Nat → Nat → Nat → Bool) : Prop :=
  ∀ (i : Nat) {cm : CallerMemory} {m : MemoryState}, Restored cm m →
  ∀ {n a z : BitVec 128} {k v : Option Val},
    n.toNat < M → a.toNat < M → z.toNat < M →
    checkValV2 (.optionVal k) opt = true →
    checkValV2 (.optionVal v) opt = true →
    let bytes := Spec.size n.toNat a.toNat k v
    Contract (entryProgForBody program i) id body cm m
      [word n, word a, .optionVal k, .optionVal v, word z]
      (Spec.outcome cm bytes (.bool (rule n.toNat bytes z.toNat)))

noncomputable abbrev three := BitVec.ofNat 128 3

theorem merge_frame : Decision 2 body_2 Spec.merge := by
  intro i cm m hcm n a z k v hn ha hz hk hv bytes link post h
  have args := ((((PlainArgs.nil m).optInt hv).optInt hk).uint ha).uint hn
  apply segment_sound (stop := reached 3) (fuel := 12)
  apply checked_direct (w := .isize) (fuel := 18) args
    (required_frame i hcm hn ha hk hv) h <;>
    first | rfl | exact scalar_ok _ _ | intro mem hm hf hr
  refine ⟨scalar_ok _ _, unsigned_ok hz, rfl, rfl,
    div_unsigned hz (y := three) (by decide) (by decide), scalar_ok _ _,
    lt_unsigned (fits_pack _ _) (fits_pack _ _), rfl, ?_⟩
  have hy : z.toNat / 3 < M := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hz
  apply close_frame (compare_packed (fun x y => decide (x < y)) hf hy hr) <;>
    first | rfl | apply cleanup_now hm <;> rfl

-- Check the actual layout of Result<u16, TryFromIntError> for the
-- is_ok borrow. In particular the success payload carries two bytes.
abbrev ids : ResultIds := (ResultIds.ofType? ty_4).get (by rfl)

theorem layout : TryLayout ids := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩⟩
  · exact ⟨[.init 1 none, .init 2 none, .uninit, .uninit], rfl, rfl, rfl⟩
  · intro m id
    rfl

theorem fit_frame : Decision 1 body_1 Spec.fits := by
  intro i cm m hcm n a z k v hn ha hz hk hv bytes link post h
  have args := ((((PlainArgs.nil m).optInt hv).optInt hk).uint ha).uint hn
  apply segment_sound (stop := reached 3) (fuel := 12)
  apply checked_direct (w := .isize) (fuel := 32) args
    (required_frame i hcm hn ha hk hv) h <;>
    first | rfl | exact scalar_ok _ _ | intro mem hm hf hr
  apply and_le hf hz hr
  · intro htest
    refine ⟨unsigned_ok hn, ?_⟩
    apply return_branch id htest <;> intro test hret <;>
      refine try_u16_is_ok layout hm hn test (fun live => ?_) <;>
      apply close_frame hret <;> first | rfl | apply cleanup_now live <;> rfl
  · intro hret
    refine ⟨rfl, ?_⟩
    apply close_frame hret <;> first | rfl | apply cleanup_now hm <;> rfl

noncomputable abbrev singleEntry := BitVec.ofNat 128 1

theorem split_frame : Decision 0 body_0 Spec.split := by
  intro i cm m hcm n a z k v hn ha hz hk hv bytes link post h
  have tailArgs := ((PlainArgs.nil m).uint hz).optInt hv
  apply segment_sound (stop := reached 1) (fuel := 15)
  apply checked_direct (w := .isize) (fuel := 18)
    (((tailArgs.optInt hk).uint ha).uint hn) (fit_frame i hcm hn ha hz hk hv) h <;>
    first | rfl | intro mem hm _ hr
  apply return_branch (fun b => !b && decide (1 < n.toNat)) hr <;>
    intro _ hret
  · refine ⟨rfl, ?_⟩
    apply close_frame hret <;> first | rfl | apply cleanup_now hm <;> rfl
  · refine ⟨unsigned_ok hn, gt_unsigned hn (y := singleEntry) (by decide), rfl, ?_⟩
    apply close_frame hret <;> first | rfl | apply cleanup_now hm <;> rfl

-- Discharge the four public obligations for all well-typed inputs,
-- using the same summaries that justify calls between the bodies.
theorem args_inv {vs : List Val} {ts : List MirTy}
    (h : checkArgsMatchV2 vs (uint :: uint :: opt :: opt :: ts) = true) :
    ∃ n a k v rest,
      vs = word n :: word a :: .optionVal k :: .optionVal v :: rest ∧
      n.toNat < M ∧ a.toNat < M ∧ checkValV2 (.optionVal k) opt = true ∧
      checkValV2 (.optionVal v) opt = true ∧ checkArgsMatchV2 rest ts = true := by
  let ⟨_, _, e₀, h₀, t₀⟩ := checkArgsMatchV2_cons_iff.mp h
  let ⟨_, _, e₁, h₁, t₁⟩ := checkArgsMatchV2_cons_iff.mp t₀
  let ⟨_, _, e₂, h₂, t₂⟩ := checkArgsMatchV2_cons_iff.mp t₁
  let ⟨_, _, e₃, h₃, ht⟩ := checkArgsMatchV2_cons_iff.mp t₂
  let ⟨n, en, hn⟩ := unsigned_inv h₀
  let ⟨a, ea, ha⟩ := unsigned_inv h₁
  let ⟨k, ek, hk⟩ := option_inv h₂
  let ⟨v, ev, hv⟩ := option_inv h₃
  exact ⟨n, a, k, v, _, by rw [e₀, e₁, e₂, e₃, en, ea, ek, ev],
    hn, ha, hk, hv, ht⟩

theorem required_ok : Establishes program 3 body_3 Spec.required := by
  apply by_contract rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have hargs : checkArgsMatchV2 q.args [uint, uint, opt, opt] = true := hq.2.1
  let ⟨n, a, k, v, _, he, hn, ha, hk, hv, ht⟩ := args_inv hargs
  rw [checkArgsMatchV2_nil_iff.mp ht] at he
  refine ⟨used q.callerMem (Spec.size n.toNat a.toNat k v), ?_, ?_⟩
  · unfold Spec.required
    rw [he]
    unfold used
    rw [checkedSum_eq]
    rfl
  · rw [he]
    exact required_frame 3 (restored_entry hq.1) hn ha hk hv

theorem decision_ok (id : Nat) (b : Body) (rule : Nat → Nat → Nat → Bool)
    (hb : Trusted.MirSemantics.getElem? program.bodies id = some b)
    (hadm : BodyStaticAdmittedV2 program b = true)
    (ht : (b.locals.drop 1).take b.argumentCount =
      [uint, uint, opt, opt, uint])
    (hi : PlainEntry program id b) (run : Decision id b rule) :
    Establishes program id b (Spec.decision rule) := by
  apply by_contract hb hadm hi
  intro q hq
  have hargs := hq.2.1
  rw [ht] at hargs
  let ⟨n, a, k, v, _, he, hn, ha, hk, hv, hr⟩ := args_inv hargs
  let ⟨_, et, hx⟩ := checkArgsMatchV2_singleton_inv hr
  let ⟨z, ez, hz⟩ := unsigned_inv hx
  rw [et, ez] at he
  let bytes := Spec.size n.toNat a.toNat k v
  refine ⟨Spec.outcome q.callerMem bytes (.bool (rule n.toNat bytes z.toNat)),
    ?_, ?_⟩
  · unfold Spec.decision
    rw [he]
    rfl
  · rw [he]
    exact run id (restored_entry hq.1) hn ha hz hk hv

theorem split_ok : Establishes program 0 body_0 (Spec.decision Spec.split) :=
  decision_ok 0 body_0 Spec.split rfl (by unfold BodyStaticAdmittedV2; decide)
    rfl (fun _ => rfl) split_frame

theorem fit_ok : Establishes program 1 body_1 (Spec.decision Spec.fits) :=
  decision_ok 1 body_1 Spec.fits rfl (by unfold BodyStaticAdmittedV2; decide)
    rfl (fun _ => rfl) fit_frame

theorem merge_ok : Establishes program 2 body_2 (Spec.decision Spec.merge) :=
  decision_ok 2 body_2 Spec.merge rfl (by unfold BodyStaticAdmittedV2; decide)
    rfl (fun _ => rfl) merge_frame

theorem as_spec {i : Nat} {b : Body} {model : Query → Option TerminalOut}
    (h : Establishes program i b model) {name : String} (he : b.identity = name) :
    Spec.exactResult program i name model :=
  ⟨b, h.1, he, fun q hv => (h.2.2 q hv).2⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact split_ok.safe
    | succ i =>
      cases i with
      | zero => injection h with he; subst he; exact fit_ok.safe
      | succ i =>
        cases i with
        | zero => injection h with he; subst he; exact merge_ok.safe
        | succ i =>
          cases i with
          | zero => injection h with he; subst he; exact required_ok.safe
          | succ _ => cases h
  · exact ⟨rfl, as_spec split_ok rfl, as_spec fit_ok rfl, as_spec merge_ok rfl,
      as_spec required_ok rfl⟩

end Proof
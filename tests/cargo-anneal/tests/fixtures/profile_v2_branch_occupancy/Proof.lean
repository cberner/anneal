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
import Anneal.MirWp
import Anneal.Redb.Tree

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.MirSymExec.V2.ProgramExec
open Anneal.InitLemmas
open Captured

noncomputable abbrev M := intWidthModulus .isize
noncomputable abbrev word := unsigned .isize
noncomputable abbrev uint := MirTy.int .isize false
noncomputable abbrev opt := MirTy.option uint

noncomputable abbrev used := checkedSum .isize
abbrev four := BitVec.ofNat 128 4
abbrev one := BitVec.ofNat 128 1
abbrev eight := BitVec.ofNat 128 8
abbrev child := BitVec.ofNat 128 24

-- Discharge the layout correspondence independently of all machine bounds.
theorem size_eq (fmt : Anneal.Redb.Layout) (n payload : Nat) (width : Option Val)
    (hw : width.isSome = fmt.keyWidth.isSome) :
    Spec.size n payload width = Anneal.Redb.branchBytes fmt n payload := by
  unfold Spec.size Anneal.Redb.branchBytes
  rw [Nat.add_comm payload, hw]
  cases fmt.keyWidth <;> rfl

-- The reference used for Option::is_none spills exactly one slot. It is
-- neither caller-visible at root return nor live after a nested return.
theorem cleanup_single {cm : CallerMemory} {m : MemoryState}
    {l : LayoutData} {bs : List AllocByte} {ls : List LocalSlot}
    (h : Restored cm m) (hi : frameLocalAllocIds ls = [m.nextAllocId])
    (hp : places ls = [address m]) :
    Cleanup cm (extend m l bs true) (extend m l bs false) ls := by
  refine ⟨?_, ?_, h.extend_dead _ _⟩
  · have ha : natNotElem (stackAlloc m l bs true).allocId
        (frameLocalAllocIds ls) = false := by
      rw [hi]
      change (!Nat.beq m.nextAllocId m.nextAllocId && true) = false
      rw [Nat.beq_refl]
      rfl
    apply extract_spills h
    rw [calleeLiveAllocations_cons_frame ha]
    rfl
  · rw [release_frame, hp]
    dsimp only [release]
    rw [deallocate_extend h.2.1]

theorem serialized_ok : Establishes program 1 body_1 Spec.serialized := by
  apply by_contract rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have hargs : checkArgsMatchV2 q.args [] = true := hq.2.1
  refine ⟨.returned ⟨word eight, q.callerMem⟩, ?_, ?_⟩
  · unfold Spec.serialized
    rw [checkArgsMatchV2_nil_iff.mp hargs]
    rfl
  · rw [checkArgsMatchV2_nil_iff.mp hargs]
    intro link post h
    apply segment_sound (stop := atReturn (entryProgForBody program 1)) (fuel := 3)
    refine ⟨rfl, ?_⟩
    apply close_frame h <;> first | rfl | apply cleanup_now (restored_entry hq.1) <;> rfl

-- Both array costs are accumulated into the metadata before adding the
-- payload. Overflow of the multiplication or the addition already implies
-- overflow of the full byte count, regardless of the remaining charges.
theorem charge_table {p : Program} {post : TerminalOut → Prop} {k : Link}
    {cm : CallerMemory} {m : MemoryState} {ok : Plan Transition}
    {x y acc : BitVec 128} (payload extra : Nat)
    (hx : x.toNat < M) (hy : y.toNat < M) (ha : acc.toNat < M)
    (hm : SpillPrefix cm m)
    (h : Accepts p k post
      (used cm (payload + (acc.toNat + x.toNat * y.toNat + extra))))
    (yes : let amt := acc.toNat + (pack .isize (x.toNat * y.toNat)).toNat
           let next := pack .isize amt
           next.toNat < M →
           Accepts p k post (used cm (payload + (next.toNat + extra))) →
           ok.Holds (Continues p post)) :
    let bad : Plan Transition := .leaf (.done (.aborted (extractCallerMemory cm m)))
    (scaledAdd .isize x y acc ok bad bad).Holds (Continues p post) := by
  have abort : M ≤ acc.toNat + x.toNat * y.toNat →
      post (.aborted (extractCallerMemory cm m)) := by
    intro hover
    have hl := Nat.le_trans (Nat.le_trans hover (Nat.le_add_right _ extra))
      (Nat.le_add_left _ payload)
    unfold used checkedSum at h
    rw [ite_eq_right (Nat.not_lt_of_ge hl)] at h
    rw [hm.abort]
    exact accepts_abort h
  intro bad
  apply scaled_add hx hy ha
  · intro next ht he
    apply yes ht
    change Accepts _ _ _ (used cm (payload + (next.toNat + extra)))
    rw [he]
    exact h
  · exact abort
  · exact abort

-- The number of children, n + 1, must itself fit in a machine word.
-- Each child contributes 24 bytes, so the count cannot overflow first
-- while the mathematical byte count still fits.
theorem charge_children {p : Program} {post : TerminalOut → Prop} {k : Link}
    {cm : CallerMemory} {m : MemoryState} {ok : Plan Transition}
    {n : BitVec 128} (payload extra : Nat) (hn : n.toNat < M)
    (hm : SpillPrefix cm m)
    (h : Accepts p k post (used cm (payload + (8 + 24 * (n.toNat + 1) + extra))))
    (yes : let count := pack .isize (n.toNat + 1)
           let amt := 8 + (pack .isize (24 * count.toNat)).toNat
           let next := pack .isize amt
           next.toNat < M →
           Accepts p k post (used cm (payload + (next.toNat + extra))) →
           ok.Holds (Continues p post)) :
    let count := n.toNat + 1
    let bad : Plan Transition := .leaf (.done (.aborted (extractCallerMemory cm m)))
    (checkedTree .isize n one .addWithOverflow count
      (.require (checkValV2 (scalarResult .isize count) uint = true)
        (scaledAdd .isize child (pack .isize count) eight ok bad bad)) bad).Holds
      (Continues p post) := by
  intro count bad
  apply checked_step
    (evalBinOp_addWithOverflow_unsigned_eq .isize hn (b₂ := one) (by decide))
  · intro ht
    refine ⟨scalar_ok _ _, ?_⟩
    apply charge_table payload extra (x := child) (y := pack .isize count)
      (acc := eight) (by decide) (fits_pack _ _) (by decide) hm _ yes
    change count < M at ht
    rw [pack_small ht]
    exact h
  · intro hover
    have hc : M ≤ 24 * count :=
      Nat.le_trans hover (by
        have hm := Nat.mul_le_mul_right count (show 1 ≤ 24 by decide)
        rw [Nat.one_mul] at hm
        exact hm)
    have hl := Nat.le_trans
      (Nat.le_trans (Nat.le_trans hc (Nat.le_add_left _ 8)) (Nat.le_add_right _ extra))
      (Nat.le_add_left _ payload)
    unfold used checkedSum at h
    rw [ite_eq_right (Nat.not_lt_of_ge hl)] at h
    change post (.aborted (extractCallerMemory cm m))
    rw [hm.abort]
    exact accepts_abort h

theorem branch_width {skip test : Bool} (h : (!skip) = test) :
    skip = (!test) := by
  rw [← h]
  cases skip <;> rfl

-- Execute both calls to PageNumber::serialized_size through their returns.
-- Only the outer return closes the contract.
theorem required_frame
    {cm : CallerMemory} {m : MemoryState} (hcm : Restored cm m)
    {n a : BitVec 128} {width : Option Val}
    (hn : n.toNat < M) (ha : a.toNat < M)
    (hw : checkValV2 (.optionVal width) opt = true) :
    Contract (entryProgForBody program 0) 0 body_0 cm m
      [word n, word a, .optionVal width]
      (used cm (Spec.size n.toNat a.toNat width)) := by
  intro link post h
  unfold Spec.size at h
  apply segment_sound (stop := fun s => reached 0 s &&
    atReturn (entryProgForBody program 0) s) (fuel := 100)
  refine borrow_none (Restored.prefix hcm) hw (fun sp => ?_)
  apply splitPath <;> intro tag <;>
    rw [branch_width tag] at h <;>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, unsigned_ok hn, ?_⟩
  · apply charge_children a.toNat (4 * n.toNat) hn sp h
    intro _ _ prev hp h₁
    refine ⟨rfl, unsigned_ok hn, ?_⟩
    apply charge_table a.toNat 0 (x := four) (by decide) hn hp sp h₁
    intro _ next hnext h₂
    refine ⟨unsigned_ok ha, scalar_ok _ _, ?_⟩
    apply finish_add sp ha hnext h₂
    intro hret
    apply close_frame hret <;> first | rfl | apply cleanup_single hcm <;> rfl
  · apply charge_children a.toNat 0 hn sp h
    intro _ _ next hnext h₁
    refine ⟨unsigned_ok ha, scalar_ok _ _, ?_⟩
    apply finish_add sp ha hnext h₁
    intro hret
    apply close_frame hret <;> first | rfl | apply cleanup_single hcm <;> rfl

theorem required_ok : Establishes program 0 body_0 Spec.required := by
  apply by_contract rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have hargs : checkArgsMatchV2 q.args [uint, uint, opt] = true := hq.2.1
  let ⟨_, _, e₀, h₀, t₀⟩ := checkArgsMatchV2_cons_iff.mp hargs
  let ⟨_, _, e₁, h₁, t₁⟩ := checkArgsMatchV2_cons_iff.mp t₀
  let ⟨_, e₂, h₂⟩ := checkArgsMatchV2_singleton_inv t₁
  let ⟨n, en, hn⟩ := unsigned_inv h₀
  let ⟨a, ea, ha⟩ := unsigned_inv h₁
  let ⟨width, ew, hw⟩ := option_inv h₂
  have he : q.args = [word n, word a, .optionVal width] := by
    rw [e₀, e₁, e₂, en, ea, ew]
  refine ⟨used q.callerMem (Spec.size n.toNat a.toNat width), ?_, ?_⟩
  · unfold Spec.required
    rw [he]
    unfold used
    rw [checkedSum_eq]
    rfl
  · rw [he]
    exact required_frame (restored_entry hq.1) hn ha hw

-- The caller may reason directly with the tree layout. Width is a flag
-- here, as all key bytes are already counted in the payload argument.
theorem branch_layout (fmt : Anneal.Redb.Layout) (q : Query)
    {n payload : BitVec 128} {width : Option Val}
    (hv : ValidEntryArgsV2 body_0 q)
    (he : q.args = [word n, word payload, .optionVal width])
    (hw : width.isSome = fmt.keyWidth.isSome) :
    let out := Spec.result q.callerMem
      (Anneal.Redb.branchBytes fmt n.toNat payload.toNat)
    let p := entryProgForBody program 0
    BehaviorV2 p q out ∧ ¬ DivergesV2 p q ∧
      SatisfiesPostV2 p q (fun o => o = out) := by
  let ⟨out, ho, h⟩ := (required_ok.2.2 q hv).2
  unfold Spec.required at ho
  rw [he] at ho
  change some (Spec.result q.callerMem
    (Spec.size n.toNat payload.toNat width)) = some out at ho
  rw [size_eq fmt _ _ _ hw] at ho
  cases Option.some.inj ho
  exact h

theorem as_spec {i : Nat} {b : Body} {model : Query → Option TerminalOut}
    (h : Establishes program i b model) {name : String} (he : b.identity = name) :
    Spec.exactResult program i name model :=
  ⟨b, h.1, he, fun q hv => (h.2.2 q hv).2⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact required_ok.safe
    | succ i =>
      cases i with
      | zero => injection h with he; subst he; exact serialized_ok.safe
      | succ _ => cases h
  · exact ⟨rfl, as_spec required_ok rfl, as_spec serialized_ok rfl⟩

end Proof

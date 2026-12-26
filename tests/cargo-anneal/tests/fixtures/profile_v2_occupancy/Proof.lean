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
import Anneal.MirSymExec.V2.Program.Function
import Anneal.MirSymExec.V2.Program.Checked
import Anneal.MirSymExec.V2.Program.Arguments
import Anneal.MirSymExec.V2.Program.Result
import Anneal.MirWp
import Anneal.Redb.Tree

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.MirSymExec.V2.ProgramExec
open Anneal.InitLemmas
open Captured

-- Introduce arguments in MIR order. The symbolic function proof discharges
-- both entry and calls, including the memory of suspended callers.
local macro "inputs " "[" binders:Lean.binderIdent* "]" : tactic =>
  `(tactic|
    (apply verify_function rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
     intro _ _ _ _
     repeat ((first | apply ForArgs.uint | apply ForArgs.option); intro _ _)
     apply ForArgs.nil
     rename_i $binders*))

noncomputable abbrev M := intWidthModulus .isize
abbrev four := BitVec.ofNat 128 4
abbrev three := BitVec.ofNat 128 3
abbrev singleEntry := BitVec.ofNat 128 1

local macro "finish_frame " ret:term " from " mem:term : tactic =>
  `(tactic|
    (apply close_frame $ret <;>
      first | rfl | apply cleanup_now $mem <;> rfl | apply cleanup_pair $mem <;> rfl))

-- Charge each variable-width offset array and then the payload. Failure
-- at any of the intermediate checked operations aborts the call.
theorem required_ok : VerifiedFn program 3 body_3 Spec.required := by
  inputs [i cm m hm n hn a ha k hk v hv]
  have hw : four.toNat < M := by decide
  refine prove_segment 96 (atReturn (entryProgForBody program i))
    (out := checkedSum .isize cm (Spec.size n.toNat a.toNat k v))
    (by rw [checkedSum_eq]; rfl) fun link post h => ?_
  refine ⟨rfl, borrow_none hm.prefix hk (fun sp => ?_)⟩
  apply charge_scaled k.isSome [Spec.offsets n.toNat v, a.toNat] hn hw hw sp h <;>
    intro prev hp h₁ <;> refine ⟨rfl, borrow_none sp hv (fun sp' => ?_)⟩ <;>
    apply charge_scaled v.isSome [a.toNat] hn hw hp sp' h₁ <;>
    intro next hnext h₂ <;> refine ⟨rfl, unsigned_ok ha, ?_⟩ <;>
    apply finish_add sp' hnext ha h₂ <;> intro hret <;>
    refine ⟨scalar_ok _ _, ?_⟩ <;> finish_frame hret from hm

-- Execute up to a direct call. Compose the callee's verified contract
-- with the remaining segment, retaining the common overflow condition.
local macro "resume " id:num " for " fuel:num " on " args:term
    " using " contract:term " with " hm:ident hf:ident hr:ident : tactic =>
  `(tactic|
    (refine prove_segment 15 (reached $id) rfl fun link post h => ?_
     apply checked_direct (w := .isize) (fuel := $fuel) $args $contract h <;>
       first | rfl | exact scalar_ok _ _ | intro mem $hm $hf $hr))

theorem merge_ok : VerifiedFn program 2 body_2 (Spec.decision Spec.merge) := by
  inputs [_ _ m hm n hn a ha k hk v hv z hz]
  have args := ((((PlainArgs.nil m).optInt hv).optInt hk).uint ha).uint hn
  resume 3 for 18 on args using (required_ok.sum hm args rfl) with live hf hr
  refine ⟨scalar_ok _ _, unsigned_ok hz, rfl, rfl,
    div_unsigned hz (y := three) (by decide) (by decide), scalar_ok _ _,
    lt_unsigned (fits_pack _ _) (fits_pack _ _), rfl, ?_⟩
  have hy : z.toNat / 3 < M := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hz
  finish_frame (compare_packed (fun x y => decide (x < y)) hf hy hr) from live

-- Check the actual layout of Result<u16, TryFromIntError> for the
-- is_ok borrow. The success payload carries two bytes.
abbrev ids : ResultIds := (ResultIds.ofType? ty_4).get (by rfl)

theorem layout : TryLayout ids := by
  refine ⟨rfl, rfl, rfl, rfl, ⟨⟨rfl, rfl, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩⟩
  · exact ⟨[.init 1 none, .init 2 none, .uninit, .uninit], rfl, rfl, rfl⟩
  · intro m id
    rfl

theorem fit_ok : VerifiedFn program 1 body_1 (Spec.decision Spec.fits) := by
  inputs [_ _ m hm n hn a ha k hk v hv z hz]
  have args := ((((PlainArgs.nil m).optInt hv).optInt hk).uint ha).uint hn
  resume 3 for 32 on args using (required_ok.sum hm args rfl) with live hf hr
  apply and_le hf hz hr
  · intro htest
    refine ⟨unsigned_ok hn, ?_⟩
    apply return_branch id htest <;> intro test hret <;>
      refine try_u16_is_ok layout live hn test (fun released => ?_) <;>
      finish_frame hret from released
  · intro hret
    refine ⟨rfl, ?_⟩
    finish_frame hret from live

theorem split_ok : VerifiedFn program 0 body_0 (Spec.decision Spec.split) := by
  inputs [_ _ m hm n hn a ha k hk v hv z hz]
  have tailArgs := ((PlainArgs.nil m).uint hz).optInt hv
  have args := ((tailArgs.optInt hk).uint ha).uint hn
  resume 1 for 18 on args using (fit_ok.call hm args rfl) with live _small hr
  apply return_branch (fun b => !b && decide (1 < n.toNat)) hr <;> intro _ hret
  · refine ⟨rfl, ?_⟩
    finish_frame hret from live
  · refine ⟨unsigned_ok hn, gt_unsigned hn (y := singleEntry) (by decide), rfl, ?_⟩
    finish_frame hret from live

theorem as_spec {i : Nat} {b : Body} {model : Query → Option TerminalOut}
    (h : VerifiedFn program i b model) {name : String} (he : b.identity = name) :
    Spec.exactResult program i name model :=
  ⟨b, h.entry.1, he, fun q hv => (h.entry.2.2 q hv).2⟩

-- The Rust helpers depend only on the presence of each fixed width.
-- The tree model separately checks the actual entry lengths via widthOk.
namespace Occupancy

open Anneal.Redb

structure Inputs (fmt : Layout) where
  caller : CallerMemory
  count : ScalarVal
  payload : ScalarVal
  key : Option Val
  value : Option Val
  keyFixed : key.isSome = fmt.keyWidth.isSome
  valueFixed : value.isSome = fmt.valueWidth.isSome

variable {fmt : Layout}

def Inputs.required (x : Inputs fmt) : Query :=
  ⟨[.scalar x.count, .scalar x.payload, .optionVal x.key, .optionVal x.value], x.caller⟩

def Inputs.query (x : Inputs fmt) (capacity : ScalarVal) : Query :=
  ⟨[.scalar x.count, .scalar x.payload, .optionVal x.key, .optionVal x.value,
    .scalar capacity], x.caller⟩

def Inputs.bytes (x : Inputs fmt) : Nat :=
  leafBytes fmt x.count.bits.toNat x.payload.bits.toNat

theorem offsets_eq (n : Nat) {k : Option Val} {w : Option Nat}
    (hw : k.isSome = w.isSome) : Spec.offsets n k = offsets w n := by
  unfold Spec.offsets
  rw [hw]
  cases w with
  | none => exact Nat.mul_comm n 4
  | some _ => rfl

theorem size_eq (x : Inputs fmt) :
    Spec.size x.count.bits.toNat x.payload.bits.toNat x.key x.value = x.bytes := by
  unfold Spec.size
  rw [offsets_eq _ x.keyFixed, offsets_eq _ x.valueFixed]
  rfl

theorem fits_iff (n used capacity : Nat) :
    Spec.fits n used capacity = true ↔ used ≤ capacity ∧ n ≤ 65535 := by
  unfold Spec.fits
  constructor
  · intro h
    let ⟨hb, hn⟩ := (Bool.and_eq_true _ _).mp h
    exact ⟨of_decide_eq_true hb, Nat.le_of_lt_succ (of_decide_eq_true hn)⟩
  · intro h
    exact (Bool.and_eq_true _ _).mpr
      ⟨decide_eq_true h.1, decide_eq_true (Nat.lt_succ_of_le h.2)⟩

theorem split_iff (x : Inputs fmt) :
    Spec.split x.count.bits.toNat x.bytes fmt.pageSize = true ↔
      NeedsSplit fmt x.count.bits.toNat x.payload.bits.toNat := by
  unfold Spec.split
  constructor
  · intro h
    let ⟨hf, hn⟩ := (Bool.and_eq_true _ _).mp h
    refine ⟨of_decide_eq_true hn, ?_⟩
    cases Nat.lt_or_ge fmt.pageSize x.bytes with
    | inl h => exact .inl h
    | inr hb =>
      cases Nat.lt_or_ge 65535 x.count.bits.toNat with
      | inl h => exact .inr h
      | inr hc =>
        rw [(fits_iff _ _ _).mpr ⟨hb, hc⟩] at hf
        cases hf
  · intro h
    refine (Bool.and_eq_true _ _).mpr ⟨?_, decide_eq_true h.1⟩
    cases hf : Spec.fits x.count.bits.toNat x.bytes fmt.pageSize with
    | false => rfl
    | true =>
      let ⟨hb, hc⟩ := (fits_iff _ _ _).mp hf
      cases h.2 with
      | inl h => exact False.elim (Nat.not_lt_of_ge hb h)
      | inr h => exact False.elim (Nat.not_lt_of_ge hc h)

-- Keep the MIR behavior, termination and postcondition. On LP64 the
-- decision is returned only if the mathematical size fits in usize.
-- Overflow aborts with the same caller memory in all four helpers.
def Exact (p : Program) (i : DefId) (q : Query) (out : TerminalOut) : Prop :=
  BehaviorV2 (entryProgForBody p i) q out ∧
  ¬ DivergesV2 (entryProgForBody p i) q ∧
  SatisfiesPostV2 (entryProgForBody p i) q (fun o => o = out)

def Decides (p : Program) (i : DefId) (x : Inputs fmt) (capacity : ScalarVal)
    (policy : Prop) : Prop :=
  ∃ b, (b = true ↔ policy) ∧ Exact p i (x.query capacity)
    (Spec.outcome x.caller x.bytes (.bool b))

theorem required_result {p : Program} {i : DefId} (x : Inputs fmt)
    (h : ∃ out, Spec.required x.required = some out ∧ Exact p i x.required out) :
    Exact p i x.required (Spec.outcome x.caller x.bytes
      (.scalar ⟨.isize, false, BitVec.ofNat 128 x.bytes⟩)) := by
  let ⟨_, he, hr⟩ := h
  rw [← size_eq x]
  exact Option.some.inj he ▸ hr

theorem decide_result {p : Program} {i : DefId} (x : Inputs fmt)
    (capacity : ScalarVal) (rule : Nat → Nat → Nat → Bool) {policy : Prop}
    (iff_rule : rule x.count.bits.toNat x.bytes capacity.bits.toNat = true ↔ policy)
    (h : ∃ out, Spec.decision rule (x.query capacity) = some out ∧
      Exact p i (x.query capacity) out) :
    Decides p i x capacity policy := by
  let ⟨_, he, hr⟩ := h
  refine ⟨_, iff_rule, ?_⟩
  rw [← size_eq x]
  exact Option.some.inj he ▸ hr

theorem leaf_iff (x : Inputs fmt) (capacity : ScalarVal) (raw : Bytes)
    (xs : List Entry) (nonempty : xs ≠ [])
    (widths : ∀ e, e ∈ xs → widthOk fmt.keyWidth e.1 ∧ widthOk fmt.valueWidth e.2)
    (hn : x.count.bits.toNat = xs.length)
    (ha : x.payload.bits.toNat = payloadBytes xs)
    (hz : capacity.bits.toNat = raw.length) :
    Spec.fits x.count.bits.toNat x.bytes capacity.bits.toNat = true ↔
      LeafFits fmt raw xs := by
  unfold Inputs.bytes
  rw [hn, ha, hz]
  exact (fits_iff _ _ _).trans
    ⟨fun h => ⟨nonempty, h.2, widths, h.1⟩, fun h => ⟨h.2.2.2, h.2.1⟩⟩

theorem Decides.returns_true_iff {p : Program} {i : DefId} {x : Inputs fmt}
    {capacity : ScalarVal} {policy : Prop} (h : Decides p i x capacity policy) :
    BehaviorV2 (entryProgForBody p i) (x.query capacity) (.returned ⟨.bool true, x.caller⟩) ↔
      x.bytes < 18446744073709551616 ∧ policy := by
  let ⟨b, rule, run, _, post⟩ := h
  constructor
  · intro yes
    have he := post.2 _ yes
    unfold Spec.outcome at he
    cases Nat.lt_or_ge x.bytes 18446744073709551616 with
    | inl small =>
      rw [ite_true_of small] at he
      cases he
      exact ⟨small, rule.mp rfl⟩
    | inr big =>
      rw [ite_false_of (Nat.not_lt_of_ge big)] at he
      cases he
  · intro ok
    unfold Spec.outcome at run
    rw [ite_true_of ok.1, rule.mpr ok.2] at run
    exact run

-- Instantiate the rules on the captured MIR. These are the same four
-- proofs used by verify, so no new assumption about Rust is needed.
theorem required_bytes (x : Inputs fmt) (hv : ValidEntryArgsV2 body_3 x.required) :
    Exact program 3 x.required (Spec.outcome x.caller x.bytes
      (.scalar ⟨.isize, false, BitVec.ofNat 128 x.bytes⟩)) :=
  required_result x (required_ok.entry.2.2 _ hv).2

theorem fits_page (x : Inputs fmt) (capacity : ScalarVal)
    (hz : capacity.bits.toNat = fmt.pageSize)
    (hv : ValidEntryArgsV2 body_1 (x.query capacity)) :
    Decides program 1 x capacity (x.bytes ≤ fmt.pageSize ∧ x.count.bits.toNat ≤ 65535) :=
  decide_result x capacity Spec.fits (by rw [hz]; exact fits_iff _ _ _)
    (fit_ok.entry.2.2 _ hv).2

-- For a nonempty row with correct column widths, the same decision at
-- the actual allocated length checks the remaining LeafFits conditions.
theorem fits_allocation (x : Inputs fmt) (capacity : ScalarVal) (raw : Bytes)
    (xs : List Entry) (nonempty : xs ≠ [])
    (widths : ∀ e, e ∈ xs → widthOk fmt.keyWidth e.1 ∧ widthOk fmt.valueWidth e.2)
    (hn : x.count.bits.toNat = xs.length)
    (ha : x.payload.bits.toNat = payloadBytes xs)
    (hz : capacity.bits.toNat = raw.length)
    (hv : ValidEntryArgsV2 body_1 (x.query capacity)) :
    Decides program 1 x capacity (LeafFits fmt raw xs) :=
  decide_result x capacity Spec.fits
    (leaf_iff x capacity raw xs nonempty widths hn ha hz) (fit_ok.entry.2.2 _ hv).2

theorem split_required (x : Inputs fmt) (capacity : ScalarVal)
    (hz : capacity.bits.toNat = fmt.pageSize)
    (hv : ValidEntryArgsV2 body_0 (x.query capacity)) :
    Decides program 0 x capacity (NeedsSplit fmt x.count.bits.toNat x.payload.bits.toNat) :=
  decide_result x capacity Spec.split (by rw [hz]; exact split_iff x)
    (split_ok.entry.2.2 _ hv).2

theorem below_merge_threshold (x : Inputs fmt) (capacity : ScalarVal)
    (hz : capacity.bits.toNat = fmt.pageSize)
    (hv : ValidEntryArgsV2 body_2 (x.query capacity)) :
    Decides program 2 x capacity
      (BelowMergeThreshold fmt x.count.bits.toNat x.payload.bits.toNat) :=
  decide_result x capacity Spec.merge
    (by
      rw [hz]
      unfold BelowMergeThreshold
      exact ⟨of_decide_eq_true, decide_eq_true⟩)
    (merge_ok.entry.2.2 _ hv).2

-- After combining two leaves, check their total size against the
-- replacement allocation. A sparse input alone cannot justify the merge.
theorem merge_leaves_of_fit {decode : Decoder} {ord : KeyOrder} {s : Store}
    {p : PageNo} {xs ys : List Entry} {sep raw : Bytes}
    (left : Ascending ord xs) (right : Ascending ord ys)
    (partition : Separates ord xs sep ys)
    (live : s p = some raw) (read : decode raw = some (.leaf (xs ++ ys)))
    (nonempty : xs ++ ys ≠ [])
    (widths : ∀ e, e ∈ xs ++ ys → widthOk fmt.keyWidth e.1 ∧ widthOk fmt.valueWidth e.2)
    (x : Inputs fmt) (capacity : ScalarVal)
    (hn : x.count.bits.toNat = (xs ++ ys).length)
    (ha : x.payload.bits.toNat = payloadBytes (xs ++ ys))
    (hz : capacity.bits.toNat = raw.length)
    (hv : ValidEntryArgsV2 body_1 (x.query capacity))
    (accepted : BehaviorV2 (entryProgForBody program 1) (x.query capacity)
      (.returned ⟨.bool true, x.caller⟩)) :
    WellFormedTree fmt decode ord s (some p) (xs ++ ys) := by
  have h := fits_allocation x capacity raw (xs ++ ys) nonempty widths hn ha hz hv
  exact merge_leaves left right partition live read (h.returns_true_iff.mp accepted).2

end Occupancy

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact split_ok.entry.safe
    | succ i =>
      cases i with
      | zero => injection h with he; subst he; exact fit_ok.entry.safe
      | succ i =>
        cases i with
        | zero => injection h with he; subst he; exact merge_ok.entry.safe
        | succ i =>
          cases i with
          | zero => injection h with he; subst he; exact required_ok.entry.safe
          | succ _ => cases h
  · exact ⟨rfl, as_spec split_ok rfl, as_spec fit_ok rfl, as_spec merge_ok rfl,
      as_spec required_ok rfl⟩

end Proof

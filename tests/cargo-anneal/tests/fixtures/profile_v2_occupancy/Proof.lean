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

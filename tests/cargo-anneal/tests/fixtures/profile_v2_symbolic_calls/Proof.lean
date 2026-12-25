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
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.MirSymExec.V2.ProgramExec Captured

local macro "inputs " "[" binders:Lean.binderIdent* "]" : tactic =>
  `(tactic|
    (apply verify_function rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
     intro _ _ _ _
     repeat ((first | apply ForArgs.uint | apply ForArgs.option); intro _ _)
     apply ForArgs.nil
     rename_i $binders*))

local macro "finish_frame " ret:term " from " mem:term : tactic =>
  `(tactic|
    (apply close_frame $ret <;>
      first | rfl | apply cleanup_now $mem <;> rfl | apply cleanup_one $mem <;> rfl))

theorem none_ok : VerifiedFn program 0 body_0 Spec.isNone := by
  inputs [i _ _ hm o ho]
  refine prove_segment 8 (atReturn (entryProgForBody program i)) rfl fun _ _ h => ?_
  refine borrow_none hm.prefix ho fun _ => ?_
  finish_frame h from hm

theorem twice_ok : VerifiedFn program 1 body_1 Spec.twice := by
  inputs [i _ _ hm x hx]
  refine prove_segment 8 (atReturn (entryProgForBody program i)) rfl fun _ _ h => ?_
  refine ⟨unsigned_ok hx, evalBinOp_mul_unsigned_eq _ hx (by decide), scalar_ok _ _, ?_⟩
  finish_frame h from hm

theorem call_ok : VerifiedFn program 2 body_2 Spec.twice := by
  inputs [_ _ m hm x hx]
  have args := (PlainArgs.nil m).uint hx
  refine prove_segment 6 (reached 1) rfl fun link post h => ?_
  -- The wrapping result never aborts, so the check is constant.
  apply checked_direct (w := .i8) (n := 0) (fuel := 6)
    (ret := scalarResult .i8 (x.toNat * 2)) (result := scalarResult .i8 (x.toNat * 2))
    args (twice_ok.call hm args rfl) h <;>
    first | rfl | exact scalar_ok _ _ | intro mem live _ hr
  finish_frame hr from live

theorem add_ok : VerifiedFn program 3 body_3 Spec.add := by
  inputs [i cm _ hm x hx y hy]
  refine prove_segment 18 (atReturn (entryProgForBody program i))
    (out := checkedSum .isize cm (x.toNat + y.toNat))
    (by rw [checkedSum_eq]; rfl) fun _ _ h => ?_
  refine ⟨unsigned_ok hx, unsigned_ok hy, ?_⟩
  apply finish_add hm.prefix hx hy h
  intro hr
  finish_frame hr from hm

theorem as_spec {i : Nat} {b : Body} {model : Query → Option TerminalOut}
    (h : VerifiedFn program i b model) {name : String} (he : b.identity = name) :
    Spec.exactResult program i name model :=
  ⟨b, h.entry.1, he, fun q hv => (h.entry.2.2 q hv).2⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact none_ok.entry.safe
    | succ i =>
      cases i with
      | zero => injection h with he; subst he; exact twice_ok.entry.safe
      | succ i =>
        cases i with
        | zero => injection h with he; subst he; exact call_ok.entry.safe
        | succ i =>
          cases i with
          | zero => injection h with he; subst he; exact add_ok.entry.safe
          | succ _ => cases h
  · exact ⟨rfl, as_spec none_ok rfl, as_spec twice_ok rfl, as_spec call_ok rfl,
      as_spec add_ok rfl⟩

end Proof

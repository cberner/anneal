-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TxSpec
import TxProgram
import Anneal.MirSymExec.V2.Program.Function
import Anneal.MirSymExec.V2.Program.Checked
import Anneal.MirSymExec.V2.Program.Arguments
import Anneal.MirWp
namespace TxVerify
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.MirSymExec.V2.ProgramExec
open Anneal.InitLemmas
open TxProgram

theorem as_spec {i : Nat} {b : Body} {model : Query → Option TerminalOut}
    (h : VerifiedFn program i b model) {name : String} (he : b.identity = name) :
    TxSpec.exactResult program i name model :=
  ⟨b, h.entry.1, he, fun q hv => (h.entry.2.2 q hv).2⟩

theorem idArg {ts : List MirTy} {goal : List Val → Prop}
    (step : ∀ x : BitVec 128, x.toNat < intWidthModulus .i64 →
      ForArgs ts (fun vs => goal (.tuple [unsigned .i64 x] :: vs))) :
    ForArgs (ty_0 :: ts) goal := by
  apply ForArgs.cons
  intro v h
  let ⟨vs, eq, hs⟩ := checkValV2_struct_iff.mp h
  let ⟨s, rest, hv, valid, empty⟩ := checkValV2List_cons_iff.mp hs
  let ⟨x, he, hx⟩ := unsigned_inv valid
  rw [eq, hv, he, checkValV2List_nil_iff.mp empty]
  exact step x hx

theorem idOk {x : BitVec 128} (h : x.toNat < intWidthModulus .i64) :
    checkValV2 (.tuple [unsigned .i64 x]) ty_0 = true :=
  checkValV2_struct_iff.mpr ⟨_, rfl,
    checkValV2List_cons_iff.mpr ⟨_, _, rfl, unsigned_ok h, rfl⟩⟩

theorem make_ok : VerifiedFn program 0 body_0 TxSpec.make := by
  apply verify_function rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro i cm m hm
  apply ForArgs.uint
  intro x hx
  apply ForArgs.nil
  refine prove_segment 12 (atReturn (entryProgForBody program i)) rfl fun link post h => ?_
  refine ⟨unsigned_ok hx, idOk hx, idOk hx, ?_⟩
  apply close_frame h <;> first | rfl | apply cleanup_now hm <;> rfl

theorem raw_ok : VerifiedFn program 1 body_1 TxSpec.raw := by
  apply verify_function rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro i cm m hm
  apply idArg
  intro x hx
  apply ForArgs.nil
  refine prove_segment 12 (atReturn (entryProgForBody program i)) rfl fun link post h => ?_
  refine ⟨unsigned_ok hx, ?_⟩
  apply close_frame h <;> first | rfl | apply cleanup_now hm <;> rfl

theorem next_ok : VerifiedFn program 2 body_2 TxSpec.succ := by
  apply verify_function rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro i cm m hm
  apply idArg
  intro x hx
  apply ForArgs.nil
  refine prove_segment 16 (atReturn (entryProgForBody program i))
    (out := if x.toNat + 1 < intWidthModulus .i64 then
      .returned ⟨.tuple [TxSpec.val (x.toNat + 1)], cm⟩ else .aborted cm)
    ?_ fun link post h => ?_
  · change (if x.toNat + 1 < intWidthModulus .i64 then _ else _) = _
    split <;> rfl
  refine ⟨unsigned_ok hx, ?_⟩
  apply checked_step (evalBinOp_addWithOverflow_unsigned_eq .i64 hx
    (b₂ := BitVec.ofNat 128 1) (by decide))
  · intro ht
    change x.toNat + 1 < intWidthModulus .i64 at ht
    rw [ite_eq_left ht] at h
    refine ⟨scalar_ok _ _, idOk (fits_pack _ _), idOk (fits_pack _ _), ?_⟩
    have e : TxSpec.val (x.toNat + 1) = scalarResult .i64 (x.toNat + 1) := by
      change _ = unsigned .i64 (pack .i64 (x.toNat + 1))
      unfold pack
      rw [Nat.mod_eq_of_lt ht]
      rfl
    rw [e] at h
    apply close_frame h <;> first | rfl | apply cleanup_now hm <;> rfl
  · intro ht
    change intWidthModulus .i64 ≤ x.toNat + 1 at ht
    rw [ite_eq_right (Nat.not_lt_of_ge ht)] at h
    change post (.aborted (extractCallerMemory cm m))
    rw [hm.prefix.abort]
    exact accepts_abort h

theorem ids : TxSpec.Ids program :=
  ⟨rfl, as_spec make_ok rfl, as_spec raw_ok rfl, as_spec next_ok rfl⟩

theorem increment (n : Nat) (ok : MVCC.fits (n + 1)) :
    TxSpec.Increments program n (n + 1) := by
  have fits := Nat.lt_of_succ_lt ok
  let q : Query := ⟨[.tuple [TxSpec.val n]], ⟨[]⟩⟩
  have valid : ValidEntryArgsV2 body_2 q := by
    refine ⟨rfl, ?_, rfl, rfl, rfl⟩
    change checkArgsMatchV2 [.tuple [TxSpec.val n]] [ty_0] = true
    apply checkArgsMatchV2_cons_iff.mpr
    refine ⟨_, _, rfl, idOk ?_, rfl⟩
    rw [BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le n _) fits
  let ⟨out, eq, beh, _⟩ := (next_ok.entry.2.2 q valid).2
  have small : n < 2 ^ 128 :=
    Nat.lt_trans fits (by decide)
  change (if (BitVec.ofNat 128 n).toNat + 1 < 18446744073709551616 then
    some (.returned ⟨.tuple [TxSpec.val ((BitVec.ofNat 128 n).toNat + 1)], ⟨[]⟩⟩)
    else some (.aborted ⟨[]⟩) : Option TerminalOut) = some out at eq
  unfold MVCC.fits at ok
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, ite_eq_left ok] at eq
  rw [← Option.some.inj eq] at beh
  exact beh

theorem issues : TxSpec.Issues program := fun _ _ =>
  ⟨fun h => increment _ h, fun _ _ h => increment _ h⟩

end TxVerify

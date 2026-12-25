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
import Tree
import Occupancy
import Decode
import PageCodec
import Anneal.MirSymExec.V2.Program.Contract
import Anneal.MirSymExec.V2.Program.Checked
import Anneal.MirSymExec.V2.Program.Arguments
import Anneal.MirSymExec.V2.Program.Tags
import Anneal.MirWp

namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
open Anneal.MirSymExec.V2.ProgramExec
open Anneal.InitLemmas
open Captured

noncomputable abbrev limit := intWidthModulus .isize
noncomputable abbrev uint := MirTy.int .isize false
noncomputable abbrev word := unsigned .isize
noncomputable abbrev opt := MirTy.option uint

theorem page_number : Establishes program 1 body_1 Spec.pageNumber := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have he : q.args = [] := checkArgsMatchV2_nil_iff.mp hq.2.1
  refine ⟨.returned ⟨Spec.word 8, q.callerMem⟩, rfl, ?_⟩
  rw [he]
  apply run_sound (fuel := 2)
  refine ⟨rfl, ?_⟩
  exact congrArg (fun m => TerminalOut.returned ⟨Spec.word 8, m⟩)
    (extractReturnMemoryV2_entry_eq _ hq.1)

-- Retain both the exact natural number and the width proof across each
-- checked MIR operation. The final inequality in each case justifies
-- aborting even when later operations have yet to run.
def HasValue (x : BitVec 128) (n : Nat) : Prop :=
  x.toNat = n ∧ x.toNat < limit

theorem HasValue.congr {x : BitVec 128} {a b : Nat} (h : HasValue x a)
    (e : a = b) : HasValue x b := ⟨h.1.trans e, h.2⟩

theorem packed {z n : Nat} (h : z < limit) (e : z = n) :
    HasValue (pack .isize z) n :=
  ⟨(pack_small h).trans e, fits_pack _ _⟩

theorem add {x y : BitVec 128} {a b : Nat} {goal : Transition → Prop}
    {ok fail : Plan Transition} (hx : HasValue x a) (hy : HasValue y b)
    (yes : HasValue (pack .isize (x.toNat + y.toNat)) (a + b) →
      ok.Holds goal)
    (no : limit ≤ a + b → fail.Holds goal) :
    (checkedTree .isize x y .addWithOverflow (x.toNat + y.toNat)
      (.require (checkValV2 (scalarResult .isize (x.toNat + y.toNat)) uint =
        true) ok) fail).Holds goal := by
  apply checked_step (evalBinOp_addWithOverflow_unsigned_eq _ hx.2 hy.2)
  · intro h
    exact ⟨scalar_ok _ _, yes (packed h (by rw [hx.1, hy.1]))⟩
  · intro h
    rw [hx.1, hy.1] at h
    exact no h

theorem mul {x y : BitVec 128} {a b : Nat} {goal : Transition → Prop}
    {ok fail : Plan Transition} (hx : HasValue x a) (hy : HasValue y b)
    (yes : HasValue (pack .isize (x.toNat * y.toNat)) (a * b) →
      ok.Holds goal)
    (no : limit ≤ a * b → fail.Holds goal) :
    (checkedTree .isize x y .mulWithOverflow (x.toNat * y.toNat)
      (.require (checkValV2 (scalarResult .isize (x.toNat * y.toNat)) uint =
        true) ok) fail).Holds goal := by
  apply checked_step (evalBinOp_mulWithOverflow_unsigned_eq _ hx.2 hy.2)
  · intro h
    exact ⟨scalar_ok _ _, yes (packed h (by rw [hx.1, hy.1]))⟩
  · intro h
    rw [hx.1, hy.1] at h
    exact no h

abbrev bits (n : Nat) := BitVec.ofNat 128 n
theorem one : HasValue (bits 1) 1 := ⟨rfl, by decide⟩
theorem four : HasValue (bits 4) 4 := ⟨rfl, by decide⟩
theorem eight : HasValue (bits 8) 8 := ⟨rfl, by decide⟩
theorem sixteen : HasValue (bits 16) 16 := ⟨rfl, by decide⟩

theorem failure {n : Nat} {cm : CallerMemory}
    (hc : validCallerMemory cm = true) (o : Option Val)
    (large : limit ≤ n) :
    TerminalOut.aborted (extractCallerMemory cm
      (spill (entryMemoryWithCaller cm) opt (.optionVal o)
        (optionLayout .isize))) = Spec.result cm n := by
  unfold Spec.result
  rw [ite_eq_right (show ¬ n < 18446744073709551616 from
    Nat.not_lt_of_ge large)]
  exact congrArg (fun mem => TerminalOut.aborted mem)
    (extract_abort (restored_entry hc) _ _ _)

theorem success {x : BitVec 128} {n : Nat} {cm : CallerMemory}
    {ls : List LocalSlot} (hc : validCallerMemory cm = true) (o : Option Val)
    (hx : HasValue x n)
    (hl : frameLocalAllocIds ls = [(entryMemoryWithCaller cm).nextAllocId]) :
    TerminalOut.returned ⟨word x, extractReturnMemoryV2 cm
      (spill (entryMemoryWithCaller cm) opt (.optionVal o)
        (optionLayout .isize)) ls⟩ = Spec.result cm n := by
  have hsmall : x.toNat < 18446744073709551616 := hx.2
  unfold Spec.result spill
  rw [← hx.1, ite_eq_left hsmall, extract_one_frame hc hl]
  unfold Spec.word
  rw [show BitVec.ofNat 128 x.toNat = x from
    bitVec_eq_of_toNat_eq (bv_toNat_ofNat_of_lt (bv_toNat_lt x))]
  rfl


private theorem variable_key {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> first | rfl | cases h

private theorem fixed {b : Bool} (h : (!b) = false) : b = true := by
  cases b <;> first | rfl | cases h

theorem run_size (cm : CallerMemory) (hc : validCallerMemory cm = true)
    (n a : BitVec 128) (o : Option Val) (hn : n.toNat < limit)
    (ha : a.toNat < limit) (ho : checkValV2 (.optionVal o) opt = true) :
    RunsV2 (entryProgForBody program 0)
      (fun out => out = Spec.result cm
        (Spec.branchSize n.toNat a.toNat o.isSome))
      (enter root 0 body_0 cm (entryMemoryWithCaller cm)
        [word n, word a, .optionVal o]) := by
  have hr := readable_int_option .isize false o ho
  have hf := fresh_entry cm
  have vn : HasValue n n.toNat := ⟨rfl, hn⟩
  have va : HasValue a a.toNat := ⟨rfl, ha⟩
  have headerBound : 8 + 24 * (n.toNat + 1) ≤
      Spec.branchSize n.toNat a.toNat o.isSome :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have child : 24 * (n.toNat + 1) ≤
      Spec.branchSize n.toNat a.toNat o.isSome :=
    Nat.le_trans (Nat.le_add_left _ _) headerBound
  have count : n.toNat + 1 ≤ 24 * (n.toNat + 1) := by
    have h := Nat.mul_le_mul_right (n.toNat + 1) (by decide : 1 ≤ 24)
    rw [Nat.one_mul] at h
    exact h
  apply segment_sound (stop := fun _ => false) (fuel := 92)
  refine ⟨⟨hf, hr⟩, rfl, option_isNone (load_option hf hr rfl rfl) rfl,
    rfl, ?_⟩
  -- Both arms call PageNumber::serialized_size, add the checksum,
  -- multiply by the child count and add the eight-byte header.
  apply splitPath <;> intro hkey <;>
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩ <;>
    refine add eight sixteen ?_ (fun h => False.elim
      (Nat.not_le_of_lt (by decide : 8 + 16 < limit) h)) <;>
    intro perChild <;> refine ⟨unsigned_ok hn, ?_⟩ <;>
    refine add vn one ?_ (fun h => failure hc o
      (Nat.le_trans h (Nat.le_trans count child))) <;>
    intro children <;>
    refine mul perChild children ?_ (fun h =>
      failure hc o (Nat.le_trans h child)) <;>
    intro data <;>
    refine add eight data ?_ (fun h =>
      failure hc o (Nat.le_trans h headerBound)) <;>
    intro head
  · -- Variable-width keys have one u32 end offset per key.
    have eq : 4 * n.toNat = Spec.offsetBytes n.toNat o.isSome := by
      rw [variable_key hkey]
      rfl
    have hd : 8 + 24 * (n.toNat + 1) + 4 * n.toNat ≤
        Spec.branchSize n.toNat a.toNat o.isSome := by
      rw [eq]
      exact Nat.le_add_right _ _
    have final : a.toNat + (8 + 24 * (n.toNat + 1) + 4 * n.toNat) =
        Spec.branchSize n.toNat a.toNat o.isSome := by
      rw [Nat.add_comm, eq]
      rfl
    refine ⟨rfl, unsigned_ok hn, ?_⟩
    refine mul four vn ?_ (fun h => failure hc o
      (Nat.le_trans h (Nat.le_trans (Nat.le_add_left _ _) hd)))
    intro table
    refine add head table ?_ (fun h => failure hc o (Nat.le_trans h hd))
    intro total
    refine ⟨unsigned_ok ha, unsigned_ok total.2, ?_⟩
    refine add va total ?_ (fun h => failure hc o
      (Nat.le_trans h (Nat.le_of_eq final)))
    intro result
    exact success hc o (result.congr final) rfl
  · have final : a.toNat + (8 + 24 * (n.toNat + 1)) =
        Spec.branchSize n.toNat a.toNat o.isSome := by
      rw [Nat.add_comm, fixed hkey]
      rfl
    refine ⟨unsigned_ok ha, unsigned_ok head.2, ?_⟩
    refine add va head ?_ (fun h => failure hc o
      (Nat.le_trans h (Nat.le_of_eq final)))
    intro result
    exact success hc o (result.congr final) rfl

theorem required_ok : Establishes program 0 body_0 Spec.required := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  have h : checkArgsMatchV2 q.args [uint, uint, opt] = true := hq.2.1
  let ⟨_, _, e₀, h₀, t₀⟩ := checkArgsMatchV2_cons_iff.mp h
  let ⟨_, _, e₁, h₁, t₁⟩ := checkArgsMatchV2_cons_iff.mp t₀
  let ⟨_, _, e₂, h₂, ht⟩ := checkArgsMatchV2_cons_iff.mp t₁
  let ⟨n, en, hn⟩ := unsigned_inv h₀
  let ⟨a, ea, ha⟩ := unsigned_inv h₁
  let ⟨o, eo, ho⟩ := option_inv h₂
  have he : q.args = [word n, word a, .optionVal o] := by
    rw [e₀, e₁, e₂, checkArgsMatchV2_nil_iff.mp ht, en, ea, eo]
  refine ⟨Spec.result q.callerMem (Spec.branchSize n.toNat a.toNat o.isSome),
    ?_, ?_⟩
  · unfold Spec.required
    rw [he]
    rfl
  · rw [he]
    exact run_size q.callerMem hq.1 n a o hn ha ho

private theorem measured {b : Body} {q : Query} {n bytes : Nat} {fixed : Bool}
    (hbody : Trusted.MirSemantics.getElem? program.bodies 0 = some b)
    (hq : ValidEntryArgsV2 b q)
    (hd : Spec.dimensions q.args = some (n, bytes, fixed))
    (small : Spec.branchSize n bytes fixed < 18446744073709551616) :
    Spec.Exact program 0 q
      (.returned ⟨Spec.word (Spec.branchSize n bytes fixed), q.callerMem⟩) := by
  injection hbody with eq
  subst eq
  let ⟨_, out, ho, exactOut⟩ := required_ok.2.2 q hq
  unfold Spec.required at ho
  rw [hd] at ho
  change some (Spec.result q.callerMem (Spec.branchSize n bytes fixed)) =
    some out at ho
  unfold Spec.result at ho
  rw [ite_eq_left small] at ho
  cases ho
  exact exactOut

-- An actual serialized branch fits the address space. Its dimensions
-- therefore pick the successful return, including on oversized pages.
theorem data_law : Spec.BranchLaw program := by
  intro c s id pages keys used hb
  let ⟨len, small⟩ := Tree.branch_length hb
  refine ⟨len, ?_⟩
  intro b q hbody hq hd
  rw [len] at small
  rw [len]
  exact measured hbody hq hd small

theorem finish_law : Spec.FinishLaw program := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro c first rest ks count live fits b q hb hq args
  let n := Spec.branchSize ks.length ks.flatten.length c.keyWidth.isSome
  refine ⟨n, measured hb hq args fits, rfl, ?_⟩
  have more : rest.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by
    intro empty
    rw [empty] at count
    exact live (List.eq_nil_of_length_eq_zero count.symm))
  have threshold : n < Nat.div c.pageSize 3 ↔ (n + 1) * 3 ≤ c.pageSize :=
    Nat.le_div_iff_mul_le (by decide : 0 < 3)
  unfold Spec.finishBranch
  rw [more]
  by_cases under : n < Nat.div c.pageSize 3
  · rw [ite_eq_left under, ite_eq_left under, ite_eq_left (threshold.mp under)]
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right under, ite_eq_right under,
      ite_eq_right (fun h => under (threshold.mpr h))]
    exact ⟨rfl, rfl⟩

theorem as_spec {i : Nat} {b : Body} {model : Query → Option TerminalOut}
    (h : Establishes program i b model)
    {name : String} (he : b.identity = name) :
    Spec.Specifies program i name model :=
  ⟨b, h.1, he, fun q hv => (h.2.2 q hv).2⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact required_ok.safe
    | succ i =>
      cases i with
      | zero => injection h with he; subst he; exact page_number.safe
      | succ i =>
        cases i with
        | zero => injection h with he; subst he; exact PageCodec.writer.safe
        | succ i =>
          cases i with
          | zero => injection h with he; subst he; exact PageCodec.reader.safe
          | succ _ => cases h
  · exact ⟨rfl, as_spec required_ok rfl, as_spec page_number rfl,
      data_law, Tree.tree_laws, Tree.branch_laws, Tree.rebalance,
      Tree.packing_law, Tree.endpoint_law, Occupancy.law, Decode.law,
      as_spec PageCodec.writer rfl, as_spec PageCodec.reader rfl,
      PageCodec.codec, finish_law⟩

end Proof

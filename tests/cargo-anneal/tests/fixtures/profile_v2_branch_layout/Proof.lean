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
import Lex
import Map
import Fixed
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

theorem page_number : Establishes program 3 body_3 Spec.pageNumber := by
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

-- Both cursor endpoints carry their entire borrowed byte slice. Keep
-- the original provenance, offset and length through the reborrow.
abbrev bytesTy : MirTy := .slice (.int .i8 false)
abbrev borrowedTy : MirTy := .ref .shared bytesTy

def key (id : Option AllocId) (off len : UInt64) : Val :=
  .slicePtr ⟨id, off, .isize⟩ len

def tagged (i : Nat) (v : Val) : Val := .adtVal i (.tuple [v])

def Readable (cm : CallerMemory) (v : Val) : Prop :=
  refValidInMem (entryMemoryWithCaller cm) .shared bytesTy v = .ok ()

inductive Input (cm : CallerMemory) : List Val → Prop where
  | included {id off len} (h : Readable cm (key id off len)) :
      Input cm [tagged 0 (key id off len)]
  | excluded {id off len} (h : Readable cm (key id off len)) :
      Input cm [tagged 1 (key id off len)]
  | unbounded : Input cm [.adtVal 2 (.tuple [])]

private theorem payload {lay : StructLayout} {v : Val}
    (valid : checkValV2 v (.struct_ lay [borrowedTy]) = true) :
    ∃ id off len, v = .tuple [key id off len] := by
  let ⟨vs, eq, ok⟩ := checkValV2_struct_iff.mp valid
  let ⟨x, xs, vals, first, rest⟩ := checkValV2List_cons_iff.mp ok
  let ⟨p, n, found, width⟩ := checkValV2_slice_u8_inv first
  cases p with
  | mk id off w =>
    change w = .isize at width
    cases width
    refine ⟨id, off, n, ?_⟩
    rw [eq, vals, checkValV2List_nil_iff.mp rest, found]
    rfl

private theorem readable {cm : CallerMemory} {id : Option AllocId}
    {off len : UInt64}
    (h : ((refsValidInMem (entryMemoryWithCaller cm) borrowedTy
        (key id off len) && true) && true) = true) :
    Readable cm (key id off len) := by
  have ok := bool_and_left (bool_and_left h)
  change (match refValidInMem (entryMemoryWithCaller cm) .shared
      bytesTy (key id off len) with
    | .ok () => true
    | .error _ => false) = true at ok
  unfold Readable
  cases he : refValidInMem (entryMemoryWithCaller cm) .shared
      bytesTy (key id off len) with
  | ok u => cases u; rfl
  | error e => rw [he] at ok; cases ok

theorem input {cm : CallerMemory} {args : List Val}
    (typed : checkArgsMatchV2 args [ty_8] = true)
    (valid : refsValidInMemList (entryMemoryWithCaller cm) [ty_8] args =
      true) : Input cm args := by
  let ⟨v, eq, h⟩ := checkArgsMatchV2_singleton_inv typed
  let ⟨i, p, tag, fields⟩ := checkValV2_adtEnum_iff.mp h
  rw [eq, tag] at valid
  rw [eq, tag]
  cases i with
  | zero =>
    have ok : checkValV2 p ty_5 = true := fields
    let ⟨id, off, len, he⟩ := payload ok
    rw [he] at valid
    rw [he]
    exact .included (readable valid)
  | succ i =>
    cases i with
    | zero =>
      have ok : checkValV2 p ty_6 = true := fields
      let ⟨id, off, len, he⟩ := payload ok
      rw [he] at valid
      rw [he]
      exact .excluded (readable valid)
    | succ i =>
      cases i with
      | zero =>
        have ok : checkValV2 p ty_7 = true := fields
        let ⟨vs, same, empty⟩ := checkValV2_struct_iff.mp ok
        rw [same, checkValV2List_nil_iff.mp empty]
        exact .unbounded
      | succ _ => cases fields

private theorem copy_key {tys : List MirTy} {ls : List LocalSlot}
    {m : MemoryState} {p : Place} {v : Val} {tables : List VTableDesc}
    (h : readPlaceV2 tys ls m false p = .ok (borrowedTy, some v, ls, m))
    (ok : refsValidInMem m borrowedTy v = true) :
    evalRvalueV2 tys ls m borrowedTy (.useRetag (.copy p)) tables =
      .ok (v, ls, m) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [h]
  change (if !(refsValidInMem m borrowedTy v) then
    (.error .undefined : RvResult)
    else .ok (v, ls, m)) = _
  rw [ok]
  rfl

private theorem stays {cm : CallerMemory} {id : Option AllocId}
    {off len : UInt64} (h : Readable cm (key id off len))
    {n : Nat} (tag : n = 2 ∨ n = 3) :
    refsStayInCallerMem cm ty_4 (tagged n (key id off len)) = true := by
  unfold Readable at h
  have stay := refsStayInCallerMem_of_refValid h
  cases tag with
  | inl he | inr he => cases he; cases id <;> exact stay

-- One execution proof handles all four arms with a key. The MIR first
-- chooses a block by discriminant, copies the payload field with a retag,
-- and reborrows it. Constructing the result must preserve the same slice.
inductive CursorArm : DefId → Body → Nat → Nat → Prop where
  | lowerInclusive : CursorArm 1 body_1 0 2
  | lowerExclusive : CursorArm 1 body_1 1 3
  | upperInclusive : CursorArm 2 body_2 0 3
  | upperExclusive : CursorArm 2 body_2 1 2

private theorem run_key {cm : CallerMemory} (hc : validCallerMemory cm = true)
    {id : Option AllocId} {off len : UInt64}
    (h : Readable cm (key id off len)) {i : DefId} {b : Body} {x y : Nat}
    (path : CursorArm i b x y) :
    RunsV2 (entryProgForBody program i)
      (fun o => o = .returned ⟨tagged y (key id off len), cm⟩)
      (enter root i b cm (entryMemoryWithCaller cm)
        [tagged x (key id off len)]) := by
  have tag : y = 2 ∨ y = 3 := by
    cases path <;> first | exact .inl rfl | exact .inr rfl
  have hv := stays h tag
  unfold Readable at h
  have valid := refsValidInMem_of_refValid h
  cases path <;> (
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_step (evalStepV2_assign_local
      (cm := cm) (m := entryMemoryWithCaller cm)
      rfl rfl rfl rfl
      (copy_key rfl valid) rfl rfl) ?_
    refine runsV2_step rfl ?_
    refine runsV2_step (evalStepV2_assign_local
      (cm := cm) (m := entryMemoryWithCaller cm)
      rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok (srcMut := .shared) rfl rfl rfl h rfl)
        rfl rfl) ?_
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_step rfl ?_
    refine runsV2_done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl
      rfl rfl rfl rfl hv ?_ ?_ rfl rfl) rfl
    · change (refsValidInMem (entryMemoryWithCaller cm)
        (.ref .shared bytesTy) (key id off len) && true) = true
      rw [valid]
      rfl
    · cases id <;> rfl
  )

theorem lower_bound :
    Establishes program 1 body_1 (Spec.endpoint Spec.lower) := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  cases q with
  | mk args cm =>
    have bound : Input cm args := input hq.2.1 hq.2.2.1
    cases bound with
    | included h => exact ⟨_, rfl, run_key hq.1 h .lowerInclusive⟩
    | excluded h => exact ⟨_, rfl, run_key hq.1 h .lowerExclusive⟩
    | unbounded =>
      refine ⟨.returned ⟨.adtVal 0 (.tuple []), cm⟩, rfl, ?_⟩
      refine runsV2_step rfl ?_
      refine runsV2_step rfl ?_
      refine runsV2_step rfl ?_
      refine runsV2_step rfl ?_
      refine runsV2_step rfl ?_
      exact runsV2_done (evalStepV2_return_entry_ok hq.1 rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem upper_bound :
    Establishes program 2 body_2 (Spec.endpoint Spec.upper) := by
  apply by_entry rfl (by unfold BodyStaticAdmittedV2; decide) (fun _ => rfl)
  intro q hq
  cases q with
  | mk args cm =>
    have bound : Input cm args := input hq.2.1 hq.2.2.1
    cases bound with
    | included h => exact ⟨_, rfl, run_key hq.1 h .upperInclusive⟩
    | excluded h => exact ⟨_, rfl, run_key hq.1 h .upperExclusive⟩
    | unbounded =>
      refine ⟨.returned ⟨.adtVal 1 (.tuple []), cm⟩, rfl, ?_⟩
      refine runsV2_step rfl ?_
      refine runsV2_step rfl ?_
      refine runsV2_step rfl ?_
      refine runsV2_step rfl ?_
      refine runsV2_step rfl ?_
      exact runsV2_done (evalStepV2_return_entry_ok hq.1 rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl

theorem as_spec {i : Nat} {b : Body} {model : Query → Option TerminalOut}
    (h : Establishes program i b model)
    {name : String} (he : b.identity = name) :
    Spec.Specifies program i name model :=
  ⟨b, h.1, he, fun q hv => (h.2.2 q hv).2⟩

theorem verify : UnitTheoremV2 ⟨program, Spec.specs⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i
    · injection h with he; subst he; exact required_ok.safe
    rename_i i
    cases i
    · injection h with he; subst he; exact lower_bound.safe
    rename_i i
    cases i
    · injection h with he; subst he; exact upper_bound.safe
    rename_i i
    cases i
    · injection h with he; subst he; exact page_number.safe
    rename_i i
    cases i
    · injection h with he; subst he; exact PageCodec.writer.safe
    rename_i i
    cases i
    · injection h with he; subst he; exact PageCodec.reader.safe
    rename_i i
    cases i
    · injection h with he; subst he; exact WordCompare.comparator.safe
    rename_i i
    cases i
    · injection h with he; subst he; exact Fixed.branch_cut.safe
    rename_i i
    cases i
    · injection h with he; subst he; exact WordDecode.reader.safe
    rename_i i
    cases i
    · injection h with he; subst he; exact Fixed.width.safe
    rename_i i
    cases i
    · injection h with he; subst he; exact Fixed.default_cut.safe
    cases h
  · have order := WordOrder.law (as_spec WordCompare.comparator rfl)
      (as_spec WordDecode.reader rfl)
    exact ⟨rfl, as_spec required_ok rfl, as_spec page_number rfl,
      data_law, Tree.tree_laws, Tree.branch_laws, Tree.rebalance,
      Tree.packing_law, Tree.endpoint_law, Occupancy.law, Decode.law,
      as_spec PageCodec.writer rfl, as_spec PageCodec.reader rfl,
      PageCodec.codec, finish_law,
      as_spec lower_bound rfl, as_spec upper_bound rfl,
      MapProof.cursor (as_spec lower_bound rfl) MapProof.lower_at,
      MapProof.cursor (as_spec upper_bound rfl) MapProof.upper_at,
      MapProof.map_laws, MapProof.relocation, ByteKeys.byte_law,
      MapProof.walk_law, MapProof.mutation_law, MapProof.access_law,
      as_spec WordCompare.comparator rfl, as_spec WordDecode.reader rfl,
      order, MapProof.separator_law, MapProof.root_law,
      as_spec Fixed.branch_cut rfl, as_spec Fixed.width rfl,
      as_spec Fixed.default_cut rfl,
      Fixed.law (as_spec Fixed.branch_cut rfl) order.2.1⟩

end Proof

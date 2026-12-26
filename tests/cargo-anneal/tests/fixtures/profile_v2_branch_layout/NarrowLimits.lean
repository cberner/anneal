-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NarrowPlanSpec
import Anneal.MirSymExec.V2.Program.Conversion
import Anneal.MirSymExec.V2.Program.Arithmetic
import Init.RCases
import Init.Data.List.Lemmas
import BuilderLimit

namespace Narrow
open Trusted.MirAst Trusted.MirSemantics Spec BuilderBudget

open Anneal.MirWp Anneal.InitLemmas
open Anneal.MirSymExec.V2.ProgramExec

variable {w : IntWidth} {a : Site} {m : MemoryState} {n : Nat}
  {l : AdtEnumLayout} {ok err : StructLayout} {c eid : Nat}

abbrev reason (id : Nat) : EnumTy :=
  ⟨id, .isize, true, .scalar .i8 false, [0, 1, 2, 3, 4, 5]⟩

abbrev failure (c eid : Nat) : MirTy :=
  .struct_ ⟨c, 1, 0, [0]⟩ [.enum (reason eid)]

abbrev returned (l : AdtEnumLayout) (ok err : StructLayout)
    (w : IntWidth) (c eid : Nat) :=
  MirTy.adtEnum l [.struct_ ok [.int w false], .struct_ err [failure c eid]]

def Form (a : Site) :=
  ∃ l ok err c eid, a.err = failure c eid ∧
    a.result = returned l ok err a.width c eid

abbrev exactValue (w : IntWidth) (n : Nat) : Val :=
  .scalar ⟨w, false, BitVec.ofNat 128 n⟩

abbrev bad (eid : Nat) : Val := .tuple [.enumVal (reason eid) 2]

theorem convert (wide : n < 2^64)
    (admitPair : intTryFromPairAdmitted .isize false a.width false = true)
    (ty : a.result = returned l ok err a.width c eid) :
    a.cast m n = .ok (narrowResult a.width (reason eid) n
      (decide (n < intWidthModulus a.width))) m := by
  have fit := Nat.lt_trans wide (by decide : 2^64 < 2^128)
  have bits := bv_toNat_ofNat_of_lt fit
  have enumOk : enumAdmitted (reason eid) = true := by
    change enumAdmitted (reason 0) = true
    rfl
  have ok : (BitVec.ofNat 128 n).toNat < intWidthModulus .isize := by
    rw [bits]; exact wide
  unfold Site.cast Site.convert
  rw [ty, show word n = unsigned .isize (BitVec.ofNat 128 n) from rfl,
    try_unsigned ok admitPair enumOk rfl rfl, bits]

end Narrow

namespace Narrow
open Trusted.MirAst Trusted.MirSemantics Spec BuilderBudget

open Anneal.MirWp Anneal.InitLemmas
open Anneal.MirSymExec.V2.ProgramExec

variable {a : Site} {m : MemoryState} {n : Nat} {l : AdtEnumLayout}
  {ok err : StructLayout} {c eid : Nat}

theorem supported : isSupportedV2DataTy (failure c eid) = true := by
  change isSupportedV2DataTy (failure 0 0) = true
  rfl

theorem failed : checkValV2 (bad eid) (failure c eid) = true := by
  have enumOk : enumAdmitted (reason eid) = true := by
    change enumAdmitted (reason 0) = true
    rfl
  unfold bad failure
  rw [checkValV2, checkValV2List, checkValV2List, checkValV2, checkVal, Val.ty?,
    enumOk]
  change (MirTy.beq (.enum (reason eid)) (.enum (reason eid)) && true) = true
  rw [mirTy_beq_refl]
  rfl

theorem panic (cause : a.err = failure c eid)
    (ty : a.result = returned l ok err a.width c eid) :
    a.unwrap m (.adtVal 1 (.tuple [bad eid])) = .panicked := by
  unfold Site.unwrap Site.extract
  rw [ty, cause]
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, Site.dst, returned]
  simp only [adtResultShapeV2, mirTy_beq_refl, failed, supported]
  rfl

theorem extract (cause : a.err = failure c eid)
    (ty : a.result = returned l ok err a.width c eid)
    (small : n < intWidthModulus a.width) :
    a.unwrap m (.adtVal 0 (.tuple [exactValue a.width n])) =
      .ok (exactValue a.width n) m := by
  have valid : checkValV2 (exactValue a.width n) (.int a.width false) = true :=
    unsigned_ok (Nat.lt_of_le_of_lt (Nat.mod_le _ _) small)
  unfold Site.unwrap Site.extract
  rw [ty, cause]
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, Site.dst, returned]
  simp only [adtResultShapeV2, mirTy_beq_refl, valid, supported]
  rfl

end Narrow

namespace Narrow
open Trusted.MirAst Trusted.MirSemantics Spec BuilderBudget

open Anneal.MirWp Anneal.InitLemmas
open Anneal.MirSymExec.V2.ProgramExec

variable {a : Site} {m : MemoryState} {n : Nat} {l : AdtEnumLayout}
  {ok err : StructLayout} {c eid : Nat}

theorem denied (panic : a.Panics n) : ¬a.Returns n := by
  intro yes
  obtain ⟨m, r, v, m', m'', x, y⟩ := yes
  obtain ⟨e, first, second⟩ := panic m
  rw [first] at x
  cases x
  rw [second] at y
  cases y

theorem assess (calls : a.Calls) (form : Form a)
    (pair : intTryFromPairAdmitted .isize false a.width false = true) :
    a.Checks (intWidthModulus a.width) := by
  obtain ⟨l, ok, err, c, eid, cause, ty⟩ := form
  refine ⟨calls, ?_⟩
  intro n wide
  have exactOk : n < intWidthModulus a.width → a.Exact n := by
    intro small m
    refine ⟨?_, extract cause ty small⟩
    rw [convert wide pair ty, narrowResult, decide_eq_true small,
      scalarResult, Nat.mod_eq_of_lt small]
    rfl
  have overflow : intWidthModulus a.width ≤ n → a.Panics n := by
    intro large m
    refine ⟨bad eid, ?_, panic cause ty⟩
    rw [convert wide pair ty, narrowResult, decide_eq_false (Nat.not_lt_of_ge large)]
    rfl
  refine ⟨⟨fun h => Nat.lt_of_not_ge (fun big => denied (overflow big) h), ?_⟩,
    exactOk, overflow⟩
  intro small
  exact ⟨.empty, _, _, _, _, exactOk small .empty⟩

end Narrow

namespace Narrow
open Trusted.MirAst Trusted.MirSemantics Spec BuilderBudget

-- Check both MIR edges, including the type of the temporary moved
-- into unwrap. The layout ids may differ between crate captures.
theorem leafCountChecks : leafCount.Checks 65536 :=
  assess (a := leafCount) ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩
    ⟨_, _, _, _, _, rfl, rfl⟩ rfl

theorem keyEndChecks : keyEnd.Checks 4294967296 :=
  assess (a := keyEnd) ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩
    ⟨_, _, _, _, _, rfl, rfl⟩ rfl

theorem valueEndChecks : valueEnd.Checks 4294967296 :=
  assess (a := valueEnd) ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩
    ⟨_, _, _, _, _, rfl, rfl⟩ rfl

theorem branchCountChecks : branchCount.Checks 65536 :=
  assess (a := branchCount) ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩
    ⟨_, _, _, _, _, rfl, rfl⟩ rfl

theorem branchEndChecks : branchEnd.Checks 4294967296 :=
  assess (a := branchEnd) ⟨rfl, rfl, rfl, rfl, _, rfl, rfl, rfl⟩
    ⟨_, _, _, _, _, rfl, rfl⟩ rfl

theorem calls : Calls :=
  ⟨leafCountChecks, keyEndChecks, valueEndChecks, branchCountChecks, branchEndChecks⟩

variable {n cap : Nat} {a : Site} {x : Check} {ts us : List Check}
  {p q r : Prop} {w : Option Nat}

def Ready (ts : List Check) :=
  ∀ x, x ∈ ts → x.2 < 2^64 ∧ ∃ n, x.1.Checks n

def Covers (ts : List Check) (p : Prop) := Ready ts ∧ (Pass ts ↔ p)

theorem exactAll (ready : Ready ts) (pass : Pass ts) : Clean ts := by
  intro x m
  obtain ⟨wide, _, law⟩ := ready x m
  have h := law.2 _ wide
  exact h.2.1 (h.1.mp (pass x m))

theorem check (ready : Ready ts) : Checked ts := by
  induction ts with
  | nil => exact .inl (fun _ m => nomatch m)
  | cons x ts ih =>
    obtain ⟨room, n, law⟩ := ready x (.head _)
    have chosen := law.2 _ room
    cases Nat.lt_or_ge x.2 n with
    | inr big => exact .inr ⟨[], x, ts, rfl, (fun _ m => nomatch m), chosen.2.2 big⟩
    | inl narrow =>
      have add : ∀ ys, Clean ys → Clean (x :: ys) := by
        intro ys good z m
        cases m with
        | head => exact chosen.2.1 narrow
        | tail _ h => exact good z h
      cases ih (fun y m => ready y (.tail _ m)) with
      | inl ok => exact .inl (add ts ok)
      | inr stopped =>
        obtain ⟨before, y, after, rfl, head, endAt⟩ := stopped
        exact .inr ⟨x :: before, y, after, rfl, add _ head, endAt⟩

theorem Covers.result (h : Covers ts p) : Result ts p :=
  ⟨fun _ m => (h.1 _ m).1, check h.1, h.2, fun ok => exactAll h.1 (h.2.mpr ok)⟩

theorem Covers.transport (h : Covers ts p) (eq : p ↔ q) : Covers ts q :=
  ⟨h.1, h.2.trans eq⟩

theorem Covers.append (l : Covers ts p) (r : Covers us q) :
    Covers (ts ++ us) (p ∧ q) := by
  refine ⟨fun x m => (List.mem_append.mp m).elim (l.1 x) (r.1 x), ?_⟩
  constructor
  · intro h
    exact ⟨l.2.mp (fun _ m => h _ (List.mem_append.mpr (.inl m))),
      r.2.mp (fun _ m => h _ (List.mem_append.mpr (.inr m)))⟩
  intro h x m
  exact (List.mem_append.mp m).elim (l.2.mpr h.1 x) (r.2.mpr h.2 x)

theorem single (code : a.Checks cap) (room : n < 2^64) :
    Covers [(a,n)] (n < cap) := by
  refine ⟨?_, ?_⟩
  · intro x m
    cases List.eq_of_mem_singleton m
    exact ⟨room, cap, code⟩
  constructor
  · exact fun h => (code.2 _ room).1.mp (h _ (.head _))
  intro h x m
  cases List.eq_of_mem_singleton m
  exact (code.2 _ room).1.mpr h

theorem endSlot (w : Option Nat) (code : a.Checks 4294967296) (room : n < 2^64) :
    Covers (field w a n) (w = none → n < 4294967296) := by
  cases w with
  | none => exact (single code room).transport ⟨fun h _ => h, fun h => h rfl⟩
  | some n =>
    exact ⟨(fun _ m => nomatch m), (fun _ h => nomatch h), fun _ _ m => nomatch m⟩

end Narrow

namespace Narrow
open Trusted.MirAst Trusted.MirSemantics Spec BuilderBudget

variable {c : Config} {xs : List Entry} {k v : Nat} {x : Check}

theorem leafFields (ne : xs ≠ [])
    (kw : k + (xs.map Prod.fst).flatten.length < 2^64)
    (vw : v + (xs.map Prod.snd).flatten.length < 2^64) :
    Covers (entries c k v xs)
      ((c.keyWidth = none → k + (xs.map Prod.fst).flatten.length < 4294967296) ∧
       (c.valueWidth = none → v + (xs.map Prod.snd).flatten.length < 4294967296)) := by
  induction xs generalizing k v with
  | nil => exact False.elim (ne rfl)
  | cons x xs ih =>
    rw [List.map_cons, List.flatten_cons, List.length_append, ← Nat.add_assoc] at kw vw
    rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatten_cons,
      List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc,
      entries]
    have prevK := Nat.le_add_right (k + x.1.length) (xs.map Prod.fst).flatten.length
    have prevV := Nat.le_add_right (v + x.2.length) (xs.map Prod.snd).flatten.length
    have key := endSlot c.keyWidth keyEndChecks (Nat.lt_of_le_of_lt prevK kw)
    have val := endSlot c.valueWidth valueEndChecks (Nat.lt_of_le_of_lt prevV vw)
    cases xs with
    | nil =>
      rw [entries, List.append_nil]
      exact key.append val
    | cons y ys =>
      have rest := ih (fun h => nomatch h) kw vw
      refine (key.append (val.append rest)).transport ⟨fun h => h.2.2, ?_⟩
      intro h
      exact ⟨fun e => Nat.lt_of_le_of_lt prevK (h.1 e),
        fun e => Nat.lt_of_le_of_lt prevV (h.2 e), h⟩

theorem leaf : LeafLaw := by
  intro c xs live count size
  have head := single leafCountChecks count
  have value := size
  unfold leafSize payload at value
  rw [← Nat.add_assoc] at value
  have key := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) value
  have tail := leafFields (c := c) live key value
  refine ((head.append tail).transport ?_).result
  unfold LeafEnds leafSize payload
  rw [← Nat.add_assoc]
  exact ⟨fun h => ⟨Nat.le_of_lt_succ h.1, h.2⟩, fun h => ⟨Nat.lt_succ_of_le h.1, h.2⟩⟩

end Narrow

namespace Narrow
open Trusted.MirAst Trusted.MirSemantics Spec BuilderBudget

variable {c : Config} {ks : List Bytes} {k : Nat} {x : Check}

-- The last absolute end bounds every earlier one, even if empty
-- fields repeat an end and even if the column has a nonzero base.
theorem branchFields (ne : ks ≠ []) (wide : k + ks.flatten.length < 2^64) :
    Covers (keys c k ks) (c.keyWidth = none → k + ks.flatten.length < 4294967296) := by
  induction ks generalizing k with
  | nil => exact False.elim (ne rfl)
  | cons x ks ih =>
    rw [List.flatten_cons, List.length_append, ← Nat.add_assoc] at wide ⊢
    have early := Nat.le_add_right (k + x.length) ks.flatten.length
    have head := endSlot c.keyWidth branchEndChecks (Nat.lt_of_le_of_lt early wide)
    rw [keys]
    cases ks with
    | nil =>
      rw [keys, List.append_nil]
      exact head
    | cons y ys =>
      have rest := ih (fun h => nomatch h) wide
      exact (head.append rest).transport
        ⟨fun h => h.2, fun h => ⟨fun eq => Nat.lt_of_le_of_lt early (h eq), h⟩⟩

theorem branch : BranchLaw := by
  intro c ks live count size
  have head := single branchCountChecks count
  have tail := branchFields (c := c) live
    (k := BranchBuild.dataStart c.keyWidth ks.length) size
  exact ((head.append tail).transport
    ⟨fun h => ⟨Nat.le_of_lt_succ h.1, h.2⟩, fun h => ⟨Nat.lt_succ_of_le h.1, h.2⟩⟩).result

end Narrow

namespace Narrow
open Trusted.MirAst Trusted.MirSemantics Spec BuilderBudget

variable {c : Config} {xs : List Entry} {ks : List Bytes} {k n : Nat}
  {x : Check} {p : Prop}

theorem law : Law := ⟨calls, leaf, branch⟩

theorem capacity {p : Page} {bs : Bytes} (grant : Buffer c p bs n) :
    n < 2^64 :=
  Nat.lt_trans (Nat.lt_of_le_of_lt grant.room grant.slice) (by decide)

theorem leafLimit {p : Page} {bs : Bytes} (grant : Buffer c p bs (leafSize c xs))
    (ok : LeafSuccess c xs) (many : 1 < xs.length) (big : c.pageSize < leafSize c xs) :
    LeafEnds c xs := by
  have ne := List.length_pos_iff.mp (Nat.lt_trans (by decide : 0 < 1) many)
  have size := capacity grant
  unfold leafSize payload at size
  rw [← Nat.add_assoc] at size
  have key := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) size
  have done := (leafFields (c := c) ne key size).2.mp
    (fun x m => ok many big x (.tail _ m))
  unfold LeafEnds leafSize payload
  rw [← Nat.add_assoc]
  exact done

theorem branchLimit (base : c.pageSize < 4294967296)
    (small : BranchBuild.size c.keyWidth ks < 2^64)
    (ok : BranchSuccess c ks) (many : 1 < ks.length) : BranchEnds c ks := by
  cases Nat.lt_or_ge c.pageSize (BranchBuild.size c.keyWidth ks) with
  | inr regular => exact fun _ => Nat.lt_of_le_of_lt regular base
  | inl big =>
    have ne := List.length_pos_iff.mp (Nat.lt_trans (by decide : 0 < 1) many)
    exact (branchFields (c := c) (k := BranchBuild.dataStart c.keyWidth ks.length)
      ne small).2.mp (fun x m => ok many big x (.tail _ m))

end Narrow

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Word
public import Anneal.MirSymExec.V2

@[expose] public section

/-!
# Checking straight-line unsigned arithmetic

Use `proveIn` with a captured program, or `prove` for a standalone body.
Both reduce a symbolic return tree to an equality between word expressions.
Every computed intermediate comes with its evaluation proof. An unsupported
expression, a non-return leaf or an undischarged obligation produces `none`.
No instruction or obligation can be ignored to make a proof succeed.
-/
namespace Anneal.WordProof

open Trusted.MirAst Trusted.MirSemantics Anneal.Word Anneal.MirSymExec.V2
open Anneal.MirWp Anneal.Core

/-- A computed value together with the fact it certifies. -/
structure Certified {α : Type} (p : α → Prop) where
  value : α
  proof : p value

noncomputable abbrev args (xs : List U64) : List Val := xs.map (val .i64)

abbrev Eval (xs : List U64) (m : MemoryState) (sv : SymValV2) (w : IntWidth)
    (x : Bits w) : Prop := sv.evalFrom (args xs) m = some (val w x)

abbrev Result (xs : List U64) (m : MemoryState) (sv : SymValV2) (w : IntWidth) :=
  Option (Certified (Eval xs m sv w))

theorem arg_ok (xs : List U64) (i : Nat) (x : U64)
    (h : Trusted.MirSemantics.getElem? xs i = some x) :
    Trusted.MirSemantics.getElem? (args xs) i = some (val .i64 x) := by
  induction xs generalizing i with
  | nil => cases h
  | cons a rest ih =>
    cases i with
    | zero => cases h; rfl
    | succ j => exact ih j h

theorem literal_ok (w : IntWidth) (k : U128)
    (h : k.toNat < Nat.pow 2 (8 * w.byteSize)) :
    Val.scalar ⟨w, false, k⟩ = val w (BitVec.ofNat _ k.toNat) := by
  have he : bvZeroExtend 128 (BitVec.ofNat (8 * w.byteSize) k.toNat) = k := by
    apply BitVec.eq_of_toNat_eq
    unfold bvZeroExtend
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      InitLemmas.nat_mod_eq_of_lt h, InitLemmas.nat_mod_eq_of_lt k.isLt]
  unfold val bvToScalar
  rw [he]

variable {xs : List U64} {m : MemoryState} {a b : SymValV2} {w : IntWidth}

theorem binary_ok {op : BinOp} {x y z : Bits w}
    (ha : Eval xs m a w x) (hb : Eval xs m b w y)
    (hop : evalBinOp op (val w x) (val w y) = .ok (val w z)) :
    Eval xs m (.binOp op a b) w z := by
  unfold Eval at ha hb
  unfold Eval
  rw [SymValV2.evalFrom_binOp, ha, hb]
  dsimp only [valBinOp?]
  rw [hop]

noncomputable def binary (x : Certified (Eval xs m a w))
    (y : Certified (Eval xs m b w)) : ∀ op : BinOp, Result xs m (.binOp op a b) w
  | .add => some ⟨_, binary_ok x.proof y.proof (eval_add w _ _)⟩
  | .sub => some ⟨_, binary_ok x.proof y.proof (eval_sub w _ _)⟩
  | .mul => some ⟨_, binary_ok x.proof y.proof (eval_mul w _ _)⟩
  | .bitXor => some ⟨_, binary_ok x.proof y.proof (eval_bitXor w _ _)⟩
  | .shr => some ⟨_, binary_ok x.proof y.proof (eval_shr w w _ _)⟩
  | .shl => some ⟨_, binary_ok x.proof y.proof (eval_shl w w _ _)⟩
  | _ => none

theorem shift_ok {x : Bits w} (ha : Eval xs m a w x) (k : U128)
    (hk : k.toNat < intWidthHalfModulus .i32) :
    Eval xs m (.binOp .shr a (.conc (.scalar ⟨.i32, true, k⟩))) w (shr x k.toNat) := by
  unfold Eval at ha
  unfold Eval
  rw [SymValV2.evalFrom_binOp, ha, SymValV2.evalFrom_conc]
  dsimp only [valBinOp?]
  rw [eval_shr_i32 w x k hk]

theorem narrow_ok {x : U128} (ha : Eval xs m a .i128 x) :
    Eval xs m (.intCast (.int .i64 false) a) .i64 (low x) := by
  unfold Eval at ha
  unfold Eval
  rw [SymValV2.evalFrom_intCast, ha]
  dsimp only [valIntCast?]
  rw [eval_low]

abbrev from64 := CoreCallOp.intFrom .i64 false .i128 false
abbrev u64 := MirTy.int .i64 false
abbrev u128 := MirTy.int .i128 false

theorem from_ok {x : U64} (ha : Eval xs m a .i64 x) :
    symObligationHoldsV2From (args xs) m
      (.coreCallReturns .entry from64 [a] [u64] u128) ∧
    Eval xs m (.coreCall .entry from64 [a] [u64] u128) .i128 (widen x) := by
  apply SymValV2.coreCall_returns (ms := m) (vs := [val .i64 x]) rfl
  · dsimp only [evalSymValsV2From, List.foldr]
    unfold Eval at ha
    rw [ha]
  · exact coreCallOutcome_ok_of_primitive m (eval_widen x)

abbrev Reducer (xs : List U64) (m : MemoryState) :=
  ∀ (sv : SymValV2) (w : IntWidth), Result xs m sv w

noncomputable def step (recur : Reducer xs m) : Reducer xs m
  | .arg i, .i64 =>
    match h : Trusted.MirSemantics.getElem? xs i with
    | some x => some ⟨x, arg_ok xs i x h⟩
    | none => none
  | .conc (.scalar ⟨.i64, false, k⟩), .i64 =>
    if h : k.toNat < Nat.pow 2 64 then
      some ⟨_, congrArg some (literal_ok .i64 k h)⟩
    else none
  | .binOp .shr a (.conc (.scalar ⟨.i32, true, k⟩)), w =>
    match recur a w with
    | some x =>
      if h : k.toNat < intWidthHalfModulus .i32 then
        some ⟨_, shift_ok x.proof k h⟩
      else none
    | none => none
  | .binOp op a b, w =>
    match recur a w, recur b w with
    | some x, some y => binary x y op
    | _, _ => none
  | .intCast (.int .i64 false) a, .i64 =>
    match recur a .i128 with
    | some x => some ⟨_, narrow_ok x.proof⟩
    | none => none
  | .coreCall .entry (.intFrom .i64 false .i128 false) [a] [.int .i64 false]
      (.int .i128 false), .i128 =>
    match recur a .i64 with
    | some x => some ⟨_, (from_ok x.proof).2⟩
    | none => none
  | _, _ => none

noncomputable def reduce (xs : List U64) (m : MemoryState) (fuel : Nat) : Reducer xs m :=
  Nat.rec (motive := fun _ => Reducer xs m) (fun _ _ => none)
    (fun _ ih => step ih) fuel

/-- The obligation checker returns proof evidence only on success. -/
structure Evidence (P : Prop) : Type where
  proof : P

noncomputable def discharge (r : Reducer xs m) :
    ∀ o : SymObligationV2, Option (Evidence (symObligationHoldsV2From (args xs) m o))
  | .checkVal sv (.int w false) =>
    match r sv w with
    | some x => some ⟨⟨_, x.proof, Word.check w x.value⟩⟩
    | none => none
  | .coreCallReturns .entry (.intFrom .i64 false .i128 false) [a]
      [.int .i64 false] (.int .i128 false) =>
    match r a .i64 with
    | some x => some ⟨(from_ok x.proof).1⟩
    | none => none
  | _ => none

noncomputable def dischargeAll (r : Reducer xs m) (obs : List SymObligationV2) :
    Option (Evidence (symObligationsHoldV2From (args xs) m obs)) :=
  List.rec (motive := fun os =>
      Option (Evidence (symObligationsHoldV2From (args xs) m os)))
    (some ⟨True.intro⟩)
    (fun o _ ih =>
      match discharge r o, ih with
      | some h, some hs => some ⟨⟨h.proof, hs.proof⟩⟩
      | _, _ => none) obs

/-- A standalone test program with the default panic configuration. -/
def program (body : Body) : Program :=
  { bodies := [body], pointerWidthBits := 64, mirProfileVersion := 2, scope := .unit }

noncomputable def query (xs : List U64) (cm : CallerMemory) : Query :=
  { args := args xs, callerMem := cm }

noncomputable def output (cm : CallerMemory) (x : U64) : TerminalOut :=
  .returned ⟨val .i64 x, cm⟩

abbrev HoldsIn (p : Program) (xs : List U64) (cm : CallerMemory) (t : SymTreeV2)
    (x : U64) : Prop :=
  SymTreeHoldsV2 p (query xs cm) (fun o => o = output cm x)
    (fun _ _ _ => False) (fun _ _ _ _ _ _ => False) t

noncomputable def certifyIn (p : Program) (xs : List U64) (cm : CallerMemory)
    (hc : validCallerMemory cm = true) (fuel : Nat) :
    ∀ t : SymTreeV2, Option (Certified (HoldsIn p xs cm t))
  | .ret (.int .i64 false) sv obs .entry =>
    let m := entryMemoryWithCaller cm
    let r := reduce xs m fuel
    match r sv .i64, dischargeAll r obs with
    | some x, some ho =>
      some ⟨x.value, ho.proof, m, val .i64 x.value, rfl, x.proof, rfl, rfl,
        by rw [show (query xs cm).callerMem = cm from rfl, extractCallerMemory_entry cm hc]; rfl⟩
    | _, _ => none
  | _ => none

abbrev Holds (body : Body) (xs : List U64) (cm : CallerMemory) (t : SymTreeV2)
    (x : U64) : Prop := HoldsIn (program body) xs cm t x

noncomputable def certify (body : Body) (xs : List U64) (cm : CallerMemory)
    (hc : validCallerMemory cm = true) (fuel : Nat) :
    ∀ t : SymTreeV2, Option (Certified (Holds body xs cm t)) :=
  certifyIn (program body) xs cm hc fuel

theorem unary (b : Body) (x : U64) (cm : CallerMemory) (hc : validCallerMemory cm = true)
    (hp : (b.locals.drop 1).take b.argumentCount = [u64]) :
    ValidEntryArgsV2 b (query [x] cm) := by
  unfold ValidEntryArgsV2
  rw [hp]
  refine ⟨hc, ?_, rfl, rfl, ?_⟩
  · change (checkValV2 (val .i64 x) u64 && true) = true
    rw [u64, Word.check .i64 x]
    rfl
  · rfl

theorem binaryArgs (b : Body) (x y : U64) (cm : CallerMemory) (hc : validCallerMemory cm = true)
    (hp : (b.locals.drop 1).take b.argumentCount = [u64, u64]) :
    ValidEntryArgsV2 b (query [x, y] cm) := by
  unfold ValidEntryArgsV2
  rw [hp]
  refine ⟨hc, ?_, rfl, rfl, ?_⟩
  · change (checkValV2 (val .i64 x) u64 && (checkValV2 (val .i64 y) u64 && true)) = true
    rw [u64, Word.check .i64 x, Word.check .i64 y]
    rfl
  · rfl

theorem in_bounds (ys : List Val) (k : Nat) (h : k < ys.length) :
    ∃ v, Trusted.MirSemantics.getElem? ys k = some v := by
  induction ys generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero k h)
  | cons a rest ih =>
    cases k with
    | zero => exact ⟨a, rfl⟩
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

/-- An exact normal return, including preservation of caller memory. -/
def ReturnsIn (p : Program) (xs : List U64) (cm : CallerMemory) (y : U64) : Prop :=
  let q := query xs cm
  WellFormedV2 p q ∧ BehaviorV2 p q (output cm y) ∧
    SatisfiesPostV2 p q (fun o => o = output cm y)

/-- Execute the body selected by the program. An absent entry fails before
symbolic execution. Only a certified return yields a candidate word. -/
noncomputable def computeIn (p : Program) (xs : List U64) (cm : CallerMemory)
    (hc : validCallerMemory cm = true) (fuel : Nat) : Option U64 :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => none
  | some body =>
    match symExecTreeV2 body SymCutConfigV2.empty fuel (initSymFrameV2 p.entryDefId body) [] with
    | .error _ => none
    | .ok t =>
      match certifyIn p xs cm hc fuel t with
      | none => none
      | some c => some c.value

/-- Check the exact entry and configuration in `p`. To start at a different
body of a multi-body capture, use `entryProgForBody Captured.program id`.
Use `rfl` for the final goal when the spec is in word normal form. -/
theorem proveIn {p : Program} {body : Body} {xs : List U64} {cm : CallerMemory} {y : U64}
    (fuel : Nat)
    (hb : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hv : ValidEntryArgsV2 body (query xs cm))
    (ha : BodyStaticAdmittedV2 p body = true)
    (hn : tyListHasRawPtrV2 ((body.locals.drop 1).take body.argumentCount) = false)
    (hl : (args xs).length = body.argumentCount)
    (h : computeIn p xs cm hv.1 fuel = some y) :
    ReturnsIn p xs cm y := by
  unfold computeIn at h
  rw [hb] at h
  dsimp only at h
  cases he : symExecTreeV2 body SymCutConfigV2.empty fuel
      (initSymFrameV2 p.entryDefId body) [] with
  | error _ => rw [he] at h; cases h
  | ok t =>
    rw [he] at h
    dsimp only at h
    cases hc : certifyIn p xs cm hv.1 fuel t with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      cases h
      exact symExecV2_exact_of_tree
        (p := p) (defId := p.entryDefId) (body := body) (out := output cm c.value)
        (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
        hb ha hv hn (fun k hk => in_bounds (args xs) k (by rw [hl]; exact hk)) he
        (fun _ _ _ f => False.elim f) (fun _ _ _ _ _ _ f => False.elim f) c.proof

/-- Standalone body version of `ReturnsIn`. -/
def Returns (body : Body) (xs : List U64) (cm : CallerMemory) (y : U64) : Prop :=
  ReturnsIn (program body) xs cm y

noncomputable def compute (body : Body) (xs : List U64) (cm : CallerMemory)
    (hc : validCallerMemory cm = true) (fuel : Nat) : Option U64 :=
  computeIn (program body) xs cm hc fuel

/-- Use `rfl` for the final goal when the spec is in word normal form.
Otherwise rewrite it using the arithmetic identities in `Anneal.BitVec`.
Inspect `symExecTreeV2` first if `compute` gives `none`. -/
theorem prove {body : Body} {xs : List U64} {cm : CallerMemory} {y : U64}
    (fuel : Nat) (hv : ValidEntryArgsV2 body (query xs cm))
    (ha : BodyStaticAdmittedV2 (program body) body = true)
    (hn : tyListHasRawPtrV2 ((body.locals.drop 1).take body.argumentCount) = false)
    (hl : (args xs).length = body.argumentCount)
    (h : compute body xs cm hv.1 fuel = some y) :
    Returns body xs cm y :=
  proveIn (p := program body) fuel rfl hv ha hn hl h

end Anneal.WordProof

end

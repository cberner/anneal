-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Init.Core
public import Init.SimpLemmas
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.FixedWidth.Mir
public import Anneal.MirSymExec.V2

public section

/-!
# Straight-Line Integer Proofs (`Anneal.FixedWidth.Exec`)

Proof automation for functions whose MIR is straight-line wrapping and
bitwise integer code over `u64`/`u128`, such as xxh3's mixers. Such a body
symbolically executes to one `.ret` leaf; verifying it means discharging the
leaf's side obligations and evaluating its return value. With this module
both are a plain `simp`:

```lean
theorem f_verified (q : Query) (hv : ValidEntryArgsV2 fBody q) :
    ∃ x : U64, q.args = [u64 x] ∧
      WellFormedV2 (mkCanaryProg fBody) q ∧
      BehaviorV2 (mkCanaryProg fBody) q (.returned ⟨u64 (f x), q.callerMem⟩) ∧
      SatisfiesPostV2 (mkCanaryProg fBody) q
        (fun o => o = .returned ⟨u64 (f x), q.callerMem⟩) := by
  let ⟨x, ha⟩ := args_u64_of_checkArgs hv.2.1
  refine ⟨x, ha, verify_int_return (p := mkCanaryProg fBody) (defId := 0)
    (fuel := 40) rfl (by decide) hv rfl ha (Nat.le_refl _) rfl ?_ ?_⟩ <;>
    simp [f]
```

`verify_int_return` takes the tree as computed (`rfl`) and leaves two goals,
the leaf's obligations and its return value. The `@[simp]` lemmas here and
in `Anneal.FixedWidth.Mir` rewrite each into the `Anneal.FixedWidth`
vocabulary. When `simp` cannot finish, the residual goal says what is left:
an equation between vocabulary terms (the specification and the code
disagree, or need an algebraic lemma), or a `valBinOp?`, `valIntCast?` or
`execCoreCallOpWithMemOutcome` that no lemma evaluates (an operation or type
outside the vocabulary).

Every lemma here is proved by rewriting rather than `rfl`, for the reason
given in `Anneal.FixedWidth.Mir`: `simp` would otherwise apply it as a
definitional step that the kernel re-checks by evaluating.
-/

namespace Anneal.FixedWidth

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirSymExec.V2

/-! ## Arguments -/

/-- A query whose argument types check against `[u64]` passes one `u64`. -/
theorem args_u64_of_checkArgs {args : List Val}
    (h : checkArgsMatchV2 args [u64Ty] = true) : ∃ x, args = [u64 x] := by
  let ⟨a, ha, hca⟩ := checkArgsMatchV2_singleton_inv h
  let ⟨x, hx⟩ := exists_u64_of_checkValV2 hca
  exact ⟨x, ha.trans (congrArg (fun v => [v]) hx)⟩

/-- A query whose argument types check against `[u64, u64]` passes two. -/
theorem args_u64_u64_of_checkArgs {args : List Val}
    (h : checkArgsMatchV2 args [u64Ty, u64Ty] = true) :
    ∃ x y, args = [u64 x, u64 y] := by
  let ⟨a, b, hab, hca, hcb⟩ := checkArgsMatchV2_pair_inv h
  let ⟨x, hx⟩ := exists_u64_of_checkValV2 hca
  let ⟨y, hy⟩ := exists_u64_of_checkValV2 hcb
  refine ⟨x, y, ?_⟩
  rw [hab, hx, hy]

theorem args_u64_u64_u64_of_checkArgs {args : List Val}
    (h : checkArgsMatchV2 args [u64Ty, u64Ty, u64Ty] = true) :
    ∃ x y z, args = [u64 x, u64 y, u64 z] := by
  let ⟨a, rest, hEq, hca, hRest⟩ := checkArgsMatchV2_cons_iff.1 h
  let ⟨x, hx⟩ := exists_u64_of_checkValV2 hca
  let ⟨y, z, hyz⟩ := args_u64_u64_of_checkArgs hRest
  refine ⟨x, y, z, ?_⟩
  rw [hEq, hx, hyz]

/-- Every index below a list's length is in bounds. -/
theorem getElem?_isSome_of_lt : ∀ (l : List Val) (k : Nat), k < l.length →
    ∃ v, Trusted.MirSemantics.getElem? l k = some v
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | v :: _, 0, _ => ⟨v, rfl⟩
  | _ :: vs, k + 1, h =>
    getElem?_isSome_of_lt vs k (Nat.lt_of_succ_lt_succ h)

/-- The argument-length premise of the adequacy theorem, from the concrete
argument list. -/
theorem argLen_of_eq {args l : List Val} {n : Nat} (ha : args = l)
    (hn : n ≤ l.length) :
    ∀ k, k < n → ∃ v, Trusted.MirSemantics.getElem? args k = some v := by
  intro k hk
  rw [ha]
  exact getElem?_isSome_of_lt l k (Nat.lt_of_lt_of_le hk hn)

/-! ## Results -/

/-- Equal `u64` values have equal bits, so a residual goal compares
vocabulary terms rather than MIR values. -/
@[simp] theorem u64_inj (x y : U64) : u64 x = u64 y ↔ x = y :=
  ⟨u64_injective, fun h => h ▸ rfl⟩

@[simp] theorem u128_inj (x y : U128) : u128 x = u128 y ↔ x = y :=
  ⟨u128_injective, fun h => h ▸ rfl⟩

/-! ## Side obligations -/

/-- A `checkVal` obligation: the operand evaluates to a value of type `ty`.
`holds_checkVal` states the obligation with this predicate rather than an
existential, because `simp` closes `∃ v, w = v ∧ p v` with core's
`exists_eq_left'`, whose proof depends on `Quot.sound`. -/
@[expose] def EvalChecks (o : Option Val) (ty : MirTy) : Prop :=
  ∃ v, o = some v ∧ checkValV2 v ty = true

@[simp] theorem evalChecks_some (v : Val) (ty : MirTy) :
    EvalChecks (some v) ty ↔ checkValV2 v ty = true :=
  ⟨fun ⟨_, h, hc⟩ => (Option.some.inj h) ▸ hc, fun hc => ⟨v, rfl, hc⟩⟩

@[simp] theorem evalChecks_none (ty : MirTy) : EvalChecks none ty ↔ False :=
  ⟨fun ⟨_, h, _⟩ => (by cases h), False.elim⟩

/-- A core call returned and left memory `m` as it was. A predicate rather
than `∃ v, o = .ok v m`: simp would rewrite `o` under that binder, and
rewriting under a binder uses `funext`, which depends on `Quot.sound`. -/
@[expose] def ReturnsIn (o : CoreCallOutcome) (m : MemoryState) : Prop :=
  ∃ v, o = .ok v m

@[simp] theorem returnsIn_ok (v : Val) (m : MemoryState) :
    ReturnsIn (.ok v m) m ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨v, rfl⟩⟩

/-- A `coreCallReturns` obligation: the memory and arguments evaluate, and the
core call returns. Stated as a predicate for the same reason as
`EvalChecks`. -/
@[expose] def CoreReturns (mem : Option MemoryState) (vs : Option (List Val))
    (op : CoreCallOp) (tys : List MirTy) (dstTy : MirTy) : Prop :=
  ∃ ms, mem = some ms ∧ ∃ args, vs = some args ∧
    ReturnsIn (execCoreCallOpWithMemOutcome ms op (tys.zip args) dstTy) ms

@[simp] theorem coreReturns_some (m : MemoryState) (vs : List Val)
    (op : CoreCallOp) (tys : List MirTy) (dstTy : MirTy) :
    CoreReturns (some m) (some vs) op tys dstTy ↔
      ReturnsIn (execCoreCallOpWithMemOutcome m op (tys.zip vs) dstTy) m :=
  ⟨fun ⟨_, hm, _, hv, h⟩ => (Option.some.inj hm) ▸ (Option.some.inj hv) ▸ h,
    fun h => ⟨m, rfl, vs, rfl, h⟩⟩

@[simp] theorem holds_nil (args : List Val) (base : MemoryState) :
    symObligationsHoldV2From args base [] ↔ True := by
  unfold symObligationsHoldV2From
  exact Iff.rfl

@[simp] theorem holds_cons (args : List Val) (base : MemoryState)
    (o : SymObligationV2) (os : List SymObligationV2) :
    symObligationsHoldV2From args base (o :: os) ↔
      symObligationHoldsV2From args base o ∧
        symObligationsHoldV2From args base os := by
  unfold symObligationsHoldV2From
  exact Iff.rfl

theorem holds_append (args : List Val) (base : MemoryState) :
    ∀ a b : List SymObligationV2,
      symObligationsHoldV2From args base (a ++ b) ↔
        symObligationsHoldV2From args base a ∧
          symObligationsHoldV2From args base b
  | [], b => by
    rw [List.nil_append, holds_nil]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | o :: a, b => by
    rw [List.cons_append, holds_cons, holds_cons, holds_append args base a b]
    exact ⟨fun ⟨ho, ha, hb⟩ => ⟨⟨ho, ha⟩, hb⟩,
      fun ⟨⟨ho, ha⟩, hb⟩ => ⟨ho, ha, hb⟩⟩

@[simp] theorem holds_appendObs (args : List Val) (base : MemoryState)
    (a b : List SymObligationV2) :
    symObligationsHoldV2From args base (appendObs a b) ↔
      symObligationsHoldV2From args base a ∧
        symObligationsHoldV2From args base b := by
  cases b with
  | nil =>
    unfold appendObs
    rw [holds_nil]
    exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | cons o os =>
    unfold appendObs
    exact holds_append args base a (o :: os)

@[simp] theorem holds_checkVal (args : List Val) (base : MemoryState)
    (sv : SymValV2) (ty : MirTy) :
    symObligationHoldsV2From args base (.checkVal sv ty) ↔
      EvalChecks (sv.evalFrom args base) ty := by
  unfold symObligationHoldsV2From EvalChecks
  exact Iff.rfl

@[simp] theorem holds_coreCallReturns (args : List Val) (base : MemoryState)
    (mem : SymMemV2) (op : CoreCallOp) (svs : List SymValV2)
    (tys : List MirTy) (dstTy : MirTy) :
    symObligationHoldsV2From args base
        (.coreCallReturns mem op svs tys dstTy) ↔
      CoreReturns (mem.evalFrom args base) (evalSymValsV2From args base svs)
        op tys dstTy := by
  unfold symObligationHoldsV2From CoreReturns ReturnsIn
  exact ⟨fun ⟨ms, vs, v, hm, hv, hr⟩ => ⟨ms, hm, vs, hv, v, hr⟩,
    fun ⟨ms, hm, vs, hv, v, hr⟩ => ⟨ms, vs, v, hm, hv, hr⟩⟩

/-! ## Core calls -/

/-- The value a core call returns, if it returns. -/
@[expose] def outcomeVal : CoreCallOutcome → Option Val
  | .ok v _ => some v
  | .panicked | .fault _ => none

/-- `SymValV2.coreCall` evaluation, given its memory's and arguments'
evaluations. -/
@[expose] noncomputable def evalCore (op : CoreCallOp) (tys : List MirTy)
    (dstTy : MirTy) : Option MemoryState → Option (List Val) → Option Val
  | some m, some vs =>
    outcomeVal (execCoreCallOpWithMemOutcome m op (tys.zip vs) dstTy)
  | _, _ => none

/-- Consing an evaluated value onto evaluated arguments. -/
@[expose] def evalCons : Option Val → Option (List Val) → Option (List Val)
  | some v, some vs => some (v :: vs)
  | _, _ => none

@[simp] theorem evalFrom_coreCall_eq (args : List Val) (base : MemoryState)
    (mem : SymMemV2) (op : CoreCallOp) (svs : List SymValV2)
    (tys : List MirTy) (dstTy : MirTy) :
    (SymValV2.coreCall mem op svs tys dstTy).evalFrom args base =
      evalCore op tys dstTy (mem.evalFrom args base)
        (evalSymValsV2From args base svs) := by
  rw [SymValV2.evalFrom_coreCall]
  cases mem.evalFrom args base with
  | none => rfl
  | some m =>
    cases evalSymValsV2From args base svs with
    | none => rfl
    | some vs =>
      unfold valCoreCall? evalCore outcomeVal
      cases execCoreCallOpWithMemOutcome m op (tys.zip vs) dstTy <;> rfl

@[simp] theorem evalCore_some (op : CoreCallOp) (tys : List MirTy)
    (dstTy : MirTy) (m : MemoryState) (vs : List Val) :
    evalCore op tys dstTy (some m) (some vs) =
      outcomeVal (execCoreCallOpWithMemOutcome m op (tys.zip vs) dstTy) := by
  unfold evalCore
  rfl

@[simp] theorem outcomeVal_ok (v : Val) (m : MemoryState) :
    outcomeVal (.ok v m) = some v := by
  unfold outcomeVal
  rfl

@[simp] theorem evalFrom_entry (args : List Val) (base : MemoryState) :
    SymMemV2.entry.evalFrom args base = some base := by
  unfold SymMemV2.evalFrom
  rfl

@[simp] theorem evalSymVals_nil (args : List Val) (base : MemoryState) :
    evalSymValsV2From args base [] = some [] := by
  unfold evalSymValsV2From
  rfl

@[simp] theorem evalSymVals_cons (args : List Val) (base : MemoryState)
    (sv : SymValV2) (svs : List SymValV2) :
    evalSymValsV2From args base (sv :: svs) =
      evalCons (sv.evalFrom args base) (evalSymValsV2From args base svs) := by
  unfold evalSymValsV2From
  rw [List.foldr_cons]
  cases sv.evalFrom args base <;> cases List.foldr _ (some []) svs <;> rfl

@[simp] theorem evalCons_some (v : Val) (vs : List Val) :
    evalCons (some v) (some vs) = some (v :: vs) := by
  unfold evalCons
  rfl

/-! ## Verification theorem -/

private theorem refsValidInMem_int (mem : MemoryState) (w : IntWidth)
    (s : Bool) (v : Val) : refsValidInMem mem (.int w s) v = true := by
  cases v <;> rfl

private theorem spans_int (mem : MemoryState) (w : IntWidth) (s : Bool)
    (v : Val) :
    spansPairwiseDisjoint (valueAccessSpans mem (.int w s) v) = true := by
  cases v <;> rfl

/-- The entry frame starts in the caller's memory. Symbolic execution leaves
this projection unreduced in the terms it builds. -/
@[simp] theorem initSymFrameV2_mem (defId : DefId) (body : Body) :
    (initSymFrameV2 defId body).mem = .entry := by
  unfold initSymFrameV2
  rfl

/-- A body that symbolically executes, without cuts, to a single `.ret` leaf
of integer type returns that leaf's value: given its side obligations and
its value `r`, it is well formed, its behavior is to return `r` with the
caller's memory unchanged, and it satisfies that postcondition.

Pass `hExec` as `rfl`; `hObs` and `hEv` are the goals left to `simp`. They
are stated over the concrete argument list `args` rather than `q.args`:
rewriting `q.args` inside the unreduced terms that `rfl` leaves in `sv` and
`obs` is far slower than evaluating them. -/
theorem verify_int_return {p : Program} {defId : DefId} {body : Body}
    {q : Query} {fuel : Nat} {w : IntWidth} {s : Bool} {sv : SymValV2}
    {obs : List SymObligationV2} {r : Val} {args : List Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hArgs : q.args = args)
    (hArgLen : body.argumentCount ≤ args.length)
    (hExec : symExecTreeV2 body SymCutConfigV2.empty fuel
      (initSymFrameV2 defId body) [] = .ok (.ret (.int w s) sv obs .entry))
    (hObs : symObligationsHoldV2From args
      (entryMemoryWithCaller q.callerMem) obs)
    (hEv : sv.evalFrom args (entryMemoryWithCaller q.callerMem) = some r) :
    WellFormedV2 (entryProgForBody p defId) q ∧
      BehaviorV2 (entryProgForBody p defId) q (.returned ⟨r, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody p defId) q
        (fun o => o = .returned ⟨r, q.callerMem⟩) := by
  subst hArgs
  exact symExecV2_exact_of_tree (onCutBlock := fun _ _ _ => False)
    (onCutCall := fun _ _ _ _ _ _ => False) hBody hAdm hValid hNoRaw
    (argLen_of_eq rfl hArgLen) hExec (fun _ _ _ h => h.elim)
    (fun _ _ _ _ _ _ h => h.elim)
    (SymTreeHoldsV2.ret_entry hObs hValid.1 hEv
      (refsValidInMem_int _ w s r) (spans_int _ w s r) rfl)

end Anneal.FixedWidth

end

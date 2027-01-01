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
public import Init.NotationExtra
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.EquivV2.Facts
public import Anneal.EquivV2.Reads

public section

/-!
# Core operations on integers (`Anneal.EquivV2.Nums`)

These compute a value from one or two integers. They neither read memory nor
panic, so one side of a comparison can call them alone.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- From how many integers a core operation computes its result, if that is all
it does, or 0. -/
@[expose] def arity : CoreCallOp → Nat
  | .numLeadingZeros _ _ | .numCountOnes _ _ | .numTrailingZeros _ _
  | .numCountZeros _ _ | .numSwapBytes _ _ | .numReverseBits _ _
  | .numToLe _ _ | .numFromLe _ _ | .numToBe _ _ | .numFromBe _ _
  | .numIsPowerOfTwo _ => 1
  | .numIsMultipleOf _ _ | .numDivCeil _ _ | .numSaturatingAdd _ _
  | .numSaturatingSub _ _ | .numSaturatingMul _ _ | .numCheckedAdd _ _
  | .numCheckedSub _ _ | .numCheckedMul _ _ | .cmpMin _ _ | .cmpMax _ _ => 2
  | _ => 0

/-- `vs` are `n` integers. -/
@[expose] def Ints : Nat → List (MirTy × Val) → Prop
  | 0, [] => True
  | n + 1, (t, v) :: vs =>
    (∃ w s x, t = .int w s ∧ v = .scalar x) ∧ Ints n vs
  | _, _ => False

/-- An outcome that does not depend on memory and leaves it unchanged. It has no
panic. -/
@[expose] def Steady (f : MemoryState → CoreCallOutcome) : Prop :=
  (∃ k, ∀ m, f m = .fault k) ∨ ∃ v, ∀ m, f m = .ok v m

theorem Steady.calm {f : MemoryState → CoreCallOutcome} (h : Steady f)
    (m : MemoryState) : Calm m (f m) :=
  match h with
  | .inl ⟨k, h⟩ => .inl ⟨k, h m⟩
  | .inr ⟨v, h⟩ => .inr ⟨v, h m⟩

/-- The outcome is the same in another memory. -/
theorem Steady.same {f : MemoryState → CoreCallOutcome} (h : Steady f)
    {m m' m₁ : MemoryState} {v : Val} (hm : f m = .ok v m₁) :
    f m' = .ok v m' :=
  match h with
  | .inl ⟨k, h⟩ => by rw [h m] at hm; injection hm
  | .inr ⟨w, h⟩ => by
    rw [h m] at hm
    injection hm with hm _
    rw [h m', hm]

section
variable {vt : List VTableDesc} {args : List (MirTy × Val)} {d : MirTy}

theorem Steady.no {k : FaultKind} : Steady (fun _ => .ofExcept (.error k)) :=
  .inl ⟨k, fun _ => rfl⟩

theorem Steady.done {v : Val} : Steady (fun m => .ofExcept (.ok (v, m))) :=
  .inr ⟨v, fun _ => rfl⟩

theorem Steady.ite {b : Bool}
    {r r' : MemoryState → Except FaultKind (Val × MemoryState)}
    (h : Steady (fun m => .ofExcept (r m)))
    (h' : Steady (fun m => .ofExcept (r' m))) :
    Steady (fun m => .ofExcept (if b = true then r m else r' m)) := by
  cases b with
  | true => exact h
  | false => exact h'

theorem Steady.scalar {r : Except FaultKind ScalarVal} :
    Steady (fun m => .ofExcept (match r with
      | .error k => .error k
      | .ok sv => .ok (.scalar sv, m))) := by
  cases r with
  | error k => exact .no
  | ok sv => exact .done

theorem Steady.checked {r : Except FaultKind (ScalarVal × Bool)} :
    Steady (fun m => .ofExcept (match r with
      | .error k => .error k
      | .ok (sv, ovf) =>
        if ovf = true then .ok (.optionVal none, m)
        else .ok (.optionVal (some (.scalar sv)), m))) := by
  exact match r with
  | .error _ => .no
  | .ok (_, _) => .ite .done .done

theorem steady_one {op : CoreCallOp} (h : Ints 1 args)
    (hOp : ∀ w s x,
      Steady (fun m => coreRun vt m op [(.int w s, .scalar x)] d)) :
    Steady (fun m => coreRun vt m op args d) := by
  exact match args, h with
  | [], h => h.elim
  | _ :: _ :: _, h => h.2.elim
  | [(_, _)], h => match h.1 with
    | ⟨w, s, x, h1, h2⟩ => by subst h1; subst h2; exact hOp w s x

theorem steady_two {op : CoreCallOp} (h : Ints 2 args)
    (hOp : ∀ w s x w' s' y, Steady (fun m => coreRun vt m op
      [(.int w s, .scalar x), (.int w' s', .scalar y)] d)) :
    Steady (fun m => coreRun vt m op args d) := by
  exact match args, h with
  | [], h => h.elim
  | [(_, _)], h => h.2.elim
  | _ :: _ :: _ :: _, h => h.2.2.elim
  | [(_, _), (_, _)], h => match h.1, h.2.1 with
    | ⟨w, s, x, h1, h2⟩, ⟨w', s', y, h3, h4⟩ => by
      subst h1
      subst h2
      subst h3
      subst h4
      exact hOp w s x w' s' y

/-- An operation with an arity depends on its arguments only. -/
theorem steady_arity {op : CoreCallOp} {n : Nat} (hA : arity op = n + 1)
    (h : Ints (arity op) args) :
    Steady (fun m => coreRun vt m op args d) := by
  cases op with
  | numLeadingZeros w s => exact steady_one h fun _ _ _ => .ite .no .done
  | numCountOnes w s => exact steady_one h fun _ _ _ => .ite .no .done
  | numTrailingZeros w s => exact steady_one h fun _ _ _ => .ite .no .done
  | numCountZeros w s => exact steady_one h fun _ _ _ => .ite .no .done
  | numSwapBytes w s => exact steady_one h fun _ _ _ => .ite .no .done
  | numReverseBits w s => exact steady_one h fun _ _ _ => .ite .no .done
  | numToLe w s => exact steady_one h fun _ _ _ => .ite .no .done
  | numFromLe w s => exact steady_one h fun _ _ _ => .ite .no .done
  | numToBe w s => exact steady_one h fun _ _ _ => .ite .no .done
  | numFromBe w s => exact steady_one h fun _ _ _ => .ite .no .done
  | numIsPowerOfTwo w => exact steady_one h fun _ _ _ => .ite .no .done
  | numIsMultipleOf w s =>
    exact steady_two h fun _ _ _ _ _ _ => .ite .no (.ite .done .done)
  | numDivCeil w s =>
    exact steady_two h fun _ _ _ _ _ _ => .ite .no (.ite .no .done)
  | numSaturatingAdd w s =>
    exact steady_two h fun _ _ x _ _ y => .ite .no
      (.scalar (r := saturateScalar w s (decodeScalar x + decodeScalar y)))
  | numSaturatingSub w s =>
    exact steady_two h fun _ _ x _ _ y => .ite .no
      (.scalar (r := saturateScalar w s (decodeScalar x - decodeScalar y)))
  | numSaturatingMul w s =>
    exact steady_two h fun _ _ x _ _ y => .ite .no
      (.scalar (r := saturateScalar w s (decodeScalar x * decodeScalar y)))
  | numCheckedAdd w s =>
    exact steady_two h fun _ _ x _ _ y => .ite .no
      (.checked (r := truncateScalarWithHostOverflow w s
        (decodeScalar x + decodeScalar y)))
  | numCheckedSub w s =>
    exact steady_two h fun _ _ x _ _ y => .ite .no
      (.checked (r := truncateScalarWithHostOverflow w s
        (decodeScalar x - decodeScalar y)))
  | numCheckedMul w s =>
    exact steady_two h fun _ _ x _ _ y => .ite .no
      (.checked (r := truncateScalarWithHostOverflow w s
        (decodeScalar x * decodeScalar y)))
  | cmpMin w s =>
    exact steady_two h fun _ _ _ _ _ _ => .ite .no (.ite .done .done)
  | cmpMax w s =>
    exact steady_two h fun _ _ _ _ _ _ => .ite .no (.ite .done .done)
  | _ => exact nomatch (show 0 = n + 1 from hA)

/-- An operation with an arity has no effect on memory and does not panic. -/
theorem calm_arity {m : MemoryState} {op : CoreCallOp} {n : Nat}
    (hA : arity op = n + 1) (h : Ints (arity op) args) :
    Calm m (coreRun vt m op args d) :=
  (steady_arity hA h).calm m

end

@[expose] def isIntTy : MirTy → Bool
  | .int _ _ => true
  | _ => false

/-- Whether an argument is an integer that does not depend on memory. -/
@[expose] noncomputable def isInt (es : List Entry) : Operand → Bool
  | .constant c => constValid c && isIntTy c.ty
  | .copy pl =>
    match pl.projection, nth es pl.localId with
    | [], some e => !e.mem && isIntTy e.ty
    | _, _ => false
  | .move _ => false

/-- Whether a call of a core operation neither changes memory nor panics. -/
@[expose] noncomputable def calmCall (es : List Entry) (op : CoreCallOp)
    (as : List Operand) : Bool :=
  match arity op with
  | 0 => isCalm op
  | n + 1 => Nat.beq as.length (n + 1) && as.all (isInt es)

section
variable {vt : List VTableDesc} {m : MemoryState} {es : List Entry}
  {ρ : List LocalSlot}

theorem int_value {t : MirTy} {v : Val} (ht : isIntTy t = true)
    (hv : checkValV2 v t = true) : ∃ w s x, t = .int w s ∧ v = .scalar x := by
  cases t with
  | int w s =>
    cases v with
    | scalar x => exact ⟨w, s, x, rfl, rfl⟩
    | boxPtr p o => cases o <;> injection hv
    | optionVal o => cases o <;> injection hv
    | _ => injection hv
  | _ => injection ht

theorem isInt_ok (hT : TableOk vt m es ρ) {a : Operand}
    (h : isInt es a = true) {t : MirTy} {v : Val} {ls1 : List LocalSlot}
    {m1 : MemoryState} (he : evalOperandToSlotV2 (tysOf es) ρ m a =
      .ok (t, some v, ls1, m1)) :
    ls1 = ρ ∧ m1 = m ∧ ∃ w s x, t = .int w s ∧ v = .scalar x := by
  cases a with
  | move pl => injection h
  | constant c =>
    have hc := bool_and_left h
    have h1 := const_computes (vt := vt) (tysOf es) ρ hc he
    have h2 := const_ty _ _ _ (bool_and_left hc) he
    subst h2
    exact ⟨h1.1, h1.2.1, int_value (bool_and_right h) h1.2.2.1⟩
  | copy pl =>
    exact match pl, h, he with
    | ⟨n, _ :: _⟩, h, _ => nomatch h
    | ⟨n, []⟩, h, he => by
      unfold isInt at h
      dsimp only at h
      cases hE : Trusted.MirSemantics.getElem? es n with
      | none => rw [nth_eq, hE] at h; injection h
      | some e =>
        rw [nth_eq, hE] at h
        exact match hT.slot hE with
        | ⟨s, h1, h2⟩ => by
          unfold Entry.Ok at h2
          rw [bool_not_true_eq_false (bool_and_left h)] at h2
          exact match h2 with
          | ⟨w, h3, h4, _⟩ => by
            subst h3
            have he' : readPlaceV2 (tysOf es) ρ m false ⟨n, []⟩ =
              .ok (t, some v, ls1, m1) := he
            rw [readPlace_imm m false h1, tysOf_get hE] at he'
            dsimp only at he'
            cases hU : unsupportedLocalReadV2 false e.ty with
            | true => rw [hU] at he'; injection he'
            | false =>
              rw [hU] at he'
              injection he' with he'
              injection he' with h5 he'
              injection he' with h6 he'
              injection he' with h7 h8
              injection h6 with h6
              subst h5
              subst h6
              exact ⟨h7.symm, h8.symm, int_value (bool_and_right h) h4⟩

theorem ints_ok (hT : TableOk vt m es ρ) : ∀ {as : List Operand}
    {vs : List (MirTy × Val)} {ls1 : List LocalSlot} {m1 : MemoryState},
    as.all (isInt es) = true →
    evalArgOperandsV2 (tysOf es) ρ m as = .ok (vs, ls1, m1) →
    Ints as.length vs
  | [], vs, ls1, m1, _, h => by
    injection h with h
    injection h with h _
    subst h
    exact trivial
  | a :: as, vs, ls1, m1, hA, h => by
    have hA' : (isInt es a && as.all (isInt es)) = true := hA
    unfold evalArgOperandsV2 at h
    cases hO : evalOperandToSlotV2 (tysOf es) ρ m a with
    | error k => rw [hO] at h; injection h
    | ok q =>
      exact match q, hO with
      | (t, none, l, mm), hO => by rw [hO] at h; injection h
      | (t, some v, l, mm), hO => by
        rw [hO] at h
        dsimp only at h
        have hI := isInt_ok hT (bool_and_left hA') hO
        rw [hI.1, hI.2.1] at h
        cases hR : evalArgOperandsV2 (tysOf es) ρ m as with
        | error k => rw [hR] at h; injection h
        | ok q =>
          exact match q, hR with
          | (vs', l2, m2), hR => by
            rw [hR] at h
            injection h with h
            injection h with h _
            subst h
            exact ⟨hI.2.2, ints_ok hT (bool_and_right hA') hR⟩

theorem calmCall_ok (hT : TableOk vt m es ρ) {op : CoreCallOp}
    {as : List Operand} (h : calmCall es op as = true)
    {vs : List (MirTy × Val)} {ls1 : List LocalSlot} {m1 : MemoryState}
    (hA : evalArgOperandsV2 (tysOf es) ρ m as = .ok (vs, ls1, m1))
    (d : MirTy) : Calm m (coreRun vt m op vs d) := by
  unfold calmCall at h
  cases hn : arity op with
  | zero => rw [hn] at h; exact isCalm_ok h
  | succ n =>
    rw [hn] at h
    have hI := ints_ok hT (bool_and_right h) hA
    rw [nat_eq_of_beq (bool_and_left h), ← hn] at hI
    exact calm_arity hn hI

end

end Anneal.EquivV2

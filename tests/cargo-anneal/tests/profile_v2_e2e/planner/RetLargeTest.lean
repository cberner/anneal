-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetLargePage

@[expose] public section

namespace Removals.Large

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

private theorem bits {n : Nat} (fit : n < Retained.limit) :
    (BitVec.ofNat 128 n).toNat = n := bv_toNat_ofNat_of_lt (Nat.lt_trans fit (by decide))

private theorem singleton {n : Nat} (fit : n < Retained.limit) :
    evalBinOp .eq (usize n) (usize 1) = .ok (.bool (decide (n = 1))) := by
  have one : 1 < Retained.limit := by decide
  rw [(evalBinOp_cmp_eq .isize false _ _).1,decodeScalar_unsigned_of_lt (small fit),
    decodeScalar_unsigned_of_lt (small one),bits fit,bits one]
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

private theorem enough {x sz : Nat} (left : x < Retained.limit) (right : sz < Retained.limit) :
    evalBinOp .ge (usize x) (usize sz) = .ok (.bool (decide (sz ≤ x))) := by
  rw [(evalBinOp_cmp_eq .isize false _ _).2.2.2.2.2,decodeScalar_unsigned_of_lt (small left),
    decodeScalar_unsigned_of_lt (small right),bits left,bits right]
  cases Nat.lt_or_ge x sz with
  | inl lt =>
    have no := Nat.not_le_of_gt lt
    have bad : ¬ (Int.ofNat x ≥ Int.ofNat sz) := fun le => no ((int_ofNat_le_iff sz x).mp le)
    rw [decide_eq_false no,decide_eq_false bad]
  | inr le => rw [decide_eq_true le,decide_eq_true ((int_ofNat_le_iff sz x).mpr le)]

private theorem compare {d : Nat} {tys : List MirTy} {s : StateTb}
    {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {op : BinOp} {x y z : Val} {lhs rhs : Operand}
    (ok : op = .eq ∨ op = .ge)
    (left : evalPrimitiveOperandTb tys ls ts s lhs = .ok (x,ls₁,ts₁,s))
    (right : evalPrimitiveOperandTb tys ls₁ ts₁ s rhs = .ok (y,ls₂,ts₂,s))
    (compute : evalBinOp op x y = .ok z) :
    evalRvalueTb {} (some d) tys ls ts s .bool (.binaryOp op lhs rhs) [] =
      .ok (z,.none,ls₂,ts₂,s) := by
  cases ok <;> subst op <;>
    (dsimp only [evalRvalueTb]
     rw [left]
     dsimp only
     rw [right]
     dsimp only
     rw [compute])

namespace Guard

abbrev test (g : Guard) (s : StateTb) (bb i : Nat) (branch n : LocalSlot) :=
  g.k.atPc s singleLargeId bb i (g.slots unset branch n dead dead dead dead) (g.tags .none .none)

abbrev jump (g : Guard) (s : StateTb) (n : Nat) :=
  g.test s (if n = 1 then 2 else 3) 0 unset unset

abbrev finished (g : Guard) (s : StateTb) (result : Bool) :=
  g.k.atPc s singleLargeId 5 1 (g.slots (live (.bool result)) dead dead dead dead dead dead)
    (g.tags .none .none)

abbrev ask (g : Guard) (s : StateTb) (t : TbTagVal) :=
  g.k.atPc s singleLargeId 2 4 (g.slots unset unset dead dead unset (live g.v) dead)
    (g.tags .none t)

abbrev measured (g : Guard) (s : StateTb) (x : Nat) :=
  g.k.atPc s singleLargeId 4 0 (g.slots unset unset dead dead (word x) unset dead)
    (g.tags .none .none)

theorem testCount [UnitEntry] (g : Guard) (s : StateTb) {n : Nat} (fit : n < Retained.limit) :
    Steps selected (g.counted s n) (g.jump s n) := by
  refine Steps.move (t := g.test s 1 1 unset (word n)) rfl ?_
  refine Steps.move (t := g.test s 1 2 (live (.bool (decide (n = 1)))) unset)
    (assignAt rfl rfl rfl rfl rfl rfl (compare (.inl rfl) rfl rfl (singleton fit))
      rfl rfl rfl rfl rfl) ?_
  unfold jump
  cases Decidable.em (n = 1) with
  | inl eq => rw [ite_eq_left eq,decide_eq_true eq]; exact Steps.one rfl
  | inr ne => rw [ite_eq_right ne,decide_eq_false ne]; exact Steps.one rfl

theorem many [UnitEntry] (g : Guard) (s : StateTb) :
    Steps selected (g.test s 3 0 unset unset) (g.finished s false) :=
  Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

theorem one [UnitEntry] {g : Guard} {s : StateTb} (ref : Ref s accessorStruct g.v g.t) :
    ∃ z x, Steps selected (g.test s 2 0 unset unset) (g.ask z x) ∧
      Stable s z ∧ Ref z accessorStruct g.v x := by
  let st := g.k.atPc s singleLargeId 2 3 (g.slots unset unset dead dead unset unset dead)
    (g.tags .none .none)
  have before : Steps selected (g.test s 2 0 unset unset) st :=
    Steps.move rfl (Steps.move rfl (Steps.one rfl))
  have lent : ∃ z x, Steps selected st (g.ask z x) ∧
      Stable s z ∧ Ref z accessorStruct g.v x := by
    exact borrow (src := 1) (dst := 7) (ts' := g.tags .none)
      ref rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨z,x,loan,keep,active⟩ := lent
  exact ⟨z,x,before.thenDo loan,keep,active⟩

theorem check [UnitEntry] (g : Guard) (s : StateTb) {x : Nat} (size : x < Retained.limit)
    (threshold : g.sz < Retained.limit) :
    Steps selected (g.measured s x) (g.finished s (decide (g.sz ≤ x))) := by
  let atSize := fun i n => g.k.atPc s singleLargeId 4 i
    (g.slots unset unset dead dead (word x) dead n) (g.tags .none .none)
  have enter : Steps selected (g.measured s x) (atSize 3 (word g.sz)) := by
    refine Steps.move rfl (Steps.move rfl ?_)
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (valid threshold) rfl rfl rfl rfl)
  refine enter.thenDo (Steps.move (assignAt rfl rfl rfl rfl rfl rfl
    (compare (.inr rfl) rfl rfl (enough size threshold)) rfl rfl rfl rfl rfl) ?_)
  exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

end Guard
end Removals.Large

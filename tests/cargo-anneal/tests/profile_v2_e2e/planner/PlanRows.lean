-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import PlanWidth

@[expose] public section

namespace Removals.Plan

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState

private theorem eq_zero {n : Nat} (fit : n < Retained.limit) :
    evalBinOp .eq (usize n) (usize 0) = .ok (.bool (decide (n = 0))) := by
  have zero : 0 < Retained.limit := by decide
  have bits : (BitVec.ofNat 128 n).toNat = n :=
    bv_toNat_ofNat_of_lt (Nat.lt_trans fit (by decide))
  rw [(evalBinOp_cmp_eq .isize false _ _).1,decodeScalar_unsigned_of_lt (small fit),
    decodeScalar_unsigned_of_lt (small zero),bits]
  cases n <;> rfl

theorem binary {d : Nat} {tys : List MirTy} {s : StateTb}
    {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {op : BinOp} {x y z : Val} {lhs rhs : Operand}
    (ok : op = .eq ∨ op = .lt)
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


namespace Frame

abbrev fromPair (f : Frame) (n b pair acc ix : LocalSlot) :=
  f.slots unset n b pair acc ix dead dead dead dead dead dead dead dead dead dead dead dead unset

abbrev withPair (f : Frame) :=
  f.tags (.seq [.none,.none]) .none .none .none .none .none .none

abbrev returned (f : Frame) (s : StateTb) (n b : Nat) :=
  f.k.atPc s f.id 1 0 (f.fromPair dead dead (live (.tuple [usize n,usize b])) unset unset)
    f.withPair

abbrev picked (f : Frame) (s : StateTb) (n b : Nat) :=
  f.k.atPc s f.id 1 7 (f.fromPair (word n) (word b) (live (.tuple [usize n,usize b])) dead dead)
    f.withPair

private theorem unpack (f : Frame) (s : StateTb) {n b : Nat}
    (hn : n < Retained.limit) (hb : b < Retained.limit) :
    Steps f.prog (f.returned s n b) (f.picked s n b) := by
  let pc := fun i x y => f.k.atPc s f.id 1 i
    (f.fromPair x y (live (.tuple [usize n,usize b])) dead dead) f.withPair
  have init : Steps f.prog (f.returned s n b) (pc 4 unset dead) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (.one rfl)))
  have first : Steps f.prog (pc 4 unset dead) (pc 5 (word n) dead) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl
        (valid hn) rfl rfl rfl rfl)
  have second : Steps f.prog (pc 6 (word n) unset) (f.picked s n b) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl
        (valid hb) rfl rfl rfl rfl)
  refine init.thenDo (first.thenDo (Steps.move ?_ second))
  cases f with | mk kind _ _ _ _ _ _ _ _ => cases kind <;> rfl

abbrev checkAt (f : Frame) (s : StateTb) (n b : Nat) (i : Nat) (test check : LocalSlot) :=
  f.k.atPc s f.id 1 i
    (f.slots unset (word n) (word b) dead dead dead unset test check dead dead dead dead dead
      dead dead dead dead unset) f.noTags

/-- Project both words from the returned struct. Branching depends
only on the first word, including when all payload widths are zero. -/
theorem classify (f : Frame) (s : StateTb) {n b : Nat}
    (hn : n < Retained.limit) (hb : b < Retained.limit) :
    Steps f.prog (f.returned s n b) (f.branch s (if n = 0 then 2 else 3) n b) := by
  let atCheck := f.checkAt s n b
  have begin : Steps f.prog (f.picked s n b) (atCheck 11 unset unset) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (.one rfl)))
  have copy : Steps f.prog (atCheck 11 unset unset) (atCheck 12 unset (word n)) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl
        (valid hn) rfl rfl rfl rfl)
  have test : Steps f.prog (atCheck 12 unset (word n))
      (atCheck 13 (flag (decide (n = 0))) unset) := by
    cases f with
    | mk kind _ _ _ _ _ _ _ _ =>
      cases kind <;> exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl
        (binary (.inl rfl) rfl rfl (eq_zero hn)) rfl rfl rfl rfl rfl)
  refine (f.unpack s hn hb).thenDo (begin.thenDo (copy.thenDo (test.thenDo ?_)))
  cases n <;> cases f with
    | mk kind _ _ _ _ _ _ _ _ => cases kind <;> exact Steps.one rfl

end Frame
end Removals.Plan

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchBlockSpec

namespace Update.Frame
open Trusted.MirAst Dispatch

-- A projected register file may omit dead locals. Adding their old
-- contents back preserves all values that a successful step reads.
def Keeps {α : Type} (a b : Option α) := ∀ ⦃v⦄, a = some v → b = some v

def Extends (s t : Regs) := ∀ i, Keeps (s i) (t i)

namespace Keeps
variable {α β : Type} {x y : Option α}

theorem same (x : Option α) : Keeps x x := fun ⦃_⦄ h => h

theorem ifSome (h : Keeps x y) (i j : Nat) :
    Keeps (if i = j then x else none) (if i = j then y else none) := by
  cases Decidable.em (i = j) with
  | inl eq => rw [ite_eq_left eq, ite_eq_left eq]; exact h
  | inr ne => rw [ite_eq_right ne, ite_eq_right ne]; exact same _

theorem chain (h : Keeps x y) {f g : α → Option β}
    (use : ∀ v, Keeps (f v) (g v)) :
    Keeps (x.bind f) (y.bind g) := by
  intro r got
  cases hx : x with
  | none => rw [hx] at got; cases got
  | some v =>
    rw [h hx]
    rw [hx] at got
    exact use v got

theorem bind (h : Keeps x y) {f : α → Option β} :
    Keeps (x.bind f) (y.bind f) := h.chain (fun _ => same _)

end Keeps

namespace Extends
variable {s t : Regs}

theorem itself (s : Regs) : Extends s s := fun _ => Keeps.same _

theorem set (h : Extends s t) (i : Nat) (v : Option Data) :
    Extends (put s i v) (put t i v) := by
  intro j
  cases Decidable.em (j = i) with
  | inl eq =>
    rw [put, put, ite_eq_left eq, ite_eq_left eq]
    exact Keeps.same _
  | inr ne =>
    rw [put, put, ite_eq_right ne, ite_eq_right ne]
    exact h _

theorem atRef (h : Extends s t) (v : Data) :
    Keeps (Dispatch.read s v) (Dispatch.read t v) := by
  cases v <;> first | exact Keeps.same _ | exact h _

theorem projected (h : Extends s t) (v : Data) (ps : List ProjectionElem) :
    Keeps (access s v ps) (access t v ps) := by
  induction ps generalizing v with
  | nil => exact Keeps.same _
  | cons p ps ih =>
    cases p with
    | deref =>
      rw [access, access]
      exact (h.atRef v).chain ih
    | index i =>
      rw [access, access]
      apply (h i).chain
      intro k
      cases k with
      | word j =>
        cases v with
        | page xs => exact (Keeps.same xs[j]?).chain fun _ => ih _
        | vector xs => exact (Keeps.same xs[j]?).chain ih
        | _ => exact Keeps.same _
      | _ => exact Keeps.same _
    | downcast d =>
      rw [access.eq_def, access.eq_def]
      cases v with
      | column v =>
        cases v <;> dsimp only <;> exact (ih _).ifSome _ _
      | tagged i xs => exact (ih _).ifSome d i
      | _ => exact Keeps.same _
    | field i ty =>
      rw [access.eq_def, access.eq_def]
      cases v <;> first | exact Keeps.same _ |
        exact (Keeps.same _).chain (fun _ => (Keeps.same _).chain ih)
    | _ => exact Keeps.same _

theorem place (h : Extends s t) (p : Place) :
    Keeps (atPlace s p) (atPlace t p) :=
  (h p.localId).chain fun v => h.projected v p.projection

theorem arg (h : Extends s t) (o : Operand) :
    Keeps (operand s o) (operand t o) := by
  cases o with
  | copy p | move p => exact h.place p
  | constant c =>
    have eq : operand s (.constant c) = operand t (.constant c) := by
      cases c
      delta operand Dispatch.operand.match_1
      rfl
    rw [eq]
    exact Keeps.same _

theorem args (h : Extends s t) (os : List Operand) :
    Keeps (operands s os) (operands t os) := by
  induction os with
  | nil => exact Keeps.same _
  | cons o os ih =>
    rw [operands, operands]
    exact (h.arg o).chain fun _ => ih.bind

theorem resolved (h : Extends s t) (vs : List Data) :
    Keeps (actuals s vs) (actuals t vs) := by
  induction vs with
  | nil => exact Keeps.same _
  | cons v vs ih =>
    rw [actuals, actuals]
    exact (h.atRef v).chain fun _ => ih.bind

theorem eval (h : Extends s t) (rv : Rvalue) :
    Keeps (expr s rv) (expr t rv) := by
  cases rv with
  | use o | useRetag o => exact h.arg o
  | fakeAddressOf p => exact h.place p
  | discriminant p => exact (h.place p).bind
  | unaryOp op a =>
    cases op <;> first | exact Keeps.same _ | exact (h.arg a).bind
  | aggregateTuple os | aggregateStruct _ os | aggregateAdtEnum _ _ os =>
    exact (h.args os).bind
  | aggregateArray ty os =>
    cases ty <;> try exact Keeps.same _
    rename_i width sign
    cases width <;> cases sign <;> first | exact Keeps.same _ | exact (h.args os).bind
  | aggregateOption i _ arg =>
    cases i with
    | zero => cases arg <;> exact Keeps.same _
    | succ i =>
      cases i with
      | zero =>
        cases arg with
        | none => exact Keeps.same _
        | some a => exact (h.args [a]).bind
      | succ => exact Keeps.same _
  | ref k p =>
    cases p
    rename_i i ps
    cases k with
    | shared => exact h.place _
    | _ =>
      cases ps with
      | nil => exact (h i).bind
      | cons a ps =>
        cases a <;> try exact h.place _
        cases ps with
        | nil => exact h i
        | cons => exact h.place _
  | cast kind o ty =>
    cases kind <;> try exact Keeps.same _
    · cases ty <;> try exact Keeps.same _
      rename_i width sign
      cases width <;> cases sign <;> first | exact Keeps.same _ | exact (h.arg o).bind
    · cases ty <;> try exact Keeps.same _
      rename_i k ty
      cases k <;> try exact Keeps.same _
      cases ty <;> try exact Keeps.same _
      rename_i elem
      cases elem <;> try exact Keeps.same _
      rename_i width sign
      cases width <;> cases sign <;> first | exact Keeps.same _ | exact (h.arg o).bind
  | aggregateRange _ a b =>
    apply (h.arg a).chain
    intro x
    cases x <;> first | exact Keeps.same _ | exact (h.arg b).bind
  | binaryOp _ a b => exact (h.arg a).chain fun _ => (h.arg b).bind
  | _ => exact Keeps.same _

end Extends
end Update.Frame

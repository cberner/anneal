-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocRun
import Init.RCases

namespace Reloc

-- Shrink proof terms at a loop head by forgetting dead locals. This is
-- a derived proof rule. There is no such step in the execution relation.
def Grows {α : Type} (x y : Option α) : Prop := x = none ∨ x = y

theorem Grows.use {α : Type} {x y : Option α} {v : α}
    (h : Grows x y) (e : x = some v) : y = some v := by
  rcases h with no | same
  · nomatch no.symm.trans e
  · exact same.symm.trans e

theorem Grows.map {α β : Type} {x y : Option α}
    (h : Grows x y) (f : α → β) : Grows (x.map f) (y.map f) := by
  rcases h with no | same
  · rw [no]; exact .inl rfl
  · rw [same]; exact .inr rfl

def Extends (s t : Regs) := ∀ i, Grows (s i) (t i)

namespace Extends
variable {s t : Regs} {buf : Spec.Bytes}

theorem bind (h : Extends s t) (i : Nat) (x : Option Data) :
    Extends (set s i x) (set t i x) := by
  intro j
  unfold set
  split
  · exact .inr rfl
  · exact h j

theorem write (h : Extends s t) (xs : List Data) (a : Data) :
    Extends (writeBack s xs a) (writeBack t xs a) := by
  unfold writeBack
  split
  · exact h.bind _ _
  · exact h

theorem trim (s : Regs) (is : List Nat) : Extends (keep s is) s := by
  induction is with
  | nil => exact fun _ => .inl rfl
  | cons i is ih =>
    intro j
    rw [keep, set]
    split
    · rename_i eq; rw [eq]; exact .inr rfl
    · exact ih j

theorem part (h : Extends s t) (x : Data) (p : Part) :
    Grows (project s buf x p) (project t buf x p) := by
  cases p with
  | index i =>
    rcases h i with no | eq
    · left; simp only [project, no]
    · right; simp only [project, eq]
  | _ =>
    right; unfold project
    split <;> first | rfl | contradiction

theorem path (h : Extends s t) (ps : List Part) {x y : Option Data}
    (g : Grows x y) : Grows (projectAll s buf ps x) (projectAll t buf ps y) := by
  induction ps generalizing x y with
  | nil => exact g
  | cons p ps ih =>
    cases x with
    | none => exact .inl rfl
    | some x =>
      rw [g.use rfl]
      exact ih (h.part x p)

theorem place (h : Extends s t) (p : Place) :
    Grows (load s buf p) (load t buf p) := h.path _ (h _)

theorem op (h : Extends s t) (x : Operand) :
    Grows (operand s buf x) (operand t buf x) := by
  cases x with
  | copy p | move p => exact h.place p
  | _ => exact .inr rfl

theorem operands (h : Extends s t) (xs : List Operand) :
    Grows (args s buf xs) (args t buf xs) := by
  induction xs with
  | nil => exact .inr rfl
  | cons x xs ih =>
    rw [args, args]
    cases e : operand s buf x with
    | none => exact .inl rfl
    | some v =>
      rw [(h.op x).use e]
      rcases ih with none | eq
      · rw [none]; exact .inl rfl
      · rw [eq]; exact .inr rfl

theorem expr (h : Extends s t) (x : Expr) :
    Grows (eval s buf x) (eval t buf x) := by
  cases x with
  | use e _ | widen e | unsize e => exact h.op _
  | metadataPtr p => exact h.place _
  | borrow p mut_ =>
    cases mut_
    · exact h.place _
    · rw [eval, eval, mutableRef, mutableRef]
      rcases h p.slot with no | eq
      · rw [no]; left; split <;> rfl
      · rw [eq]; exact .inr rfl
  | len e =>
    rw [eval, eval]
    rcases h.op (buf := buf) e with no | eq
    · rw [no]; exact .inl rfl
    · rw [eq]; exact .inr rfl
  | variant p =>
    rw [eval, eval]
    rcases h.place (buf := buf) p with no | eq
    · rw [no]; exact .inl rfl
    · rw [eq]; exact .inr rfl
  | fields shape xs =>
    cases shape <;> exact (h.operands xs).map _
  | binary op a b =>
    rw [eval, eval]
    rcases h.op (buf := buf) a with no | eq
    · rw [no]; exact .inl rfl
    rw [eq]
    rcases h.op (buf := buf) b with no | e
    · rw [no]; left; split
      · contradiction
      · rfl
    · rw [e]; exact .inr rfl

theorem assignment {s' : Regs} {p : Place} {v : Data}
    (h : Extends s t) (e : assign s p v = some s') :
    ∃ t', assign t p v = some t' ∧ Extends s' t' := by
  unfold assign at e
  split at e
  · rename_i shape
    rw [assign, shape]
    cases e
    exact ⟨_, rfl, h.bind _ _⟩
  · rename_i shape
    rw [assign, shape]
    dsimp only
    split at e
    · rename_i val
      rw [(h p.slot).use val]
      dsimp only
      split at e
      · rename_i lt
        rw [ite_eq_left lt]
        cases e
        exact ⟨_, rfl, h.bind _ _⟩
      · contradiction
    · contradiction
  · contradiction

theorem sequence {s' : Regs} {code : List Stmt} (h : Extends s t)
    (e : statements buf code s = some s') :
    ∃ t', statements buf code t = some t' ∧ Extends s' t' := by
  induction code generalizing s t with
  | nil => cases e; exact ⟨_, rfl, h⟩
  | cons x xs ih =>
    cases x with
    | live i | dead i => exact ih (h.bind _ _) e
    | mention p => exact ih h e
    | bind p x =>
      rw [statements] at e ⊢
      cases ex : eval s buf x with
      | none => rw [ex] at e; contradiction
      | some v =>
        rw [ex] at e
        rw [(h.expr x).use ex]
        dsimp only [Option.bind] at e ⊢
        split at e
        · rename_i eq
          obtain ⟨u, assign, rel⟩ := h.assignment eq
          rw [assign]
          exact ih rel e
        · contradiction

theorem terminator (h : Extends s t) (n : Nat) (last : Exit) :
    Grows (exit n s buf last) (exit n t buf last) := by
  cases last with
  | switch x _ _ | check x _ _ =>
    rw [exit, exit]
    rcases h.op (buf := buf) x with no | eq
    · rw [no]; exact .inl rfl
    · rw [eq]; exact .inr rfl
  | call _ xs _ _ => exact (h.operands xs).map _
  | drop p _ => exact (h.place p).map _
  | return_ =>
    rw [exit, exit]
    cases e : s 0 with
    | none => exact .inl rfl
    | some v =>
      rw [(h 0).use e]
      cases n
      · exact .inr rfl
      · rcases h 1 with no | eq
        · rw [no]; exact .inl rfl
        · rw [eq]; exact .inr rfl
  | _ => exact .inr rfl

theorem block {b : Instance} {pc : Nat} {s' : Regs} {a : Action}
    (h : Extends s t) (e : step b pc s buf = some (s', a)) :
    ∃ t', step b pc t buf = some (t', a) ∧ Extends s' t' := by
  unfold step at e ⊢
  split at e
  · contradiction
  rename_i last eq
  split at e
  · contradiction
  rename_i u eq
  obtain ⟨v, seq, rel⟩ := h.sequence eq
  rw [seq]
  dsimp only
  cases ex : exit b.arity u buf last.exit with
  | none => rw [ex] at e; contradiction
  | some action =>
    rw [ex] at e
    cases e
    rw [(rel.terminator _ _).use ex]
    exact ⟨v, rfl, rel⟩

end Extends

variable {k : Kind} {r : Plan} {b : Instance} {ret recv : Data} {out f : Frame}
    {pc : Nat} {s t : Regs}

theorem Run.extend (run : Run k r b ret recv out pc s f) (h : Extends s t) :
    Run k r b ret recv out pc t f := by
  induction run generalizing t with
  | jump e _ ih =>
    obtain ⟨_, eq, rel⟩ := h.block e
    exact .jump eq (ih rel)
  | check e ok _ ih =>
    obtain ⟨_, eq, rel⟩ := h.block e
    exact .check eq ok (ih rel)
  | yes e ok _ ih =>
    obtain ⟨_, eq, rel⟩ := h.block e
    exact .yes eq ok (ih rel)
  | no e ok _ ih =>
    obtain ⟨_, eq, rel⟩ := h.block e
    exact .no eq ok (ih rel)
  | call e prim _ ih =>
    obtain ⟨_, eq, rel⟩ := h.block e
    exact .call eq prim (ih (rel.bind _ _))
  | enter e site link arity child _ _ ih =>
    obtain ⟨_, eq, rel⟩ := h.block e
    exact .enter eq site link arity child (ih ((rel.write _ _).bind _ _))
  | descend e link arity child _ _ ih =>
    obtain ⟨_, eq, rel⟩ := h.block e
    exact .descend eq link arity child (ih ((rel.write _ _).bind _ _))
  | more e lt size _ ih =>
    obtain ⟨_, eq, rel⟩ := h.block e
    exact .more eq lt size (ih ((rel.bind _ _).bind _ _))
  | stop e le _ ih =>
    obtain ⟨_, eq, rel⟩ := h.block e
    exact .stop eq le (ih (rel.bind _ _))
  | drop e drop _ ih =>
    obtain ⟨_, eq, rel⟩ := h.block e
    exact .drop eq drop (ih rel)
  | done e =>
    obtain ⟨_, eq, _⟩ := h.block e
    exact .done eq

theorem Drive.trim (live : List Nat)
    (run : Run k r b ret recv out pc (keep s live) f) :
    Run k r b ret recv out pc s f :=
  run.extend (Extends.trim s live)

end Reloc

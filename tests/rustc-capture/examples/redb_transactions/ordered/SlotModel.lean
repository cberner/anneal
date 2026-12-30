-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SlotChoice

namespace MVCC.SlotChoice
open ControllerPath
open Slots (Flags Frame Item set bit)

variable {s : Flags} {e : Flow.Env} {f : Frame}

theorem secondary (s : Flags) :
    helper s true = some (.slot (bit (!s.primary))) := by
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem primary (s : Flags) :
    helper s false = some (.slot (bit s.primary)) := by
  rcases s with ⟨primary, _, _⟩
  cases primary <;> rfl

theorem clear (ok : holds s e f) (i) : holds s e (set f i none) := by
  intro j
  unfold Slots.set
  split
  · exact trivial
  · exact ok j

theorem put (ok : holds s e f) (i) (v x) (agree : represents s v x) :
    holds s (Flow.put e i v) (set f i x) := by
  intro j
  unfold Slots.set Flow.put
  by_cases eq : j = i
  · subst j
    simp only [beq_self_eq_true, ite_true]
    exact agree
  · simp only [ite_eq_right eq, beq_eq_false_iff_ne.mpr eq]
    exact ok j

theorem initial (s) : holds s .input (Slots.start .state) := by
  intro i
  unfold Slots.start Slots.set
  split
  · rename_i eq
    subst i
    rfl
  · trivial

theorem owner (ok : holds s e f) (h : f 1 = some .state) : e 1 = .input 1 := by
  have typed := ok 1
  rw [h] at typed
  exact typed

theorem read (ok : holds s e f) {a k n}
    (lit : MirView.operand e a = .lit k) (bit : scalar f a = some n) : k = n := by
  unfold scalar at bit
  split at bit
  · split at bit
    · rename_i value eq
      have typed := ok 2
      rw [eq] at typed
      change e 2 = .lit k at lit
      cases typed.1.symm.trans lit
    · cases bit
  · cases bit

theorem model (s) : Models (machine s) (holds s) := by
  constructor
  · exact fun _ _ _ _ _ env => read env
  · intro e pc stmt f g ok performed
    cases performed with
    | live | dead => exact clear ok _
    | pending state =>
      exact put ok 2 _ _ ⟨congrArg (fun v => Flow.Value.field v 2) (owner ok state), rfl⟩
    | borrow state => exact put ok _ _ _ (congrArg (fun v => Flow.Value.field v 0) (owner ok state))
    | result => exact put ok _ _ _ (ok _)
  · intro e pc edge f g ok performed
    cases performed with
    | branch => exact clear ok _
    | primary =>
      rw [primary]
      exact put (clear ok _) _ _ _ (.inr ⟨rfl, rfl⟩)
    | secondary =>
      rw [secondary]
      exact put (clear ok _) _ _ _ (.inl ⟨rfl, rfl⟩)
    | jump | done => exact ok

-- Read off the output of an already admitted step. This projection
-- needs only the fields that determine the output. Perform checks
-- the other operands, type, block number and callee.
private def projected (s : Flags) (x : Frame) : Instruction → Option Frame
  | .statement (.live i) | .statement (.dead i) => some (set x i none)
  | .statement (.assign _ (.use ..)) => some (set x 2 (some (.scalar (bit s.pending))))
  | .statement (.assign _ (.borrow _ _ ⟨i, [.deref]⟩)) => some (set x 0 (x i))
  | .statement (.assign ⟨i, _⟩ (.borrow ..)) => some (set x i (some .header))
  | .edge (.switch ..) => some (set x 2 none)
  | .edge (.call _ _ 3 _) => some (set (set x 4 none) 3 (helper s true))
  | .edge (.call _ _ 5 _) => some (set (set x 6 none) 5 (helper s false))
  | .edge (.jump _) | .edge .done => some x
  | _ => none

private theorem output {pc op x y} (step : Perform s pc op x y) :
    some y = projected s x op := by
  cases step <;> rfl

theorem single (s) : TypedPath.Deterministic (machine s) := by
  intro pc op x y z first second
  exact Option.some.inj ((output first).trans (output second).symm)

end MVCC.SlotChoice

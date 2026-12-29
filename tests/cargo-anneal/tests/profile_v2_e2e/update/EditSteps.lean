-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditStepsSpec
import CallerReplay
import ForwardSpan
import Init.RCases

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine
open Dispatch Spec

variable {σ : Type} {e : Engine σ} {f : Stub σ}
  {x y z : σ} {id pc d i fuel : Nat}

-- At a service call the ordinary stepper must refuse the external
-- body. In particular it cannot also step or finish the public call.
theorem one : Determinate e (serve e f) := Caller.one

theorem accepted {e : Engine σ} {x y : σ} {id : Nat}
    (h : edge e x y id = true) : Called e x y id :=
  Caller.called h

theorem advanced (h : advance e x = some y) : e.tick x = .step y := by
  unfold advance at h
  split at h
  · rename_i step
    cases h
    exact step
  · cases h

theorem leading (h : lead e id pc fuel i x = some z) : Lead e id pc i x z := by
  induction fuel generalizing x i with
  | zero => cases h
  | succ _ ih =>
    rw [lead] at h
    split at h
    · cases h
    · rename_i frame active
      split at h
      · rename_i body noSys code
        split at h
        · rename_i yes
          simp only [Bool.and_eq_true, Nat.beq_eq] at yes
          have here : Here e id pc i x :=
            ⟨frame, active, noSys, yes.1.1, yes.1.2, yes.2⟩
          split at h
          · cases h
          · rename_i block found
            split at h
            · rename_i done
              cases h
              exact .stop here active code found (Nat.beq_eq.mp done)
            · split at h
              · rename_i state tick
                split at h
                · rename_i same
                  exact .more here (advanced tick) (Nat.beq_eq.mp same) (ih h)
                · cases h
              · cases h
        · cases h
      · cases h

theorem next (h : proceed e f x = some y) : Next e (serve e f) x y := by
  unfold proceed at h
  split at h
  · rename_i step
    cases h
    exact .tick step
  · rename_i stuck
    split at h
    · rename_i moved
      split at h
      · rename_i allowed
        cases h
        exact .external (accepted allowed) ⟨moved, stuck⟩
      · cases h
    · cases h
  · cases h

theorem passive (h : resumeAtDepth e f d fuel x = some z) :
    ∃ path, Segment e (serve e f) d x z path := by
  induction fuel generalizing x with
  | zero => cases h
  | succ _ ih =>
    rw [resumeAtDepth] at h
    split at h
    · rename_i step
      split at h
      · rename_i done
        cases h
        exact ⟨_, .stop (next step) (Nat.beq_eq.mp done)⟩
      · split at h
        · rename_i more
          obtain ⟨_, tail⟩ := ih h
          exact ⟨_, .more (next step) more tail⟩
        · cases h
    · cases h

end EditCheck

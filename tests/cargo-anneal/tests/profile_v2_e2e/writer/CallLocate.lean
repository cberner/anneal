-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CallResume

namespace CallPause
open Spec Dispatch TreeFlow Update Update.Machine EditCheck EditCheck.Worker

variable {σ : Type} (w : Worker σ) (m : Call.Method)

-- Find the unique invocation of the next layer. Only the original
-- wrapper check can accept the arguments, return and publication count.
noncomputable def locate (name : Nat) (l : Call.Layer) :
    Nat → Nat → Regs → σ → Option σ
  | 0, _, _, _ => none
  | n + 1, pc, s, x =>
    match lead w.t.e name pc 40 0 x, step l.body pc s with
    | some z, some (u, .jump j) =>
      match advance w.t.e z with
      | some y => locate name l n j u y
      | none => none
    | some z, some (u, .invoke callee xs dst j) =>
      if Nat.beq callee l.target then advance w.t.e z
      else
        match (Machine.passive m l).call callee xs,
              w.t.trail (w.t.e.depth z) 80 z with
        | some (v, changed), some (y, _) =>
          locate name l n j (Public.resumeAt u dst v changed) y
        | _, _ => none
    | _, _ => none

variable {w m}

theorem nested {f g : σ → Option (Reply σ)}
    {name layer budget pc s due x r point}
    (seen : locate w m name layer budget pc s x = some point)
    (extendsRun : ∀ v, f point = some v → g point = some v)
    (h : wrap w.t name m layer f budget pc s due x = some r) :
    wrap w.t name m layer g budget pc s due x = some r := by
  unfold wrap at h ⊢
  induction budget generalizing pc s due x with
  | zero => cases h
  | succ n ih =>
    rw [wrapTo] at h
    rw [wrapTo]
    rw [locate] at seen
    split at h
    · rename_i _ _ _ _ block act
      simp only [block, act] at seen
      split at h
      · rename_i _ next
        simp only [next] at seen
        split at h
        · rename_i yes
          rw [ite_eq_left yes]
          exact ih seen h
        · cases h
      · cases h
    · rename_i _ _ _ _ _ _ block act
      simp only [block, act] at seen
      split at h
      · rename_i args
        rw [ite_eq_left args]
        split at h
        · rename_i target
          rw [ite_eq_left target] at seen ⊢
          split at h
          · rename_i _ next
            rw [next] at seen
            cases seen
            split at h
            · rename_i inside
              rw [ite_eq_left inside]
              split at h
              · rename_i reply
                rw [extendsRun _ reply]
                exact h
              · cases h
            · cases h
          · cases h
        · rename_i other
          rw [ite_eq_right other] at seen ⊢
          split at h
          · rename_i _ _ _ _ passive active
            simp only [passive, active] at seen
            split at h
            · rename_i yes
              rw [ite_eq_left yes]
              exact ih seen h
            · cases h
          · cases h
      · cases h
    · exact h
    · cases h

end CallPause

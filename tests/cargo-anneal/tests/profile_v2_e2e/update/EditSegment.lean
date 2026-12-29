-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditSegmentSpec
import EditLayer

namespace EditCheck
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Update Update.Machine
namespace Case

variable {σ : Type} {w : Case σ} {d i : Nat} {x y z : σ} {t : Regs}
  {path : List (σ × σ)}

theorem actual (h : core w x y t = true) : CoreResult w.e w.view.abi x y t := by
  intro f b bb op ops dst j frame body block term
  unfold core at h
  simp only [frame, body, block, term] at h
  split at h
  · rename_i seen
    exact (matched h).trans seen.symm
  · cases h

theorem crossed (h : trail w d i x = some (z, path)) :
    Segment w.e w.view.service d x z path := by
  induction i generalizing x path with
  | zero => cases h
  | succ _ ih =>
    rw [trail] at h
    split at h
    · cases h
    · rename_i first
      split at h
      · rename_i atDepth
        cases h
        exact .stop (EditCheck.next first) (Nat.beq_eq.mp atDepth)
      · split at h
        · rename_i above
          split at h
          · rename_i rest
            cases h
            exact .more (EditCheck.next first) above (ih rest)
          · cases h
        · cases h

theorem dropped {v} (h : discards w z v = true) :
    Dropping w.e w.view.abi z v := by
  unfold discards at h
  split at h
  · rename_i f active
    split at h
    · rename_i body sys call
      split at h
      · rename_i bb block
        split at h
        · rename_i term
          split at h
          · rename_i args
            simp only [Bool.and_eq_true, Nat.beq_eq] at h
            rw [same h.2] at args
            exact ⟨f, body, bb, _, _, active, sys, call, block, h.1.2,
              .inr ⟨_, _, term⟩, args⟩
          · cases h
        · rename_i term
          split at h
          · rename_i args
            simp only [Bool.and_eq_true, Nat.beq_eq] at h
            rw [same h.2] at args
            exact ⟨f, body, bb, _, _, active, sys, call, block, h.1, .inl term, args⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

end Case

namespace Worker

theorem agrees {id inputs label xs} (ok : expected id inputs label xs = true) :
    id = label ∧ inputs = xs := by
  obtain ⟨tag, args⟩ := Bool.and_eq_true _ _ |>.mp ok
  exact ⟨Nat.beq_eq.mp tag, same args⟩

theorem sameEvents {xs ys} (ok : events xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases ok
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> cases ok
    | cons y ys =>
      cases x with
      | call i as v =>
        cases y with
        | call j bs u =>
          obtain ⟨first, other⟩ := Bool.and_eq_true _ _ |>.mp ok
          obtain ⟨tag, args⟩ := agrees first
          cases tag
          cases args
          rw [ih other]
        | _ => cases ok
      | _ => cases y <;> cases ok

end Worker
end EditCheck

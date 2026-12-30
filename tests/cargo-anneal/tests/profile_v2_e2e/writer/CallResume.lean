-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CallPause

namespace CallPause
open Trusted.MirSemantics
open Spec Dispatch TreeFlow Update Update.Machine EditCheck EditCheck.Worker

variable {σ : Type} (w : Worker σ) (resume : σ → Option σ)

-- Split the recursive insertion or deletion. Reuse the checker
-- immediately after it returns and for all preceding transfers.
def recursive : Direct.Transfer → Bool
  | .call code .. => Nat.beq code Site.descendInsert || Nat.beq code Site.descendDelete
  | _ => false

-- A checkpoint can split the trail between the call and the
-- return. Check the site when saving the call, then validate
-- the final edge against that same site's return link.
noncomputable def linked (x : σ) (last : Option (σ × σ)) :=
  match w.t.e.active x, last with
  | some f, some (r, _) =>
    match activeFrameBody w.t.e.program f with
    | some b =>
      match b.basicBlocks[f.blockIdx]? with
      | some bb =>
        match bb.terminator with
        | .call callee _ ⟨dst, []⟩ (some j) .unreachable =>
          returnedAt w.t.e callee r && Caller.parked w.t.e w.id f.blockIdx dst j r
        | _ => false
      | none => false
    | none => false
  | _, _ => false

private theorem together {w : Worker σ} {x : σ} {dst j : Nat} {path : List (σ × σ)}
    (start : callback w.t.e w.id dst j x [(x, x)] = true)
    (last : linked w x path.getLast? = true) :
    callback w.t.e w.id dst j x path = true := by
  cases path with
  | nil =>
    cases active : w.t.e.active x <;> simp only [linked, List.getLast?_nil, active] at last <;>
      cases last
  | cons edge more =>
    unfold callback at start
    split at start
    · rename_i f first more' active shape
      split at start
      · rename_i b plain source
        split at start
        · rename_i bb pos
          split at start
          · rename_i id args slot next op
            simp only [Bool.and_eq_true, Nat.beq_eq] at start
            obtain ⟨⟨⟨⟨name, atEnd⟩, rfl⟩, rfl⟩, _⟩ := start
            simp only [callback, active, plain, source, pos, op, name, atEnd, Nat.beq_refl,
              Bool.true_and]
            cases more with
            | nil => rfl
            | cons second rest =>
              have same : (edge :: second :: rest).getLast? = (second :: rest).getLast? := rfl
              rw [same] at last
              cases e : (second :: rest).getLast? with
              | none => rfl
              | some pair =>
                rcases pair with ⟨r, s⟩
                simp only [linked, e, active, source, pos, op] at last
                exact last
          · cases start
        · cases start
      · cases start
    · cases start

noncomputable def savedCall (n : Nat) (a : AtBlock σ) (z : σ) (t : Regs) :
    Direct.Transfer → Option (Nat × AtBlock σ)
  | .call code xs dst j =>
    match a.events, resume z with
    | .call label args v :: rest, some y =>
      if expected code xs label args &&
          argumentsAt w.t.e w.t.view.abi z (invokes w.t.fixed code) xs &&
          matchesData (w.t.view.abi.reg y dst) v &&
          !Nat.beq code Site.newRoot &&
          callback w.t.e w.id dst j z [(z, z)] &&
          Nat.beq (w.t.visible z) (w.t.visible a.state) &&
          Payment.timed w.q (.call code xs dst j) (w.t.visible z) (w.t.visible y) &&
          w.links a ⟨j, Direct.set t dst (some v), rest, a.drops, y⟩
            (.call code xs dst j) then
        some (n, ⟨j, Direct.set t dst (some v), rest, a.drops, y⟩)
      else none
    | _, _ => none
  | _ => none

-- Run this same prefix twice. First record the machine at the call,
-- then plug the verified result into the actual continuation.
noncomputable def seek {α : Type} (stop : Direct.Transfer → Bool)
    (act : Nat → AtBlock σ → σ → Regs → Direct.Transfer → Option α) :
    Nat → AtBlock σ → Option α
  | 0, _ => none
  | n + 1, a =>
    match lead w.t.e w.id a.pc 80 0 a.state, Direct.step w.b.code a.pc a.regs with
    | some z, some (t, op) =>
      if stop op then act n a z t op
      else
        match w.transfer z t a.events a.drops op with
        | some (b, path) =>
          if w.accounts op a.state z b.state path && w.links a b op then
            seek stop act n b
          else none
        | none => none
    | _, _ => none

noncomputable abbrev enter {α : Type}
    (act : Nat → AtBlock σ → σ → Regs → Direct.Transfer → Option α) :=
  seek w recursive act

def record (_ : Nat) (_ : AtBlock σ) (x : σ) (_ : Regs)
    (_ : Direct.Transfer) := some x

variable {w resume} {a b : AtBlock σ} {n k : Nat} {out : Reply σ}

def Valid (w : Worker σ) (resume : σ → Option σ) (x : σ) :=
  ∀ y, resume x = some y →
    ∃ path, w.t.trail (w.t.e.depth x) w.fuel x = some (y, path) ∧
      ascending w.t.posted (w.t.visible y) 0 path = true ∧ linked w x path.getLast? = true

private theorem resumed {z t op}
    (good : Valid w resume z) (h : savedCall w resume n a z t op = some (k, b))
    (tail : w.walk k b = some out) :
    ∃ b path, w.transfer z t a.events a.drops op = some (b, path) ∧
      (w.accounts op a.state z b.state path && w.links a b op) = true ∧
      w.walk n b = some out := by
  cases op <;> try cases h
  rw [savedCall] at h
  split at h
  · rename_i label args v rest y es exit
    obtain ⟨path, trace, ordered, paid⟩ := good y exit
    split at h
    · rename_i accepted
      simp only [Bool.and_eq_true] at accepted
      cases h
      refine ⟨_, path, ?_, ?_, tail⟩
      · have valid := together accepted.1.1.1.2 paid
        cases source : w.t.source <;>
          simp [Worker.transfer, es, trace, accepted, Case.control, source, valid]
      · simp [accounts, accepted, ordered]
    · cases h
  · cases h

-- The pause can be at a recursive descent or at the first leaf
-- build. Its validity is checked at the state found by this search.
theorem entered {x stop} (seen : seek w stop record n a = some x)
    (good : Valid w resume x)
    (h : seek w stop (savedCall w resume) n a = some (k, b))
    (tail : w.walk k b = some out) :
    w.walk n a = some out := by
  induction n generalizing a with
  | zero => cases h
  | succ n ih =>
    rw [seek] at h seen
    rw [walk]
    split at h
    · rename_i _ _ _ block action
      simp only [block, action] at seen ⊢
      split at h
      · rename_i recurs
        rw [ite_eq_left recurs] at seen
        cases seen
        obtain ⟨b, path, step, paid, ran⟩ := resumed good h tail
        simp only [step, paid, ite_true, ran]
      · rename_i other
        rw [ite_eq_right other] at seen
        split at h
        · rename_i _ _ next
          split at h
          · rename_i paid
            simp only [next, paid, ite_true] at seen
            simp only [next, paid, ite_true, ih seen h]
          · cases h
        · cases h
    · cases h

-- A cut before a block leaves that block and its unit of fuel for
-- the continuation. The intervening transfers still use the checker.
def save (i : Nat) (p : AtBlock σ) (_ : σ) (_ : Regs)
    (_ : Direct.Transfer) := some (i+1, p)

theorem continued {stop}
    (h : seek w stop save n a = some (k, b))
    (tail : w.walk k b = some out) :
    w.walk n a = some out := by
  induction n generalizing a with
  | zero => cases h
  | succ n ih =>
    rw [seek] at h
    split at h
    · rename_i _ _ _ block action
      split at h
      · unfold save at h
        cases h
        exact tail
      · rw [walk]
        simp only [block, action]
        split at h
        · rename_i _ _ next
          split at h
          · rename_i paid
            simp only [next, paid, ite_true, ih h]
          · cases h
        · cases h
    · cases h

end CallPause

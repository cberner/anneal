-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditAdvanceSpec
import StoreValues
import EditSegment
import RootWrites

namespace EditCheck.Worker
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete Update Update.Machine

variable {σ : Type} {w : Worker σ}

def Crossed (w : Worker σ) (z : σ) (t : Regs) (es : List Event) (ds : List Data)
    (op : Direct.Transfer) (a : AtBlock σ) (path : List (σ × σ)) :=
  Segment w.t.e w.t.view.service (w.t.e.depth z) z a.state path ∧
    ∀ j u tail rest, Take w.t.c w.q.effect t op es ds j u tail rest →
      a.pc = j ∧ a.regs = u ∧ a.events = tail ∧ a.drops = rest ∧
      Received w.t.e w.t.view w.t.c w.q z a.state path t u op

-- Every generated stamp has a kernel-checked path through the
-- projected writer, for any previous header in the root cell.
theorem written {c : Config} {edit st} (h : stamp c edit = some st) :
    Finish.Write c st.reply st.count st.writes st.root := by
  cases edit with
  | empty => cases h; exact Finish.empty c
  | keep p n => cases h; exact Finish.keep c p n
  | promote x n => cases h; exact Finish.collapsed c x n
  | branch b p n => cases h; exact Finish.built b c p n
  | leaf p image ids single q =>
    unfold stamp at h
    dsimp only at h
    split at h
    · rename_i fit
      split at h
      · rename_i i
        cases h
        exact Finish.leaf ⟨c, p, image, [i], q⟩ 0 (.word i) fit.1
      · cases h
        exact Finish.leaf ⟨c, p, image, ids, q⟩ 1 (indices ids) fit.1
      · cases h
    · cases h

private theorem generated {st} (h : w.planned = some st) :
    Finish.Write w.t.c st.reply st.count st.writes st.root := by
  unfold planned at h
  cases e : w.edit with
  | none => rw [e] at h; cases h
  | some edit => rw [e] at h; exact written (edit := edit) h

theorem finishes {z t es ds xs dst j a path}
    (h : w.commit z t es ds xs dst j = some (a, path)) :
    w.Crossed z t es ds (.finish xs dst j) a path ∧
      (dst ≠ 1000 → w.t.view.abi.cell a.state = a.regs 1000) := by
  unfold commit at h
  split at h
  · rename_i st label args v tail y pairs chosen run
    split at h
    · rename_i ok
      cases h
      have ok := ((Bool.and_eq_true _ _).mp ok).1
      simp only [Bool.and_eq_true] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨event, value⟩, args⟩, inputs⟩, result⟩, cell⟩, root⟩, valid⟩,
        replay⟩, write⟩ := ok
      obtain ⟨tag, equal⟩ := agrees event
      cases tag
      cases equal
      cases Option.some.inj (matched value)
      refine ⟨⟨Case.crossed run, ?_⟩, fun away =>
        (matched cell).trans (StoreFlow.fresh away).symm⟩
      intro j u es rest paid
      cases paid with
      | finish effect _ =>
        have rootOk := matched root
        cases Option.some.inj (rootOk.symm.trans effect)
        refine ⟨rfl, rfl, rfl, rfl, incoming args, matched result,
          (matched cell).trans rootOk.symm,
          valid, sameEvents replay, st.reply, st.count, st.root, same inputs, rootOk, ?_⟩
        rw [sameEvents write]
        exact generated chosen
    · cases h
  · cases h

theorem atLocal {z t es ds j a path}
    (h : w.localStep z t es ds j = some (a, path)) :
    w.t.control (Caller.workerSwitch w.t.e z t) = true ∧
    Segment w.t.e w.t.view.service (w.t.e.depth z) z a.state path ∧
    a.pc = j ∧ a.regs = t ∧ a.events = es ∧ a.drops = ds ∧
    CoreResult w.t.e w.t.view.abi z a.state t := by
  unfold localStep at h
  split at h
  · rename_i step
    split at h
    · rename_i ok
      cases h
      simp only [Bool.and_eq_true, Nat.beq_eq] at ok
      exact ⟨ok.1.1, .stop (.tick (advanced step)) ok.1.2,
        rfl, rfl, rfl, rfl, Case.actual ok.2⟩
    · cases h
  · cases h

-- Recover the checked link independently of the callback's data.
-- The calls and the root finisher share the same return rule.
theorem handed {z t es ds op a path} (source : w.t.source = .installed)
    (h : w.transfer z t es ds op = some (a, path)) :
    match op with
    | .call _ _ dst j | .finish _ dst j =>
      callback w.t.e w.id dst j z path = true
    | .drop _ j => release w.t.e w.id j z path = true
    | _ => True := by
  cases op with
  | call | finish | drop =>
    simp only [transfer, commit] at h
    split at h
    · split at h
      · rename_i ok
        cases h
        exact Case.checked ((Bool.and_eq_true _ _).mp ok).2 source
      · cases h
    · cases h
  | _ => exact True.intro

theorem transferOk {z t es ds op a path}
    (h : w.transfer z t es ds op = some (a, path)) :
    w.Crossed z t es ds op a path := by
  cases op with
  | jump j =>
    have info := atLocal h
    refine ⟨info.2.1, ?_⟩
    intro j u tail rest paid
    cases paid
    exact info.2.2
  | check p j =>
    have info := atLocal h
    refine ⟨info.2.1, ?_⟩
    intro j u tail rest paid
    cases paid
    obtain ⟨pc, regs, events, drops, _⟩ := info.2.2
    exact ⟨pc, regs, events, drops, True.intro⟩
  | call id xs dst j =>
    unfold transfer at h
    dsimp only at h
    split at h
    · rename_i run
      split at h
      · rename_i ok
        cases h
        simp only [Bool.and_eq_true] at ok
        have ok := ok.1.1
        obtain ⟨rfl, rfl⟩ := agrees ok.1.1
        refine ⟨Case.crossed run, ?_⟩
        intro j u tail rest paid
        cases paid
        refine ⟨rfl, rfl, rfl, rfl, incoming ok.1.2, ?_⟩
        simp only [Direct.set, Nat.beq_refl]
        exact matched ok.2
      · cases h
    · cases h
  | finish xs dst j => exact (finishes h).1
  | drop v j =>
    unfold transfer at h
    dsimp only at h
    split at h
    · rename_i run
      split at h
      · rename_i ok
        cases h
        refine ⟨Case.crossed run, ?_⟩
        intro j u es rest paid
        cases paid
        exact ⟨rfl, rfl, rfl, rfl, Case.dropped
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1).2⟩
      · cases h
    · cases h
  | done => cases h

end EditCheck.Worker

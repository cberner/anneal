-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ParkCloseSpec
import ParkResolve
import ParkActivate
import RetainFinish
import FilterClose
import Init.RCases

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data unit)
open Filter (side answer returned)

private theorem finish (a d b other settled saved owner) (r : Live) (failure : Option Data) :
    let v := waiting b
    let s := ends a d v other settled false
    let start : Effect := ⟨none, ends (r.before.owner owner) d r.current saved absent false⟩
    let post := r.exit owner d saved absent
    let es := [grab .endRef s d v, start.call .activate s d] ++
      work (r.before.owner owner) r.after.loans.now d r.before.state saved .finishRemovals (answer failure)
        r.after.state r.after.poisoned
    match failure with
    | some e => finishes .applyPending s d es ⟨some e, post⟩
    | none => finishes .applyPending s d (es ++ [r.park.call .park post d]) r.park := by
  dsimp only [Live.exit]
  generalize r.after = q
  obtain ⟨pos, ids, det, poison, rw, leaf, splice, loans⟩ := q
  cases failure <;> cases d <;> cases poison <;> exact ⟨rfl, .more 8 rfl (.done 15 rfl rfl)⟩

theorem applyPending (a d other settled) : Apply a d other settled := by
  refine ⟨fun _ => ⟨rfl, .done 6 rfl rfl⟩, fun _ => ⟨rfl, .done 6 rfl rfl⟩, ?_⟩
  intro b v s inspect
  exact ⟨fun _ _ => ⟨rfl, .done 13 rfl rfl⟩,
    fun owner r saved => ⟨Keep.cleanup .., finish a d b other settled saved owner r r.before.endResult⟩⟩

private theorem current (a d other settled) (r : Live) (failure : Option Data) :
    let s := ends (r.before.owner a) d r.current other settled false
    let post := r.exit a d other settled
    let es := [sound s none, grab .endRef s d r.current] ++
      work (r.before.owner a) r.after.loans.now d r.before.state other .finishRemovals (answer failure)
        r.after.state r.after.poisoned settled ++ [r.park.call .park post d]
    finishes .flushEnd s d es ⟨failure.or r.park.error, r.park.after⟩ := by
  dsimp only [Live.exit]
  generalize r.after = q
  obtain ⟨pos, ids, det, poison, rw, leaf, splice, loans⟩ := q
  cases failure <;> cases d <;> cases poison <;> exact ⟨rfl, .more 8 rfl (.done 13 rfl rfl)⟩

theorem flushEnd (a d other settled) : FlushEnd a d other settled := by
  refine ⟨fun _ => ⟨rfl, .done 9 rfl rfl⟩, ?_,
    fun r => ⟨Keep.cleanup .., current a d other settled r r.before.endResult⟩⟩
  intro v x
  obtain ⟨pending, payload⟩ := v
  cases pending <;> exact ⟨rfl, .done 14 rfl rfl⟩

private theorem outer (old out : Data) (c : Filter.Context) (tx : Option Data) (failed : Bool) :
    let v := c.self (.closed failed)
    let a := Filter.publicHandle old tx
    let b := Filter.publicHandle v tx
    let e := Event.mk .extractClose [old] (returned out v)
    Writes .publicClose [a] [e] out b ∧
    Writes .publicDrop [a] (e :: Filter.poison tx failed) unit b := by
  cases tx <;> cases failed <;> exact ⟨⟨rfl, .done 3 rfl rfl⟩, ⟨rfl, .done 14 rfl rfl⟩⟩

theorem close (s x y) : Close s x y := by
  obtain ⟨f, mid⟩ := x
  obtain ⟨g, after⟩ := y
  refine ⟨?_, ?_⟩
  · cases f <;> exact ⟨rfl, .done 4 rfl rfl⟩
  · intro pred lost
    refine ⟨?_, Filter.afterClose _ _ _, fun tx => outer ..⟩
    cases f <;> cases g <;> cases lost <;> exact ⟨rfl, .done 20 rfl rfl⟩

private theorem run (a d other settled act) :
    let s := Action.input a d other settled act
    ∃ es, finishes .flushEnd s d es (Action.result s act) := by
  obtain ⟨failed, quiet, busy⟩ := flushEnd a d other settled
  cases act with
  | poisoned v => exact ⟨_, failed v⟩
  | rest v x => exact ⟨_, quiet v x⟩
  | active r => exact ⟨_, (busy r).2⟩

theorem bothEnds (a b l r o s v n) : Both a b l r o s v n := by
  intro eq
  refine ⟨run a .front o s l, ?_, close ..⟩
  rw [eq]
  exact run b .back v n r

theorem progress : Progress :=
  ⟨law, endsCorrect, bound, parked, saved, seek,
    fun _ _ _ order route base small p sum b d fault =>
      resume order route base small p sum b d fault,
    activate, repair, applyPending, flushEnd, close, bothEnds⟩

end TableProgress.Park

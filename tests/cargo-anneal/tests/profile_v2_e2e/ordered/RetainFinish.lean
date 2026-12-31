-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RetainFinishSpec
import RetainLoop
import FlushSeek
import ScanSeek
import Init.RCases

namespace TableProgress.Keep
open Spec Point TableApi
open Dispatch (Data unit)

theorem cleanup (a r) : Cleanup a r := by
  obtain ⟨pos, ids, pins, poison, rewrite, leaf, splice, loans⟩ := r
  refine ⟨⟨rfl, ?_⟩, rfl⟩
  cases poison with
  | true => exact .done 10 rfl rfl
  | false =>
    cases pos with
    | none => cases rewrite <;> exact .done 18 rfl rfl
    | some page =>
      cases ids with
      | nil => cases rewrite <;> exact .done 18 rfl rfl
      | cons _ _ => cases rewrite <;> cases leaf <;> exact .done 26 rfl rfl

private theorem forward (cfg root pred lo hi es v b next)
    (lower : Output .keepBounds (boundArgs cfg root pred lo hi) es v 5 b (Update.account cfg next) none) :
    Forward cfg root pred lo hi es v b next := by
  refine ⟨lower, ?_⟩
  intro name t u
  refine ⟨?_, ?_, ?_⟩
  · cases b <;> exact ⟨rfl, .done 12 rfl rfl⟩
  · intro left right
    subst lo; subst hi
    cases b <;> exact ⟨rfl, .done 12 rfl rfl⟩
  · intro fixed x y left right
    subst lo; subst hi
    cases b <;> cases fixed <;> exact ⟨rfl, .done 12 rfl rfl⟩

private theorem helper (cfg root pred w cmp lo hi m rows pos fault) :
    let a : Flush.Owner := ⟨Filter.pool cfg, root⟩
    Helper cfg ⟨a, pred, w, cmp, hi, m⟩ lo rows pos fault := by
  intro a
  let p := Plan.mk a pred w cmp hi m
  let r := process p lo rows pos fault
  refine ⟨rfl, scan .., ⟨cleanup .., cleanup .., (cleanup a r.finalState).2⟩, rfl, ?_⟩
  generalize process p lo rows pos fault = x
  unfold Result.more Result.finalState
  cases x.error <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem body (cfg hdr pred lo hi w cmp m rows pos fault) :
    Body cfg (present hdr) pred lo hi w cmp m rows pos fault :=
  ⟨helper .., forward _ _ _ _ _ _ _ _ _ ⟨rfl, _, rfl, rfl, rfl, trivial⟩⟩

theorem guarded : Guarded := by
  intro s h t ord route tree small sum fault lo hi legal root pool
  obtain ⟨z, good⟩ := Flush.refocus ord route tree small _ legal pool sum fault
  have copy := good
  obtain ⟨_, _, x, l, r, rows, cut, gap, _, _, reached⟩ := copy
  have suffix : t.rows.dropWhile (fun k => earlier s.cmp k (lower lo)) = r := by
    rw [rows, cut.suffix]
  subst r
  have witness := reached
  cases reached with
  | refused _ _ ret | interrupted _ _ _ _ ret =>
    exact ⟨_, x, _, none, some _, good, witness, rfl, ret,
      ⟨⟨l, rows, cut, gap⟩, rfl⟩, fun _ _ _ => body ..⟩
  | positioned _ seen _ _ ret =>
    exact ⟨_, x, _, some (Pop.atLeaf (Flush.located x _)), none, good, witness,
      rfl, ret, ⟨⟨l, rows, cut, gap⟩, _, seen, rfl⟩, fun _ _ _ => body ..⟩

theorem law : Law := by
  refine ⟨scan, cleanup, guarded, ?_⟩
  intro cfg pred lo hi
  refine ⟨forward _ _ _ _ _ _ _ _ _ ⟨rfl, _, rfl, rfl, rfl, trivial⟩, ?_⟩
  intro h root
  exact ⟨forward _ _ _ _ _ _ _ _ _ ⟨rfl, _, rfl, rfl, rfl, trivial⟩, fun _ _ _ _ _ _ => body ..⟩

end TableProgress.Keep

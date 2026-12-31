-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutChangeSpec
import MutPeek
import MutDelete
import MutCompare

namespace MutCursor
open Spec
open Scan (Data ok absent present)

variable {a : Profile} {i j : Image} {s t : State} {l r : List Entry}
  {z : Storage a} {first last : List Event}

private theorem move_from {pos}
    (here : Located z i s l r j pos (first ++ last))
    (applyRun : Inner .applyRun s [] accepted t first)
    (seek : Inner .settle t [] accepted (clean j.root pos) last)
    (d : Side) : Changes z i s l r d false := by
  cases observe (moving := true) (d := d) (allow := z.access.allow)
      (e := z.access.error) here.valid here.path with
  | inl read =>
    obtain ⟨_, _, _, _, _, seen, path, _⟩ := read
    refine .inl ⟨_, _, _, _, _, .moved here seen seen.gives, .resting here.valid path, ?_⟩
    have ran := ((changeGap false d _ _ _).1 _ _ applyRun).1 _ (seen.inner seek)
    rw [← List.append_assoc] at ran
    exact ran
  | inr fail =>
    obtain ⟨_, _, visit, _⟩ := fail
    have ran := ((changeGap false d _ _ _).1 _ _ applyRun).2 _ (visit_failure true visit seek)
    rw [← List.append_assoc] at ran
    exact .inr ⟨_, _, _, _, .visit here visit, ran⟩

private theorem remove_from {pos}
    (here : Located z i s l r j pos (first ++ last))
    (applyRun : Inner .applyRun s [] accepted t first)
    (seek : Inner .settle t [] accepted (clean j.root pos) last)
    (d : Side) : Changes z i s l r d true := by
  rcases prepare here.valid here.path z.access.allow d z.access.error with stop | hit | fail
  · obtain ⟨spent, _, visit⟩ := stop
    have ran := ((changeGap true d _ _ _).1 _ _ applyRun).1 _ (erase_empty visit seek)
    rw [← List.append_assoc] at ran
    exact .inl ⟨_, _, _, _, _, .exhausted here spent visit, .resting here.valid here.path, ran⟩
  · obtain ⟨tree, x, _, view, path, has, visit⟩ := hit
    obtain ⟨e, _, _, pick⟩ := select view path has visit
    cases answer : z.remove j tree x (d.slot x) with
    | failed why root =>
      have ran := ((changeGap true d _ _ _).1 _ _ applyRun).2 why (pick.fail seek root why)
      rw [← List.append_assoc] at ran
      exact .inr ⟨_, _, _, _, .pop here pick answer, ran⟩
    | grant p g =>
      obtain ⟨k, applied, pair, erased⟩ := pick.commit here.valid g
      have next := applied.2.2.2.2.2.2.2.1
      have action := pick.erase seek k.root (p.key (d.slot x) e) (p.value (d.slot x))
      have ran := ((changeGap true d _ _ _).1 _ _ applyRun).1 _ action
      rw [← List.append_assoc] at ran
      exact .inl ⟨_, _, _, _, _, .removed here pick ⟨g, answer⟩ applied pair erased,
        .postponed next erased.2.1 erased.2.2.2.2.2.1, ran⟩
  · obtain ⟨_, _, visit⟩ := fail
    have ran := ((changeGap true d _ _ _).1 _ _ applyRun).2 _ (erase_failed visit seek)
    rw [← List.append_assoc] at ran
    exact .inr ⟨_, _, _, _, .visit here visit, ran⟩

private theorem after_apply (step : AppliedRun z i s l r j t first)
    (run : Inner .applyRun s [] accepted t first)
    (ready : Ready a j t l r) (idle : t.run = absent)
    (d : Side) (erase : Bool) : Changes z i s l r d erase := by
  cases ready.locate idle z with
  | inl done =>
    obtain ⟨pos, last, settled, valid, path⟩ := done
    have here : Located z i s l r j pos (first ++ last) :=
      ⟨⟨_, _, _, step, settled, rfl⟩, valid, path⟩
    cases erase
    · exact move_from here run settled.ran d
    · exact remove_from here run settled.ran d
  | inr fail =>
    obtain ⟨_, fail⟩ := fail
    refine .inr ⟨_, _, _, _, .settle step fail, ((changeGap erase d _ _ _).1 _ _ run).2 _ ?_⟩
    cases erase
    · exact settle_failure true d fail.ran
    · exact erase_denied d fail.ran

theorem changing : Changing := by
  intro a i s l r ready d erase z
  cases ready with
  | resting valid path =>
    exact after_apply .idle (applied (no_run _ _ true)) (.resting valid path) rfl d erase
  | @postponed k l r valid rows cut =>
    have empty : Body .flush (reseeking i.root k) [.bits 1] accepted
        (clean i.root absent) [] := no_run i.root absent true
    exact after_apply .deferred (applied empty) (.postponed valid rows cut) rfl d erase
  | waiting w has =>
    cases dispatch_flush (w.pending has) z z.resume with
    | inl done =>
      obtain ⟨_, _, _, resumed, run⟩ := done
      exact after_apply (.flushed resumed) (applied run)
        (.resting resumed.ready.1 resumed.ready.2) rfl d erase
    | inr fail =>
      obtain ⟨_, t, _, _, stopped, run⟩ := fail
      have same : t.stash absent = t := by rw [← stopped.clear]; rfl
      refine .inr ⟨_, _, _, _, .flush stopped, (changeGap erase d _ _ _).2 _ ?_⟩
      exact same ▸ applied run

end MutCursor

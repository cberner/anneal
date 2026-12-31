-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutInsertSpec
import MutService
import MutCompare
import MutSwitch

namespace MutCursor
open Spec
open Scan (Data absent)

variable {a : Profile} {i j : Image} {h : Home} {desc : Bool} {xs : List Entry}
  {z : Storage a} {s t : State} {pos : Data} {log first : List Event}
  {l r : List Entry} {why : Error}

theorem Ready.state (ready : Ready a i s l r) (clear : s.pending = absent) :
    ∃ pos run, s = ⟨i.root, pos, run, absent, false⟩ := by
  cases ready with
  | resting | waiting => exact ⟨_, _, rfl⟩
  | postponed => cases clear

theorem Start.same (step : Start z i desc s l r j h xs log) :
    (h.live desc xs).before = l ∧ (h.live desc xs).after = r := by
  cases step with
  | keep => exact ⟨rfl, rfl⟩
  | fresh _ opened =>
    obtain ⟨_, front, back, _⟩ := opened
    rw [← front, ← back]
    cases desc <;> simp [InsertRun.State.before, InsertRun.State.after, Home.live, Home.front]

theorem StartFault.clear {image} (fail : StartFault z i desc s l r why t log image) :
    t.pending = absent := by
  cases fail with
  | flush _ stopped => exact stopped.clear
  | read => rfl

def Started (z : Storage a) (i : Image) (s : State) (l r : List Entry) (desc : Bool) :=
  (∃ j h xs log, Start z i desc s l r j h xs log ∧ Window a j h desc xs ∧
    Body .ensureRun s [direction desc] accepted (h.cursor j desc xs) log) ∨
  ∃ why t log image, StartFault z i desc s l r why t log image ∧
    Body .ensureRun s [direction desc] why.result t log

theorem Source.start (source : Source z i desc s l r j pos first)
    (valid : Valid a j) (path : At a j pos l r)
    (call : ∀ {out result t log}, InsertionReply out result →
      Body .openRun (clean j.root pos) [direction desc] out t log →
      Body .ensureRun s [direction desc] out t (first ++ log)) :
    Started z i s l r desc := by
  cases normalize (allow := z.access.allow) (desc := desc) (e := z.access.error)
      valid path with
  | inl ok =>
    obtain ⟨_, _, opened⟩ := ok
    exact .inl ⟨_, _, _, _, .fresh source opened, opened.1.window valid desc,
      call .done opened.ran⟩
  | inr error =>
    obtain ⟨_, _, fail⟩ := error
    exact .inr ⟨_, _, _, _, .read source fail, call (.error _) (fail.ran desc)⟩

theorem Ready.start (ready : Ready a i s l r) (clear : s.pending = absent)
    (z : Storage a) (desc : Bool) : Started z i s l r desc := by
  cases ready with
  | resting valid path =>
    exact Source.start .idle valid path (fun reply opened => begin_run reply desc opened)
  | postponed => cases clear
  | @waiting h old xs w has =>
    by_cases same : desc = old
    · cases same
      exact .inl ⟨_, _, _, _, .keep has, w, continue_run i h _ xs⟩
    cases dispatch_flush (w.pending has) z z.resume with
    | inl ok =>
      obtain ⟨_, _, _, done, ran⟩ := ok
      exact Source.start (.reverse same done) done.ready.1 done.ready.2
        (fun reply opened => reverse_run reply same ran opened)
    | inr error =>
      obtain ⟨_, _, _, _, fail, ran⟩ := error
      exact .inr ⟨_, _, _, _, .flush same fail, reverse_error same ran⟩

end MutCursor

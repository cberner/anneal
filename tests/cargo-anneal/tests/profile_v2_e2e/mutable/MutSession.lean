-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutChange
import MutRecovery
import MutInsert

namespace MutCursor
open Spec
open Scan (Data ok)

variable {a : Profile} {i : Image} {s : State} {l r : List Entry}
  {z : Storage a} {req : Request}

private theorem stop {why t log recovery} (ready : Ready a i s l r)
    (fail : Failure z i s l r req why t log recovery)
    (ran : Public req.method s req.args (req.error why) t true log) :
    Stopped z i s l r req :=
  ⟨_, _, _, _, fail, ran, cleanup ready fail⟩

private theorem accepted_put {desc e j t u v out log}
    (put : Put z i s l r desc e j t u v out log) :
    out = accepted ∨ out ≠ accepted := by
  cases put with
  | added => exact .inl rfl
  | large | refused => exact .inr fun eq => (by cases eq)

theorem progress : Progress := by
  intro a i s l r ready req legal z
  cases req with
  | peek d =>
    cases peeking _ _ _ _ _ ready d z with
    | inl done =>
      obtain ⟨out, t, log, peeked, gives, next, ran⟩ := done
      exact .inl ⟨i, t, l, r, ⟨ok out, log, .skip⟩,
        ⟨rfl, rfl, rfl, rfl, out, rfl, peeked, gives⟩, ran, next⟩
    | inr fail =>
      obtain ⟨_, _, _, _, why, ran⟩ := fail
      exact .inr (stop ready why ran)
  | change erase d =>
    cases changing _ _ _ _ _ ready d erase z with
    | inl done =>
      obtain ⟨_, _, _, _, _, answer, next, ran⟩ := done
      exact .inl ⟨_, _, _, _, _, answer, ran, next⟩
    | inr fail =>
      obtain ⟨_, _, _, _, why, ran⟩ := fail
      exact .inr (stop ready why ran)
  | insert d e =>
    cases inserting _ _ _ _ _ ready d e legal z with
    | inl done =>
      obtain ⟨j, t, u, v, out, log, put, next, effect, ran⟩ := done
      rcases accepted_put put with ok | no
      · exact .inl ⟨j, t, u, v, ⟨out, log, .put e⟩,
          ⟨put, effect, .inl ⟨ok, rfl⟩⟩, ran, next⟩
      · exact .inl ⟨j, t, u, v, ⟨out, log, .skip⟩,
          ⟨put, effect, .inr ⟨no, rfl⟩⟩, ran, next⟩
    | inr fail =>
      obtain ⟨_, _, _, _, why, ran⟩ := fail
      exact .inr (stop ready why ran)

-- The client controls the number and direction of calls. Each call
-- has its own finite execution, even if a client never exhausts a side.
theorem session (plan : Requests a) (legal : Legal plan) (ready : Ready a i s l r)
    (last : Storage a) : Session a i s l r plan last := by
  induction plan generalizing i s l r with
  | nil =>
    exact ⟨_, _, _, _, _, _, .done, .inl ⟨rfl, closing _ _ _ _ _ ready last false⟩⟩
  | cons head rest ih =>
    obtain ⟨req, z⟩ := head
    cases progress _ _ _ _ _ ready req (legal req z (.head _)) z with
    | inr fail =>
      exact ⟨_, _, _, _, _, _, .done, .inr ⟨req, z, rest, rfl, fail⟩⟩
    | inl done =>
      obtain ⟨_, _, _, _, _, call⟩ := done
      obtain ⟨_, _, _, _, _, _, history, endState⟩ :=
        ih (fun q f mem => legal q f (.tail _ mem)) call.next
      refine ⟨_, _, _, _, _, _, .step call history, ?_⟩
      cases endState with
      | inl endOk =>
        exact .inl ⟨congrArg (List.cons (req, z)) endOk.1, endOk.2⟩
      | inr fail =>
        obtain ⟨q, f, tail, split, stopped⟩ := fail
        exact .inr ⟨q, f, tail, congrArg (List.cons (req, z)) split, stopped⟩

theorem sessions : Sessions := by
  intro a i valid high b bound fetch plan legal last
  cases opening.progress _ _ valid high b bound fetch.allow fetch.error with
  | inr fail => exact .inr fail
  | inl done =>
    obtain ⟨_, _, _, _, arrived, path, split, ran⟩ := done
    exact .inl ⟨_, _, _, _, arrived, split, path, ran,
      session plan legal (.resting valid path) last⟩

end MutCursor

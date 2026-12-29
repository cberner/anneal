-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import VersionedPrefix
import PhysicalIntervals
import PhysicalRun

namespace Update.Descent.Versioned
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine
open Public Machine.Caller
open Machine.Payment (History ordered charges)
open Machine.Publications (Arrived Complete writes)
open Physical (Matches)

variable {σ τ : Type}

variable {fixed : Bool} {k : Bytes} {d : Subcall}
    {e : Engine σ} {a : Adapter σ τ} {db : Direct.Backend τ}
    {c : Config} {id : Nat} {b : Direct.Instance} {init : Regs}
    {q : Schedule} {input : σ → Prop} {pc : Nat} {s : Regs}
    {es : List Event} {ds : List Data} {x : σ}
    {h : History τ} {pos : σ → Nat}

theorem posts {z y : σ} {path : List (σ × σ)} {depth : Nat}
    (pub : a.published = charges q pos)
    (span : Segment e a.service depth z y path)
    (moves : path.all (ordered pos) = true) :
    pos z ≤ pos y ∧
    path.flatMap a.published = Payment.batch q (pos z) (pos y) := by
  induction span with
  | stop =>
    refine ⟨of_decide_eq_true (Bool.and_eq_true _ _ |>.mp moves).1, ?_⟩
    rw [pub, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  | @more start mid finish path _ _ _ ih =>
    obtain ⟨step, rest⟩ := Bool.and_eq_true _ _ |>.mp moves
    have up : pos start ≤ pos mid := of_decide_eq_true step
    obtain ⟨le, billed⟩ := ih rest
    refine ⟨Nat.le_trans up le, ?_⟩
    rw [List.flatMap_cons, billed, pub]
    exact Physical.combine up le

-- Transfer the run on the recorded versions to the private states
-- on the very same transitions. This includes the returning edge.
theorem paid {z y : σ} {path : List (σ × σ)}
    {pre ops post : List Request}
    (pub : a.published = charges q pos) (valid : h.Valid db)
    (start : Matches db c h 0 (pos z) pre)
    (here : Matches db c h (pos z) (pos y) ops)
    (split : q.requests = pre ++ ops ++ post)
    (span : Segment e a.service (e.depth z) z y path)
    (moves : path.all (ordered pos) = true)
    (link : Versions a h pos path) :
    Pays a db c path ∧ path.flatMap a.published = ops := by
  have ran := (Physical.transitions span moves (Nat.le_refl _) valid
    (start.join here) split).2
  refine ⟨?_, (posts pub span moves).2.trans (start.slice here split)⟩
  intro edge member
  obtain ⟨x, y⟩ := link edge member
  rw [x, y, pub]
  exact ran edge member

end Update.Descent.Versioned

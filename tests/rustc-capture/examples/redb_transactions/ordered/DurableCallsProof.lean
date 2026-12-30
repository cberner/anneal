-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableRecords
import SubmitRunProof
import PublishSiteProof

namespace MVCC.DurableCalls
open Outcome

variable {batch : DurableTurns.Batch} {r : ReturnCode.Repair} {restore : Bool} {released : List Nat} {p : Path}
  {s : Stack} {M : Type} {h : Header M} {w : Draft M}

theorem once {out : WriterMemory.Result M}
    (ran : HeaderFrames.ResultOf h w.version s.publish out)
    (stop : s.post.bind PostCalls.Stack.memory = none) :
    Frames s h w out.header out.releases := by
  refine ⟨out, ran, ?_⟩
  rw [stop]
  exact ⟨rfl, rfl⟩

theorem twice {t : PostCalls.Commit} {system : Root} {io : Bool}
    (ran : HeaderFrames.ResultOf h w.version s.publish
      ⟨publish h w.version .immediate, [.immediate], false⟩)
    (mem : s.post.bind PostCalls.Stack.memory = some t)
    (next : HeaderFrames.ResultOf (publish h w.version .immediate) (Writers.extra w.version system)
      t.barrier (HeaderFrames.deferred (publish h w.version .immediate)
        (Writers.extra w.version system) io)) :
    let out := HeaderFrames.deferred (publish h w.version .immediate)
      (Writers.extra w.version system) io
    Frames s h w out.header (.immediate :: out.releases) := by
  refine ⟨_, ran, ?_⟩
  rw [mem]
  exact ⟨rfl, system, _, next, rfl, rfl⟩

theorem work {t : PostCalls.Stack} {b x xs job cfg}
    (ran : HeaderFrames.ResultOf h w.version s.publish
      ⟨publish h w.version .immediate, [.immediate], false⟩)
    (called : s.post = some t)
    (ok : PostCalls.Bound released (.freed b x xs job) (some t)) :
    let endAt := (Request.write cfg (.freed b x xs job)).expected
    Frames s h w (Writers.evolve h w endAt) (WriterNative.marks endAt) := by
  have saved := PostCalls.saved job t.memory ok.2
  cases arg : t.memory with
  | none =>
    rw [arg] at saved
    have only : s.post.bind PostCalls.Stack.memory = none := by rw [called]; exact arg
    cases job with
    | save => cases saved
    | _ => exact once ran only
  | some u =>
    rw [arg] at saved
    have extra : s.post.bind PostCalls.Stack.memory = some u := by rw [called]; exact arg
    cases job with
    | save sys io stored pin =>
      have both := twice (s := s) (w := w) (system := sys) (io := io)
        ran extra (saved.1 _ _ _)
      cases io <;> exact both
    | _ => cases saved

theorem frames (op : Bound batch r restore released p s) (h : Header M) (w : Draft M) :
    Frames s h w (Writers.evolve h w p.request.expected) (WriterNative.marks p.request.expected) := by
  have all := HeaderFrames.law M h w.version
  have post := op.post
  cases p with
  | disk e =>
    have valid := (PublishRun.unchanged (e.effective r.quick) M h w.version).2 _ op.memory
    apply once (w := w) valid
    cases eq : s.post with
    | none => rfl
    | some t => rw [eq] at post; cases post
  | write cfg sweep =>
    have valid := (all.2.2 cfg r.quick).2 _ op.memory
    change PostCalls.Bound released sweep s.post at post
    cases eq : s.post with
    | none =>
      rw [eq] at post
      cases sweep with
      | off => exact once valid (by rw [eq]; rfl)
      | _ => cases post
    | some t =>
      rw [eq] at post
      cases sweep with
      | off => cases post
      | extract | empty => exact once valid (by rw [eq]; exact post.2)
      | freed => exact work (cfg := cfg) valid eq post

theorem executed (op : Bound batch r restore released p s) :
    (p.atMemory r.quick).Seen s.publish := by
  cases p with
  | disk e => exact ((PublishRun.law.2 (e.effective r.quick)).1.2.1 _).mp op.memory
  | write cfg _ =>
    have checked := PublishRun.law.1 { cfg with two := r.quick || cfg.two }
    exact (checked.2.1 _).mp op.memory

theorem reason (op : Bound batch r restore released p s) : errorAt s.publish = p.error := by
  rw [errorAt, reply op]
  cases p with
  | disk e => exact PublishSite.law (e.effective r.quick) s.publish op.memory
  | write => rfl

theorem seen (op : Bound batch r restore released p s) : Seen batch r restore released p s :=
  ⟨SubmitCalls.seen op.submit, SubmitRun.selected.mp op.submit, executed op, reason op,
    PostCalls.seen op.post,
    (worker op).1, decision op, failed p, fun _ => frames op⟩

theorem law : Law := fun _ _ _ _ _ => ⟨available _ _ _ _ _, fun _ => seen⟩

end MVCC.DurableCalls

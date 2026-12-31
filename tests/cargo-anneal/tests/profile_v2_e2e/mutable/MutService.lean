-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutServiceSpec
import MutFlush

namespace MutCursor
open Spec
open Scan (Data absent)

variable {a : Profile} {i j : Image} {h : Home} {desc : Bool} {xs : List Entry}
  {z : Storage a} {s t : State} {pos : Data} {log : List Event} {q : Gap Bytes}
  {l r : List Entry} {f : Fetch} {why : Error}

theorem Rebuilt.valid (paid : Rebuilt z i h desc xs j q) : Valid a j := by
  have installed := paid.installed
  cases eq : z.allocate i h xs with
  | failed => rw [eq] at installed; cases installed
  | grant => rw [eq] at installed; exact installed.2.2.2.2.2.2.1

theorem Resumed.ready (done : Resumed z f i h desc xs j pos log) :
    Valid a j ∧ At a j pos (h.live desc xs).before (h.live desc xs).after := by
  cases done with
  | found paid _ path => exact ⟨paid.valid, path⟩

theorem Interrupted.clear {image} (stopped : Interrupted z f i h desc xs why t log image) :
    t.pending = absent := by cases stopped <;> rfl

-- Obtain the resulting image before asking to fetch from it. There
-- is no access to a newly allocated page on the failed-splice path.
theorem dispatch_flush (p : Pending a i h desc xs) (z : Storage a) (f : Fetch) :
    (∃ j pos log, Resumed z f i h desc xs j pos log ∧
      Body .flush (h.cursor i desc xs) [.bits 1] accepted (clean j.root pos) log) ∨
    ∃ why t log image, Interrupted z f i h desc xs why t log image ∧
      Body .flush (h.cursor i desc xs) [.bits 1] why.result t log := by
  obtain ⟨q, key⟩ := p.key
  cases request : z.allocate i h xs with
  | failed why root =>
    have ran := p.consume (root := root) key (.failed true why)
    rw [List.append_nil] at ran
    exact .inr ⟨_, _, _, _, .splice p request, ran⟩
  | grant b d supply =>
    obtain ⟨j, result⟩ := p.install supply
    have valid := result.2.2.2.2.2.2.1
    have target := p.target supply result key
    have paid : Rebuilt z i h desc xs j q := by
      refine ⟨p, ?_, target⟩
      rw [request]
      exact result
    cases search valid q f.allow f.error with
    | inl found =>
      obtain ⟨_, _, _, _, arrived, path, cut⟩ := found
      obtain ⟨rfl, rfl⟩ := target.2.2.1.unique cut (target.2.2.2.symm.trans path.rows)
      have ran := p.consume (root := j.root) key (.found (arrived.ran absent))
      exact .inl ⟨_, _, _, .found paid arrived path, ran⟩
    | inr err =>
      obtain ⟨_, fail⟩ := err
      have ran := p.consume (root := j.root) key (.denied f.error (fail.ran absent))
      exact .inr ⟨_, _, _, _, .seek paid fail, ran⟩

theorem Settled.ran (done : Settled z i l r s t log) :
    Inner .settle s [] accepted t log := by
  cases done with
  | stay eq =>
    have go := settled s
    rw [← eq] at go
    exact go
  | seek arrived _ => exact resume_seek (arrived.ran absent)

theorem Unsettled.ran (fail : Unsettled z i s log) :
    Inner .settle s [] z.settle.error.result (clean i.root absent) log := by
  obtain ⟨k, rfl, denied⟩ := fail
  exact resume_seek (denied.ran absent)

theorem Ready.settle (rdy : Ready a i s l r) (z : Storage a) :
    (∃ t log, Settled z i l r s t log ∧ Ready a i t l r ∧ t.pending = absent) ∨
    ∃ log, Unsettled z i s log := by
  cases rdy with
  | resting valid path => exact .inl ⟨_, _, .stay rfl, .resting valid path, rfl⟩
  | waiting w has => exact .inl ⟨_, _, .stay rfl, .waiting w has, rfl⟩
  | @postponed k l r valid rows cut =>
    cases search valid (.before k) z.settle.allow z.settle.error with
    | inl ok =>
      obtain ⟨_, _, _, _, arrived, path, split⟩ := ok
      obtain ⟨rfl, rfl⟩ := cut.unique split (rows.symm.trans path.rows)
      exact .inl ⟨_, _, .seek arrived path, .resting valid path, rfl⟩
    | inr err =>
      obtain ⟨log, denied⟩ := err
      exact .inr ⟨log, k, rfl, denied⟩

end MutCursor

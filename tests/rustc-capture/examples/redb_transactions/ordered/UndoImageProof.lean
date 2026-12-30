-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UndoImageClient
import TagImageProof
import UndoRunProof
import UndoCallsProof

namespace MVCC.UndoImage
open UndoRun

theorem available (old) (q : Request) : ∃ i : Calls TagImage.Memory, Started i old q := by
  obtain ⟨_, check⟩ := TagImage.available _ (UndoRun.Client.latch q.io)
  obtain ⟨_, action⟩ := TagImage.available _ (UndoRun.Client.checked q.io (q.change.getD false))
  obtain ⟨_, fixFlag⟩ := TagImage.available _
    (UndoRun.Client.repaired old (q.io || q.change.getD false))
  cases h : q.io with
  | true => exact ⟨⟨_, _, _, none⟩, check, action, fixFlag, h⟩
  | false =>
    obtain ⟨call, took⟩ := TagImage.available _
      (UndoRun.Client.arbitrary q.current q.original q.failed)
    exact ⟨⟨_, _, _, some call⟩, check, action, fixFlag, h, took⟩

variable {M : Type} {i : Calls M} {old : Bool} {q : Request} {ps : List Nat}
  {s : UndoCalls.Stack}

theorem drain {call : Option (TagImage.Invocation M)} {d}
    (called : Drain q call) (done : Released ps q.change q.io d) :
    Drained q ps call d := by
  cases call with
  | none =>
    have failure : q.io = true := called
    rw [failure] at done
    cases d with
    | none => exact failure
    | some => cases done
  | some growth =>
    have clear := called.1
    rw [clear] at done
    cases d with
    | none => cases done
    | some d =>
      have same : resize q.current q.original q.failed = q.change := by
        rw [Request.change, clear]
        rfl
      exact ⟨clear, RollFrames.seen done.1,
        TagImage.bound (c := q.growth) Links.law.allFinishMir.link_rollGrowth (shape _ _ _)
          called.2 ((done.2 _ _ _).mpr same)⟩

theorem applied (start : Started i old q) (raw : UndoCalls.Bound old q.io q.change ps s) :
    Applied i old q ps s := by
  have done := (UndoRun.bound _ _ _ _ _).mp raw
  have link := Links.law.allFinishMir
  exact ⟨raw, UndoCalls.seen raw,
    TagImage.bound link.link_checkLatch (latch _) start.check done.read,
    TagImage.bound link.link_rollback (checked _ _) start.work done.checked,
    TagImage.bound link.link_repair (repairFlag _ _) start.repair done.marked,
    drain start.drain done.released⟩

theorem same {a : Request} {t} (first : Applied i old a [] t)
    (second : Applied i old q [] s) : a.io = q.io ∧ a.change = q.change := by
  have mark := congrArg TagRun.Report.result (first.check.output.symm.trans second.check.output)
  change TagRun.Cell.result a.io = TagRun.Cell.result q.io at mark
  have io := TagRun.Cell.result.inj mark
  refine ⟨io, ?_⟩
  have one := first.drain
  have two := second.drain
  cases h : i.growth with
  | none =>
    rw [h] at one
    cases d : t.drain with
    | some => rw [d] at one; cases one
    | none =>
      rw [d] at one
      have failed : a.io = true := one
      rw [Request.change, Request.change, ← io, failed]
      rfl
  | some g =>
    rw [h] at one two
    cases h₁ : t.drain <;> rw [h₁] at one
    · cases one
    cases h₂ : s.drain <;> rw [h₂] at two
    · cases two
    have decisions := one.2.2.decisions.symm.trans two.2.2.decisions
    have eq := UndoRun.unique (a := resize a.current a.original a.failed)
      (b := resize q.current q.original q.failed) decisions
    rw [Request.change, Request.change, one.1, two.1, eq]

theorem law : Law := by
  refine ⟨available, ?_⟩
  intro M i old q start
  constructor
  · intro ps
    obtain ⟨s, valid⟩ := UndoCalls.available old q.io q.change ps
    exact ⟨⟨s, applied start valid⟩, fun _ => applied start⟩
  · intro a other
    obtain ⟨_, one⟩ := UndoCalls.available old a.io a.change []
    obtain ⟨_, two⟩ := UndoCalls.available old q.io q.change []
    exact same (applied other one) (applied start two)

end MVCC.UndoImage

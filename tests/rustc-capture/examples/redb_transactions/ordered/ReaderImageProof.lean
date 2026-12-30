-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderImageClient
import TagImageProof
import ReadServiceProof

namespace MVCC.ReaderImage
open GuardOps ReaderLive PublicMap

theorem available (a : Attempt) : ∃ i : Calls TagImage.Memory, Started i a := by
  obtain ⟨outer, begin⟩ := TagImage.available (beginCase a) (ReaderRun.Client.start _ _)
  obtain ⟨middle, allocate⟩ :=
    TagImage.available (ReaderRun.acquire (failure a)) (ReaderRun.Client.allocated _)
  obtain ⟨inner, register⟩ := TagImage.available (registerCase a) (ReaderRun.Client.track _)
  exact ⟨⟨outer, middle, inner⟩, begin, allocate, register⟩

variable {M : Type} {i : Calls M} {a : Attempt}

theorem linked (ok : Started i a) (stage : Stage) : ∃ s, Linked i a s ∧ s.stage = stage := by
  have links := Links.law.allTxReadMir
  obtain ⟨_, outer⟩ := (TagImage.law.2 (beginCase a) _ links.link_beginRead
    (ReaderRun.law.1 _ _) M i.outer ok.outer).1
  obtain ⟨_, allocated⟩ := (TagImage.law.2 (ReaderRun.acquire (failure a)) _
    links.link_allocateRead (ReaderRun.law.2.1 _) M i.allocated ok.allocated).1
  obtain ⟨_, register⟩ := (TagImage.law.2 (registerCase a) _ links.link_registerRead
    (ReaderRun.law.2.2.1 _) M i.register ok.register).1
  exact ⟨⟨_, _, _, stage⟩, ⟨outer, allocated, register⟩, rfl⟩

theorem unique {b s t} (first : Linked i a s) (other : Linked i b t) : b = a := by
  have worker := congrArg TagRun.Report.replies
    (first.register.output.symm.trans other.register.output)
  have result := congrArg TagRun.Report.result (first.outer.output.symm.trans other.outer.output)
  cases a with
  | early e =>
    cases b with
    | early f => cases e <;> cases f <;> cases worker <;> rfl
    | build => cases e <;> cases worker
  | build ok =>
    cases b with
    | early f => cases f <;> cases worker
    | build returned => cases ok <;> cases returned <;> cases result <;> rfl

theorem law (driver : LiveDriver.Law) : Law := by
  constructor
  · intro x r
    obtain ⟨i, start⟩ := available (r.attempt x)
    obtain ⟨s, complete⟩ := (ReadService.law.2.2 x r).1
    exact ⟨i, s.stage, start, complete.nested⟩
  intro M i a started
  constructor
  · intro b other
    obtain ⟨_, first, _⟩ := linked started .tracker
    obtain ⟨_, second, _⟩ := linked other .tracker
    exact unique first second
  intro f x service ready fits stage inner
  obtain ⟨s, stack, rfl⟩ := linked started stage
  have completed : ReadService.Completed x s a :=
    ⟨stack.outer.seen, stack.allocated.seen, stack.register.seen, inner⟩
  have live := ((driver f).2 x service ready).1 (attempt x a).2 service (.acquire s a)
    ⟨(ReadService.law.1 _ _ _).mpr completed, rfl, rfl⟩
  exact ⟨s, stack, rfl, (ReadService.law.2.1 x s a).mpr ⟨completed, fits⟩, live,
    live.observed.1⟩

end MVCC.ReaderImage

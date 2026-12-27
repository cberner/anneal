-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryObserved
import EntryDriven
import EntryRelease
import EntryVisibility
import EntryPrimitiveRun
import EntryReads
import EntryCuts
import PageSequence

namespace Direct
open Spec Dispatch TreeEdit TreeFlow PageLog TreeFlow.Grow TreeFlow.RemovePath

variable {b : Instance} {c : Config} {pick : Separator}

theorem inserted (byte : Bool) (pages : PageLog.Law) (body : InsertBytes b c pick) :
    Inserted byte b c pick := by
  intro σ a x d law live
  constructor
  · intro q buf k v input legal space
    obtain ⟨create, ok⟩ := body.1 d (a.read x) q buf k v input legal space
    exact ⟨observeCreate byte create, ok.written law rfl live⟩
  · intro h t w g u init cfg root right answers room
    have input : Inputs u.a.c d (a.read x) := cfg.symm ▸ init.1
    obtain ⟨put, tip, key, value, old, guard, edits⟩ :=
      Reads.Path.checked byte pages input answers
    have plan : Put pick d (a.read x) u.a true u.r u.rs u.ids := right ▸ put
    have grant := Reads.Up.checked room
    obtain ⟨_, _, path, ran, raised, ok⟩ := body.2 d (a.read x) h t u.a u.r u.rs u.ids
      (u.install g).1 (u.install g).2 init cfg root plan grant
    have top := observeRaise byte raised
    exact ⟨plan, grant, tip, key, value, old, guard, edits,
      ⟨top, insertRun answers path ran top⟩, ok.written law rfl live⟩

theorem deleted (byte : Bool) (pages : PageLog.Law) (body : DeleteKey b c pick) :
    Deleted byte b c pick := by
  refine ⟨fun k allow => observeEmpty byte (body.1 k allow), ?_⟩
  intro σ a x d law live
  constructor
  · intro h v t key allow sum init root opened
    obtain ⟨_, searched, miss, kept⟩ :=
      body.2.1 d (a.read x) h v t key allow sum init root opened
    have top := observeMiss byte miss
    refine ⟨⟨top, missRun searched top⟩, ⟨x, .nil _⟩, ?_⟩
    intro y run
    cases run
    exact ⟨live, kept⟩
  · intro h v j w g sum key u init cfg root depth single hit answers room
    obtain ⟨op, erase⟩ := Cuts.Path.checked answers
    have grant := Cuts.installed room
    obtain ⟨_, checked, path, _, ran, removed, wrote, valid, kept, ok⟩ :=
      body.2.2 j d (a.read x) h v u.t u.hs u.r u.rs u.ids sum
        (Cuts.install g u.r).1 (Cuts.install g u.r).2 key
        init cfg root depth single hit erase grant
    have one : j.n = 1 := by
      obtain ⟨i, val, ids, _⟩ := hit
      rw [Job.n, ids]
      rfl
    have result := checked.1.2.2
    rw [cfg, one] at result
    have replay := Replay.write init root result g room
    have top := observeRemove byte removed
    exact ⟨erase, grant, wrote,
      ⟨top, deleteRun answers path ran (replay _) top⟩,
      ok.guarded pages init.1.1 valid op.saved kept law rfl live⟩

theorem successful (proved : Production) : Successful := by
  have word : ∀ c, Inserted false Calls.insertWord (words c) (fun a _ => a) ∧
      Deleted false Calls.deleteWord (words c) (fun a _ => a) := by
    intro c
    obtain ⟨_, _, put, erase⟩ := proved.2.1 c
    exact ⟨inserted false PageLog.law put, deleted false PageLog.law erase⟩
  have bytes : ∀ c, Inserted true Calls.insertBytes (slices c) (byteSeparator none) ∧
      Deleted true Calls.deleteBytes (slices c) (byteSeparator none) := by
    intro c
    obtain ⟨_, _, put, erase⟩ := proved.2.2 c
    exact ⟨inserted true PageLog.law put, deleted true PageLog.law erase⟩
  refine ⟨headerLaw false, headerLaw true, word, bytes, visibility, Primitive.law, ?_, ?_⟩
  · intro c
    obtain ⟨_, _, put, erase⟩ := proved.2.1 c
    exact ⟨Primitive.inserting put (word c).1, Primitive.deleting erase (word c).2⟩
  · intro c
    obtain ⟨_, _, put, erase⟩ := proved.2.2 c
    exact ⟨Primitive.inserting put (bytes c).1, Primitive.deleting erase (bytes c).2⟩

end Direct

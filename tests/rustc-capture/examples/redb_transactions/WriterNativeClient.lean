-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterNative

namespace MVCC.WriterNative.Client
open Outcome Writers

variable {M : Type} (db : Database M) (w : Draft M) (saves : WriterAbort.Created)

-- Same outer error and invalidated allocator. The barrier failure
-- leaves the old version visible. The pin failure leaves the new one.
theorem eitherSide (run : Commits) (stored : Stored)
    (prior next : ReaderCounts.Other) (ok : db.readers.Valid) :
    let call := commit db w saves false false false
    let h := db.header
    let new := publish h w.version .deferred
    let r := Readers.install db.readers (latest h).user
    let t := Readers.install r w.version.user
    call (.barrier stored .io) =
      some ⟨⟨.before .deferred, h, true, true⟩, ⟨h, []⟩, ⟨true, true, saves⟩⟩ ∧
    call (.barrier stored (.register .add)) =
      some ⟨⟨.installed .deferred true, new, true, true⟩, ⟨new, [.deferred]⟩,
        ⟨true, true, saves⟩⟩ ∧
    Readers.Has t db.readers.next (Readers.first db.readers) (latest h).user ∧
    Readers.Has t r.next (Readers.first r) w.version.user := by
  intro call h new r t
  have early := (run M db w saves false false false
    (.barrier stored .io)).1 ⟨rfl, fun _ => rfl⟩
  have late := (run M db w saves false false false
    (.barrier stored (.register .add))).1 ⟨rfl, fun _ => rfl⟩
  have visible : latest new = w.version := late.2.1.2.2.2.2.2.2.1
  have held := (late.2.2 prior next ok).2.2.2
  change Readers.Has (Readers.install r (latest new).user) _ _ _ ∧
    Readers.Has (Readers.install r (latest new).user) _ _ (latest new).user ∧ _ at held
  rw [visible] at held
  exact ⟨early.1, late.1, held.1, held.2.1⟩

theorem disk (run : Commits) (cfg : Policy) (s : Root) :
    let call := commit db w saves true false false
    let h := db.header
    let first := publish h w.version .immediate
    let second := publish first (extra w.version s) .deferred
    let post := fun io => Request.write cfg (.freed true 4 [] (.save s io true .lock))
    call (.disk .resize) =
      some ⟨⟨.before .immediate, h, true, true⟩, ⟨h, []⟩, ⟨true, true, saves⟩⟩ ∧
    call (post true) =
      some ⟨⟨.installed .immediate true, first, true, true⟩,
        ⟨first, [.immediate]⟩, ⟨true, true, []⟩⟩ ∧
    call (post false) =
      some ⟨⟨.epilogue s true, second, true, true⟩,
        ⟨second, [.immediate, .deferred]⟩, ⟨true, true, []⟩⟩ ∧
    (latest second).user.id = w.version.user.id + 1 ∧ durable second = w.version := by
  intro call h first second post
  have paths := run M db w saves true false false
  have endCall := (paths (post false)).1 ⟨rfl, fun _ => rfl⟩
  have installed := endCall.2.1.2.2.2.2.2.2
  have visible : latest second = extra w.version s := installed.1
  exact ⟨((paths (.disk .resize)).1 ⟨rfl, fun _ => rfl⟩).1,
    ((paths (post true)).1 ⟨rfl, fun _ => rfl⟩).1, endCall.1,
    congrArg (fun v => v.user.id) visible, installed.2.1⟩

theorem partialRollback (abort : WriterAbort.Law) :
    let call := WriterAbort.run db.leak db.repair saves w.allocated
    call ⟨.implicitDrop, false, some true⟩ =
      some ⟨true, true, false, [], saves, [], w.allocated⟩ ∧
    call ⟨.implicitDrop, true, none⟩ =
      some ⟨true, db.repair, false, [], saves, w.allocated, []⟩ := by
  have casesOf := abort.2.2.2 M db w saves
  dsimp only
  rw [(casesOf ⟨.implicitDrop, false, some true⟩).1,
    (casesOf ⟨.implicitDrop, true, none⟩).1]
  cases db with
  | mk _ _ _ _ _ repair _ => cases repair <;> exact ⟨rfl, rfl⟩

end MVCC.WriterNative.Client

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderEvents

namespace MVCC.ReaderEvents.Client
open Isolation GuardOps PublicMap QueryCalls

theorem unavailable (law : Law) {f : File} {x : State} (ok : Valid (api f) x)
    {s : Store} {r : Root} (missing : (api f).resolve s r = none) :
    ¬Allowed f s r .table := by
  intro found
  have seen := (law f x ok).2.2 s r found
  rw [Api.present, missing] at seen
  cases seen

theorem denied (law : Law) {f : File} {x : State} (ok : Valid (api f) x) :
    Invoke f x (.failed .lock) x ∧ Effect x (.failed .lock) x := by
  have call : Invoke f x (.failed .lock) x := ((law f x ok).1 (.early .lock)).2
  exact ⟨call, ((law f x ok).2.1 _ _ call).2⟩

end MVCC.ReaderEvents.Client

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableCalls

namespace MVCC.DurableCalls.Client

-- An extraction error and a failed disk write both trip the latch.
-- Their frames and pollable results disagree about publication.
theorem installed (law : Law) {batch r t released cfg b s}
    (ran : Bound batch r t released (.write cfg (.extract b)) s) (err : PublishRun.Fault) :
    ¬Bound batch r t released (.disk err) s := by
  intro wrong
  have left := ((law _ _ _ _ _).2 s ran).decision
  have right := ((law _ _ _ _ _).2 s wrong).decision
  cases left.symm.trans right

theorem twoReleases (law : Law) (batch r t cfg b p sys)
    (M : Type) (h : Header M) (w : Draft M) :
    ∃ s, Bound batch r t [] (.write cfg (.freed b p [] (.save sys false false .add))) s ∧
      SubmitCalls.invalidated s.submit = true ∧
      Frames s h w (publish (publish h w.version .immediate)
        (Writers.extra w.version sys) .deferred) [.immediate, .deferred] := by
  obtain ⟨s, ran⟩ := (law batch r t [] (.write cfg (.freed b p [] (.save sys false false .add)))).1
  have trace := (law _ _ _ _ _).2 _ ran
  exact ⟨s, ran, trace.submit.store, trace.frames _ h w⟩

end MVCC.DurableCalls.Client

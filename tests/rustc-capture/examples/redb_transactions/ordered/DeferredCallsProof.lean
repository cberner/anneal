-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredRecords
import SubmitRunProof

namespace MVCC.DeferredCalls
open TypedCalls Outcome ReturnCode

variable {batch : DeferredTurns.Batch} {quick restore : Bool} {saved : Stored} {s : Stack} {r : Deferred}

theorem identified (ok : Bound batch quick restore saved s r) : decode s = some r := by
  have pin := ok.registration
  rw [decode, ok.memory.2]
  cases which : s.pin with
  | none =>
    rw [which] at pin
    cases r with
    | register _ => cases pin
    | _ => rfl
  | some t =>
    rw [which] at pin
    cases r with
    | io | lookup => cases pin
    | register p =>
      have hit : t.path = WriterPins.choices saved.more p := pin.2
      simp only [io, show Slots.bit false = 0 from rfl, hit]
      cases p <;> rfl

theorem pinned {more : Bool} {op : Option Call} (ok : PinCall more r op) :
    Registration more r op := by
  cases r with
  | io | lookup => cases op <;> exact ok
  | register p =>
    cases op with
    | none => cases ok
    | some t =>
      obtain ⟨_, found⟩ := registration more p
      have path := played Links.law.allPublishMir.link_register found (t := t) ok
      rw [← Links.law.allPublishMir.link_register.events, WriterPins.linked] at path
      have reply := postLaw.1 p more
      rw [Pin.run, path, Option.bind_some] at reply
      exact ⟨path, reply⟩

theorem seen (ok : Bound batch quick restore saved s r) : Seen batch quick restore saved s r := by
  obtain ⟨work, ret⟩ := (DeferredTurns.law _ _ _).2 _ ok.data
  exact ⟨identified ok, fun _ h v => ((HeaderFrames.law _ h v).1 _).2 _ ok.memory,
    pinned ok.registration, work, ret, SubmitCalls.seen ok.submit, SubmitRun.selected.mp ok.submit⟩

theorem law : Law :=
  fun _ _ _ _ _ => ⟨available _ _ _ _ _, fun _ h => seen h⟩

end MVCC.DeferredCalls

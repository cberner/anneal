-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OpenImageClient
import BuildImageProof

namespace MVCC.OpenImage
open GuardOps ReaderLive ReadService

variable {x : State} {a : Attempt} {M N E : Type} {i : Nested M N E}

theorem conditions (inner : Inside x i a) : Possible x a ∧ Fits x a := by
  cases a with
  | early e => cases i <;> cases e <;> first | exact ⟨trivial, trivial⟩ | cases inner
  | build ok =>
    cases i with
    | build frames =>
      have start : BuildImage.Started x ok frames := inner
      exact ⟨start.possible, LockImage.room start.pin⟩
    | _ => cases inner

theorem available (possible : Possible x a) (fits : Fits x a) :
    ∃ i : Sample, Started x i a := by
  obtain ⟨outer, init⟩ := ReaderImage.available a
  cases a with
  | early e =>
    cases e with
    | tracker => exact ⟨⟨outer, .tracker⟩, init, trivial⟩
    | snapshot =>
      obtain ⟨frame, seen⟩ := TagImage.available _ (ReaderRun.Client.pair true)
      exact ⟨⟨outer, .state frame⟩, init, seen⟩
    | _ => cases possible
  | build ok =>
    obtain ⟨frames, start⟩ := BuildImage.available (ok := ok) possible fits
    exact ⟨⟨outer, .build frames⟩, init, start⟩

theorem connect {stage} (inner : Inside x i a) (done : Inner x stage a) :
    Linked x i a stage := by
  cases a with
  | early e =>
    cases e <;> cases stage <;> cases i <;> solve
      | trivial
      | cases inner
      | cases done
      | exact TagImage.bound Links.law.allTxReadMir.link_snapshot
          (ReaderRun.law.2.2.2.1 true) inner done
  | build ok =>
    cases stage <;> cases i <;> solve
      | cases inner
      | cases done
      | exact BuildImage.bound inner done

theorem law (live : LiveDriver.Law) : Law := by
  refine ⟨fun _ _ => ⟨fun ⟨_, h⟩ => conditions h.2, fun h => available h.1 h.2⟩, ?_⟩
  intro M N E x i r start
  have space := (conditions start.2).2
  have result := (ReaderImage.law live).2 M i.outer (r.attempt x) start.1
  refine ⟨space, fun _ again => result.1 _ again.1, ?_⟩
  intro f s ready
  obtain ⟨_, completed⟩ := (ReadService.law.2.2 x r).1
  obtain ⟨stack, bound⟩ := result.2 f x s ready space _ completed.nested
  have returned : ReaderImage.Applied f x s i.outer (r.attempt x) stack.stage stack := by
    rw [bound.nested]
    exact bound
  exact ⟨stack, returned, connect start.2 bound.returns.1.nested, bound.returns,
    bound.result.observed, bound.result.failure⟩

end MVCC.OpenImage

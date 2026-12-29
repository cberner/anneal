-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FrameRun
import FrameTransferSpec

namespace Update.Frame
open Dispatch Trusted.MirAst

-- A real vector has a local alias. Treating the push as a service
-- would allow the caller to supply a result without updating it.
theorem localPush (v : Data) :
    let s := pack [(1, .alias 3), (2, v), (3, .vector [])]
    let code := TerminatorKind.coreCall .vecPush
      [.copy ⟨1, []⟩, .move ⟨2, []⟩] ⟨4, []⟩ (some 5) .unreachable
    (∃ t, Dispatch.finish s code = some (t, .assert_ (0 < 2 ^ 63) 5) ∧
        t 3 = some (.vector [v])) ∧
    ¬∃ q, respond s code (.core .vecPush [.alias 3, v] unit) = some q ∧ q.guard := by
  refine ⟨⟨_, rfl, rfl⟩, ?_⟩
  rintro ⟨q, ran, ok⟩
  cases ran
  have blocked := ok.2.2 (pack [(1, .alias 3), (2, v), (3, .vector [])])
    [.copy ⟨1, []⟩, .move ⟨2, []⟩] 4 5 rfl
  cases blocked

theorem computedFlag :
    Supplied [.test True] [.word 1] ∧ ¬Supplied [.test True] [.word 0] := by
  refine ⟨.inr ⟨[], True, true, rfl, rfl, ⟨fun _ => rfl, fun _ => trivial⟩⟩, ?_⟩
  rintro (same | ⟨xs, p, v, inputs, encoded, eq⟩)
  · cases same
  cases xs with
  | nil =>
    cases inputs
    have bit := eq.mp trivial
    subst v
    cases encoded
  | cons x xs =>
    have length := congrArg List.length inputs
    rw [List.length_append] at length
    cases length

-- Check the saved value at a raw Tree Borrows call site. A script
-- offering bytes from a different row cannot resume the same call.
theorem savedBytes (bs : Spec.Bytes) :
    let s := pack [(127, .bytes bs)]
    let reply := fun xs => Input.core .sliceToVecBytes [.bytes xs] (.bytes xs)
    (∃ q, resume WriteMir.body_137 59 s (reply bs) = some q ∧ q.guard ∧
      q.pc = 60 ∧ q.regs 125 = some (.bytes bs)) ∧
    ∀ xs, xs ≠ bs →
      ¬∃ q, resume WriteMir.body_137 59 s (reply xs) = some q ∧ q.guard := by
  refine ⟨⟨_, rfl, ⟨rfl, rfl, ?_⟩, rfl, rfl⟩, ?_⟩
  · intro t ops dst k read
    simp only [Dispatch.finish, Dispatch.transfer, Dispatch.Transfer.run, read]
    rfl
  intro xs different
  rintro ⟨q, ran, valid⟩
  cases ran
  have h : some [Data.bytes bs] = some [Data.bytes xs] := valid.2.1
  cases h
  exact different rfl

end Update.Frame

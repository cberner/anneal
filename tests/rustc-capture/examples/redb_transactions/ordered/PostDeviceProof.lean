-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PostDeviceClient
import DeviceImageProof
import TagRunProof

namespace MVCC.PostDevice
open ControllerPath MirEvidenceCommitMir

theorem passes (b a) : Pass b a := by
  cases a with
  | extract used =>
    cases used with
    | false => exact partialEmpty b
    | true => exact partialSome b
  | empty => exact noWork b
  | attempt next =>
    cases next with
    | flush => exact flush b
    | store => exact store b
    | checksum => exact checksum b
    | barrier => exact memory b
    | registered fail =>
      cases fail with
      | false => exact saved b
      | true => exact late b

theorem execution (b a) :
    ∃ vs y, Run body_epilogue (device (answers a)).machine (some 0) (initial b) vs y ∧
      observe vs y = expected b a := by
  have ok := passes b a
  unfold Pass check at ok
  rw [TagRun.driven] at ok
  cases ran : MirEval.run (device (answers a)) body_epilogue 104 (some 0) (initial b) with
  | none => rw [ran] at ok; cases ok
  | some pair =>
    obtain ⟨vs, y⟩ := pair
    rw [ran] at ok
    exact ⟨vs, y, (MirEval.sound ran).1, Option.some.inj ok⟩

theorem law : Law := by
  constructor
  · intro b a
    obtain ⟨vs, y, run, _⟩ := execution b a
    let v : DeviceImage.View TagRun.State TagRun.State := ⟨id, fun _ => True⟩
    refine ⟨⟨(device (answers a)).machine, v, initial b, vs, y⟩, run, ?_, trivial, rfl⟩
    constructor
    · intro pc code op x y here step valid effect
      exact ⟨effect, trivial⟩
    · intro pc code op x y k here operand valid edge value
      exact value
  intro M i b a h
  obtain ⟨run, final⟩ := DeviceImage.project h.steps h.valid h.run
  obtain ⟨vs, y, concrete, test⟩ := execution b a
  have det := (MirEval.law _ (device (answers a))).1
  refine ⟨final, h.initial ▸ run, fun ws z other => ?_, ?_⟩
  · exact TypedPath.samePath det (DeviceImage.project h.steps h.valid other).1 run
  · rw [h.initial] at run
    obtain ⟨path, result⟩ := TypedPath.samePath det run concrete
    rw [path, result, test]

end MVCC.PostDevice

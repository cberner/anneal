-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceCallClient
import DeviceImageProof

namespace MVCC.DeviceCall
open DeviceImage ControllerPath

theorem law : Law := by
  intro D q name link fuel ok
  unfold Passes at ok
  cases h : execute q fuel with
  | none => rw [h] at ok; cases ok
  | some pair =>
    obtain ⟨vs, y⟩ := pair
    rw [h] at ok
    obtain ⟨path, post⟩ := ok
    let sample : Sample D :=
      ⟨ReplayDevice.actual q.device ignoreState ignoreEvent q.initial vs y, tracked D⟩
    have start : Started q sample :=
      DeviceImage.law.2 _ _ q.device ignoreState ignoreEvent _ _ _ _ _ h
    obtain ⟨t, raw⟩ := (TypedPath.law _ _ _ link _ _ start.admitted).1
    refine ⟨⟨sample, start⟩, ⟨t, raw.used.1, raw.used.2.trans path⟩, ?_⟩
    intro M i began t used
    have actual := image began
    obtain ⟨blocks, last⟩ := TypedPath.samePath (MirEval.law _ q.device).1
      actual.projected (image start).projected
    have ds := (congrArg decisions blocks).trans path
    have checked := (TypedPath.law _ _ _ link _ _ began.admitted).2.1 t (ds.symm ▸ used)
    exact ⟨used, checked, actual, last.symm ▸ post⟩

end MVCC.DeviceCall

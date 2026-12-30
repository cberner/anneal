-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstGrantClient
import GrantImageProof
import GrowWrite
import PageSequence

namespace MVCC.FirstGrant
open FirstWrite PublicMap TableBytes Pages

theorem preserved {a : Seed} {f : File} (ok : FirstWrite.Checked a f) :
    (a.image f).length = a.reserve.length := by
  have build := TreeFlow.Grow.ready ok.pages.1 ok.size ok.room
  have sized := PageLog.sizedLeaf build
  exact (LeafBuild.build_prefix sized (List.append_nil _).symm).length

theorem law : Law := by
  intro f a h x j b pool ok
  obtain ⟨u, report⟩ := GrantImage.law _ _ _ _ _ _ ok.allocator
  have here : j.p = number a.page := congrArg number ok.page
  have enc := PageWord.encode ok.build.room.2.valid
  have extent : a.reserve.length = capacity f.size (number a.page) := by
    rw [capacity, enc.indices]
    exact ok.build.room.2.extent
  have keep := preserved ok.build
  refine ⟨⟨u, report⟩, ok.build.pages.1.1, ok.build.room.2.slice, keep,
    extent, ?_, ?_⟩
  · intro q room
    have minimal := report.helper.minimum
    rw [ok.allocator.same, ok.requested, here, enc.indices] at minimal
    exact minimal q room
  · obtain ⟨low, policy⟩ := ok.policy
    have len : (a.image f).length = capacity f.size j.p := by
      rw [here]
      exact keep.trans extent
    have given := report.apply low policy (fun _ => none)
      (fun _ _ h => by cases h) (a.image f) len
    rw [ok.page, here] at given
    exact .step .nil given

end MVCC.FirstGrant

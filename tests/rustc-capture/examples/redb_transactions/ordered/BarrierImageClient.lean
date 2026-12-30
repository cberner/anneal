-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BarrierImage

namespace MVCC.BarrierImage.Client

-- Reader visibility and the commit worker's Result tag must agree
-- even if different primitive invocations can yield the same value.
theorem released (law : Law) (V) (h : Header V) (v : Version V) :
    ∃ (i : Sample) (t : TypedCalls.Call), Applied i false t ∧
      ¬Started i true ∧ (output i).reply = some false ∧
      (BarrierRun.memory h v (output i).phase).exposed = publish h v .deferred ∧
      (BarrierRun.memory h v (output i).phase).releases = [.deferred] := by
  obtain ⟨i, call⟩ := law.1 false
  obtain ⟨⟨t, result⟩, _, fixed⟩ := law.2 _ i false call
  exact ⟨i, t, result, (fun bad => by cases fixed _ bad), result.reply.1,
    (result.visible _ h v).2⟩

end MVCC.BarrierImage.Client

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicSpec
import WriteCalls
import TableApiEdit

namespace Update.Public
open Spec Dispatch TreeFlow TreeFlow.Grow

variable {fixed : Bool} {c : Config} {b : Direct.Instance}
  {before after old : Data} {k v : Bytes}

theorem insert (key : Point.typed fixed k) (value : Point.typed fixed v)
    {es ds} (run : Direct.Returns c b (initial c (.bytes k) (.bytes v) before)
      none es ds (success (.fields [old, guard 0])) after) :
    Insert fixed c b before after k v old := by
  refine ⟨⟨es, ds, run⟩, encoded key, encoded value, ?_, ?_, ?_,
    TableApi.insert key value c before old⟩
  · cases fixed <;>
      exact .call rfl (.jump rfl (.call rfl (.jump rfl
        (.cut ⟨_, _, _, rfl, rfl, rfl, .jump rfl (.jump rfl
          (.cut ⟨_, rfl, rfl, rfl⟩))⟩))))
  · cases fixed <;> exact .done rfl rfl
  · refine ⟨setup fixed c slot, ?_⟩
    cases fixed <;>
      exact ⟨_, _, _, rfl, rfl, _, _, _, rfl, rfl, rfl,
        .jump rfl (.call rfl (.jump rfl (.jump rfl (.call rfl
          (.call rfl (.jump rfl (.call rfl (.jump rfl
            (.cut ⟨_, rfl, rfl, rfl⟩)))))))))⟩

theorem remove (key : Point.typed fixed k)
    {effect es ds} (run : Direct.Returns c b (Driver.initial c k true before)
      effect es ds (success old) after) :
    Remove fixed c b before after k old := by
  refine ⟨⟨effect, es, ds, run⟩, encoded key, ?_, ?_,
    TableApi.remove fixed c before k old⟩
  · cases fixed <;>
      exact .call rfl (.jump rfl
        (.cut ⟨_, _, _, rfl, rfl, rfl, .jump rfl (.cut ⟨_, rfl, rfl, rfl⟩)⟩))
  · refine ⟨setup fixed c slot, ?_⟩
    cases fixed <;>
      exact ⟨_, _, _, rfl, rfl, _, _, _, rfl, rfl, rfl,
        .jump rfl (.call rfl (.call rfl (.cut ⟨_, rfl, rfl, rfl⟩)))⟩

end Update.Public

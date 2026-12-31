-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OwnedSpec
import GuardRead
import TableMetadata

namespace TableRead.Owned
open Spec Dispatch

private theorem build (tb fixed : Bool) (g : Point.Guard) (tx : Data) :
    Build (program tb) fixed g tx (wrap g tx) := by
  cases tb <;> cases fixed <;>
    exact ⟨_, rfl, rfl, rfl, [], .done rfl rfl, .nil⟩

private theorem single (fixed : Bool) (g : Point.Guard) (b : Point.Backing) :
    Point.Functional (inner fixed g b) := by
  rintro _ _ _ _ ⟨_, _, v, a, _, rfl⟩ ⟨_, _, w, c, _, rfl⟩
  exact congrArg (Point.asValue fixed) (a.bytes.symm.trans c.bytes)

private theorem read (tb : Bool) {fixed g v} (value : Point.Delivers fixed g v)
    (tx : Data) {b} (live : Point.Held g.source b) :
    Read (program tb) fixed g b (wrap g tx) (Point.asValue fixed v) := by
  have actual : Fields.Slice b.bytes g.offset (g.offset + g.size) v := by
    rw [live.image.2]
    exact value.1
  cases tb <;> cases fixed <;>
    exact ⟨_, rfl, rfl, rfl, [.call _ _ _],
      .tick rfl .call (.done rfl rfl),
      .cons ⟨rfl, rfl, v, actual, value.2 b live, rfl⟩ .nil⟩

theorem law : Law := by
  constructor
  · intro tb fixed g tx out
    have run := build tb fixed g tx
    exact ⟨fun h => uniqueRun (fun _ _ _ _ bad => False.elim bad) h run,
      fun eq => eq.symm ▸ run⟩
  · intro fixed g v bytes bound typed
    have result := Point.delivers g.source bytes bound typed
    unfold Point.guardAt at result
    rw [Nat.add_sub_cancel_left] at result
    exact result
  · intro tb fixed g v value tx b live out
    have run := read tb value tx live
    exact ⟨fun h => uniqueRun (single fixed g b) h run, fun eq => eq.symm ▸ run⟩

end TableRead.Owned

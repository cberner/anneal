-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedRangeSpec
import ScanCalls
import ScanBounds

namespace Scan.Typed
open Spec

theorem named : ∀ tb, Named (program tb) := by
  intro tb
  cases tb <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem encoded (tb : Bool) (q : Input) : Encoded (program tb) q := by
  cases tb <;> cases q with
  | all fixed => cases fixed <;> rfl
  | _ => rfl

theorem forward (tb : Bool) (q : Input) (r : Option Page) :
    Forward (program tb) q r := by
  intro resolver hint out
  cases q with
  | all fixed =>
    cases fixed <;> cases tb <;> cases r <;>
      exact ⟨_, rfl, .call rfl (.call rfl (.done rfl rfl))⟩
  | _ =>
    cases tb <;> cases r <;>
      exact ⟨_, rfl, .call rfl (.call rfl (.done rfl rfl))⟩

private theorem created (tb : Bool) (q : Input) (w : World) (t : Option View) :
    ∃ v, Opens (program tb) q w t v ∧ Starts w t q.lower q.upper v := by
  cases t with
  | none =>
    exact ⟨empty, ⟨encoded tb q, forward tb q none, from_absent q.lower q.upper⟩,
      absent_root q.lower q.upper⟩
  | some t =>
    exact ⟨_, ⟨encoded tb q, forward tb q (some t.root),
      from_present t.root q.lower q.upper⟩, range_bounds t.root q.lower q.upper⟩

private theorem value {x y} (eq : ok x = ok y) : x = y := by
  cases eq
  rfl

theorem law : Law := by
  intro tb
  refine ⟨named tb, fun q => ⟨encoded tb q, forward tb q, ?_⟩⟩
  intro w t v
  obtain ⟨start, opened, called⟩ := created tb q w t
  constructor
  · intro direct
    have same := value (deterministic w direct.2.2 opened.2.2).1
    rw [same]
    exact called
  · intro old
    have same := value (deterministic w old called).1
    rw [same]
    exact opened

end Scan.Typed

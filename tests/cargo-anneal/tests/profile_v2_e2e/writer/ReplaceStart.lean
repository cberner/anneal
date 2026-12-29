-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReplaceLayout
import ReplaceTree
import PlanDeleteSpec

namespace Replace
open Trusted.MirSemantics Update Update.Machine Spec TreeFlow Dispatch
open Hit (c key row)
open WriterPage (page)
open Direct.Example (backend Cache)

noncomputable def tip : Cascade.Tip :=
  ⟨⟨c, page, Hit.image, 5, 0, key, value⟩, true, true, true,
    row 1 9, [row 0 8], [row 2 9]⟩

noncomputable def path := Direct.Reads.Path.leaf tip .edit
noncomputable def plan := Plan.insert 3 path Hit.root

-- Replacement writes one private version with the same page, root
-- and row count. The directory still has a live entry for this page.
def after : Cache := ⟨store, Hit.held.live, true⟩
def history : Payment.History Cache :=
  ⟨fun i => if Nat.beq i 0 then Hit.held else after, [(page, some result)]⟩

noncomputable def trial : Plan.Trial State Cache :=
  ⟨test, backend, history, 6040⟩

noncomputable def task : EditCheck.Worker State :=
  ⟨test, 84, Direct.Calls.insertWord, plan.q, 6040, plan.edit⟩

noncomputable def method := Call.put true c Hit.before key value
noncomputable def init := Grow.initial c (.bytes key) (.bytes value) Hit.before
noncomputable def check := task.check method init

theorem valid : trial.Valid true c 7 := by
  refine ⟨.ordinary, rfl, rfl, rfl, ?_⟩
  intro i p out seen
  cases i with
  | zero =>
    cases seen
    refine ⟨?_, ?_⟩
    · funext p
      change store p = PageLog.put Hit.db page (some result) p
      unfold store Hit.db PageLog.put
      split <;> rfl
    · funext p
      change Hit.held.live p = PageLog.put Hit.held.live page (Direct.mark (some result)) p
      unfold Hit.held Hit.dir Hit.directory PageLog.put
      dsimp only
      split <;> rfl
  | succ => cases seen

theorem issued : history.accepts backend c plan.q = true := by rfl

end Replace

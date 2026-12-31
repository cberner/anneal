-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FilterCloseSpec
import Init.RCases

namespace TableProgress.Filter
open Spec Point TableApi
open Dispatch (Data unit)

private theorem release (c : Context) (f : Finish) (p : Phase) (tx : Option Data) (next : Phase)
    (out : Data) :
    let before := publicHandle (c.view f p) tx
    let after := publicHandle (c.view f next) tx
    let e := Event.mk .extractClose [c.view f p] (returned out (c.view f next))
    Writes .publicClose [before] [e] out after ∧
    Writes .publicDrop [before] (e :: poison tx next.failed) unit after := by
  cases tx <;> cases next with
  | running => exact ⟨⟨rfl, .done 3 rfl rfl⟩, ⟨rfl, .done 14 rfl rfl⟩⟩
  | closed b | errored b =>
    cases b <;> exact ⟨⟨rfl, .done 3 rfl rfl⟩, ⟨rfl, .done 14 rfl rfl⟩⟩

theorem shutdown (c f p) : Shutdown c f p := by
  refine ⟨?_, ⟨rfl, .done 3 rfl rfl⟩, fun tx => release c f p tx (p.after f) _⟩
  cases p with
  | running =>
    obtain ⟨a, b, lost, _, _⟩ := f
    cases a <;> cases b <;> cases lost <;> exact ⟨rfl, .done 20 rfl rfl⟩
  | closed b | errored b => cases b <;> exact ⟨rfl, .done 20 rfl rfl⟩

theorem afterClose (c f p) : AfterClose c f p := by
  intro tx
  refine ⟨⟨rfl, _, rfl, rfl, rfl⟩, ?_⟩
  have stable : (p.after f).after f = p.after f := by cases p <;> rfl
  obtain ⟨_, inner, drop⟩ := shutdown c f (p.after f)
  have outer := (drop tx).2
  rw [stable] at outer inner
  exact ⟨outer, inner⟩

theorem finalize (c f p) : Finalize c f p := by
  refine ⟨?_, shutdown .., shutdown .., ?_, afterClose c f p⟩
  · obtain ⟨a, b, _, _, _⟩ := f
    cases a <;> exact ⟨rfl, .done 12 rfl rfl⟩
  · cases p <;> rfl

theorem latch (c f p) : Latch c f p := by
  cases p <;> exact ⟨rfl, .done 3 rfl rfl⟩

end TableProgress.Filter

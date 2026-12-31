-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FilterClientSpec
import FilterClose
import FilterLoop

namespace TableProgress.Filter
open Spec Point TableApi

private theorem wrap (a b : Dispatch.Data) (d : Scan.Side) (v tx) :
    Writes (exposed d) [publicHandle a tx]
      [⟨service d, [a], returned v b⟩] v (publicHandle b tx) := by
  cases d <;> exact ⟨rfl, .done 2 rfl rfl⟩

private theorem step (c u w d f x) : Step c u w d f x := by
  cases x with
  | found _ =>
    cases d <;> exact ⟨⟨rfl, .done 14 rfl rfl⟩, ⟨rfl, .done 2 rfl rfl⟩, wrap _ _ _ _⟩
  | fault _ =>
    refine ⟨finalize .., latch .., ?_⟩
    cases d <;> exact ⟨⟨rfl, .done 14 rfl rfl⟩, ⟨rfl, .done 2 rfl rfl⟩, wrap _ _ _ _⟩
  | exhausted =>
    refine ⟨finalize .., ?_⟩
    obtain ⟨a, b, _, _, _⟩ := f
    cases a <;> cases b <;> cases d <;> first
      | exact ⟨⟨rfl, .done 14 rfl rfl⟩, ⟨rfl, .done 2 rfl rfl⟩, wrap _ _ _ _⟩
      | exact ⟨finalize .., latch .., ⟨rfl, .done 14 rfl rfl⟩, ⟨rfl, .done 2 rfl rfl⟩, wrap _ _ _ _⟩

theorem session (c w f ds p n xs) : Session w f ds c p n xs := by
  induction ds generalizing c p n xs with
  | nil => exact finalize ..
  | cons d ds ih =>
    cases p with
    | running =>
      have ⟨bound, run⟩ := call c w d f n (orient d xs)
      exact ⟨bound, run, step .., ih ..⟩
    | closed _ | errored _ =>
      refine ⟨?_, ih ..⟩
      cases d <;> exact ⟨⟨rfl, .done 14 rfl rfl⟩, ⟨rfl, .done 2 rfl rfl⟩, wrap _ _ _ _⟩

theorem law : Law := by
  refine ⟨call, fun _ _ _ => ⟨finalize .., latch ..⟩, ?_⟩
  intro w cfg root pred x y
  refine ⟨?_, fun _ _ _ _ => session ..⟩
  cases w with
  | mk fixed _ _ _ _ _ _ _ => cases fixed <;> intro name <;> rfl

end TableProgress.Filter

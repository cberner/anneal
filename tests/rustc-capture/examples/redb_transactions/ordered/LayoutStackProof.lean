-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutStackClient
import LayoutBuildProof
import LayoutReadProof
import GrowRunProof

namespace MVCC.LayoutStack
open FileGrowth LayoutOps DeviceCall

theorem decode (f : Format) (x : Layout) : layout (build f x) = x := by
  by_cases h : x.tail = 0
  · rw [build, ite_eq_left h]
    exact congrArg (Layout.mk x.full) h.symm
  · rw [build, ite_eq_right h]
    rfl

theorem law : Law := by
  intro f x k fits stride
  obtain ⟨before, next⟩ := LayoutMath.law.2 _ _ _ fits stride
  have old := LayoutRead.law _ _ before
  have newLayout := LayoutRead.law _ _ next
  have construction := LayoutBuild.law.2 _ _ _ fits stride
  have grow := GrowRun.law _ _ _ fits
  refine ⟨old, newLayout, construction, ?_, ?_⟩
  · intro e
    obtain ⟨i, ran⟩ := construction.1.available
    obtain ⟨j, start⟩ := old.size.available
    obtain ⟨m, measured⟩ := newLayout.size.available
    obtain ⟨p, call⟩ := (grow e).available
    have done := DeviceCall.Client.outcome construction.1 ran
    refine ⟨⟨i, j, m, p⟩, build f (after f x k), ran, done.1, start, ?_, ?_⟩
    · rw [decode]
      exact measured
    · rw [decode]
      exact call
  · intro e M N t b entered
    have done := DeviceCall.Client.outcome construction.1 entered.compute
    have eq := Cell.built.inj (entered.value.symm.trans done.1)
    have same : format b = f := by rw [eq]; rfl
    have out : layout b = after f x k := by rw [eq, decode]
    have measured := entered.measured
    have started := entered.parent
    rw [same, out] at measured
    rw [out] at started
    have used := DeviceCall.Client.outcome (grow e) started
    refine ⟨eq, ⟨same, out⟩, (DeviceCall.Client.outcome old.size entered.before).1,
      ?_, ?_, started, ?_, used.1⟩
    · rw [same, out]
      exact (DeviceCall.Client.outcome newLayout.size measured).1
    · rw [out]
      exact done.2.1
    · rw [out]
      exact used.2.1

end MVCC.LayoutStack

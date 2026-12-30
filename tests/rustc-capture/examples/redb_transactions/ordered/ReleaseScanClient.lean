-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReleaseScan
import NativePostClient

namespace MVCC.ReleaseScan.Client
open Reclaim Isolation Isolation.Schedule Isolation.Schedule.Post
open NativePrepare.Client NativePost.Client

-- Same failed extraction and same first publication. The prefix of
-- zero rows leaves page 0 live. One row gives it back to the pool.
theorem before :
    Service db primary ready sentinel [] (.extract false) scanError ready :=
  .interrupted (ids := []) 0 table rfl (.start [] rfl)

theorem after :
    Service db primary ready sentinel [0] (.extract false)
      (Driver.interrupted primary { primary.work with disk := swept.disk }) released :=
  .interrupted (ids := [2]) 1 table rfl
    (.callback (.start (x := ready) (g := stage) [] rfl) 0 bitmap)

theorem swapped (law : Law) :
    scanError.store 0 = some (data 40) ∧ swept.disk.arena.store 0 = none ∧
    ∃ stack, PostCalls.Bound [] (.extract false) stack ∧
      ¬PostCalls.Bound [0] (.extract false) stack := by
  have first := (law _ _ _ _ _ _ _ _).2 _ before
  have second := (law _ _ _ _ _ _ _ _).2 _ after
  obtain ⟨stack, ok⟩ := first.1
  refine ⟨rfl, rfl, stack, ok, ?_⟩
  intro wrong
  cases (first.2 stack ok).1.symm.trans (second.2 stack wrong).1

end MVCC.ReleaseScan.Client

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutSeek

namespace MutCursor
open Spec
open Scan (Data absent ok)

theorem opened (high : Bool) (b : Endpoint Bytes) {root pos log}
    (search : Body .seek (clean root absent) [Scan.gap (boundary high b)] accepted
      (clean root pos) log) :
    Open high root b (ok (clean root pos).live) log := by
  have first := bound b
  have second := place high b search
  have last := new_cursor (clean root pos)
  apply Run.returns
  intro rest
  cases high <;> cases b with
  | unbounded =>
    exact .call (first _) rfl (.call (second _) rfl (.call (last rest) rfl (.done rfl)))
  | included k | excluded k =>
    exact .call (first _) rfl (.call (as_slice k _) rfl
      (.call (second _) rfl (.call (last rest) rfl (.done rfl))))

theorem failed_open (high : Bool) (b : Endpoint Bytes) {p e log} (n : Nat)
    (fault : Fault p (boundary high b) e log) :
    Open high (header p n) b e.result log := by
  have first := bound b
  have second := place high b (failed_seek n absent fault)
  apply Run.returns
  intro rest
  cases high <;> cases b with
  | unbounded =>
    exact .call (first _) rfl (.call (second rest) rfl (.done rfl))
  | included k | excluded k =>
    exact .call (first _) rfl (.call (as_slice k _) rfl (.call (second rest) rfl (.done rfl)))

end MutCursor

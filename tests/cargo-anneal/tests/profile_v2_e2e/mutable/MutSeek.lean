-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutSeekSpec
import MutAttach

namespace MutCursor
open Spec
open Scan (Data query absent present ok)

theorem read (p : Page) (v : Data) :
    Run .fetch [.mutable reader, .number p] v [reader] [get p v] :=
  fun _ => .event rfl (.done rfl)

theorem check (root pos run : Data) :
    Run .check [.shared (State.mk root pos run absent false).cursor] accepted [] [] :=
  fun _ => .done rfl

theorem vacant (pos : Data) (g : Gap Bytes) :
    Body .seek (clean absent pos) [Scan.gap g] accepted (clean absent absent) [] :=
  fun rest => .call (check absent pos absent rest) rfl (.done rfl)

theorem seek (p : Page) (n : Nat) (pos : Data) (g : Gap Bytes) (x : Scan.Focus) :
    Body .seek (clean (header p n) pos) [Scan.gap g] accepted
      (clean (header p n) (position x)) (descent p g x) := by
  intro rest
  refine .call (check (header p n) pos absent _) rfl (.event rfl (.event rfl ?_))
  apply Reached.done
  rfl

theorem failed_seek {p g e log} (n : Nat) (pos : Data) (fault : Fault p g e log) :
    Body .seek (clean (header p n) pos) [Scan.gap g] e.result
      (clean (header p n) absent) log := by
  intro rest
  cases fault with
  | root =>
    exact .call (check (header p n) pos absent _) rfl (.event rfl (.done rfl))
  | below =>
    exact .call (check (header p n) pos absent _) rfl
      (.event rfl (.event rfl (.done rfl)))

theorem bound (b : Endpoint Bytes) :
    Run .encodeBound [.shared (input b)] (Scan.bound b) [] [] := by
  cases b <;> exact fun _ => .done rfl

theorem as_slice (k : Bytes) :
    Run .boundBytes [.tag 113 [], .shared (.vector k)] (query k) [] [] :=
  fun _ => .done rfl

theorem from_bound (high : Bool) (b : Endpoint Bytes) :
    Run (if high then .fromUpper else .fromLower) [slice b]
      (Scan.gap (boundary high b)) [] [] := by
  cases high <;> cases b <;> exact fun _ => .done rfl

theorem new_cursor (s : State) :
    Run .newCursor [s.inner, transaction] s.live [] [] :=
  fun _ => .done rfl

theorem settled (s : State) :
    Inner .settle (s.stash absent) [] accepted (s.stash absent) [] :=
  fun _ => .done rfl

theorem resume_seek {root old pos k out log}
    (h : Body .seek (clean root old) [Scan.gap (.before k)] out (clean root pos) log) :
    Inner .settle ((clean root old).stash (present (.vector k))) []
      out (clean root pos) log := by
  have cb : Callback .reseek (.tag 102 [.shared (.vector k)]) (clean root old)
      out (clean root pos) log :=
    fun rest => .call (h rest) rfl (.done rfl)
  exact fun rest => .call (restore .reseek cb rest) rfl (.done rfl)

theorem place (high : Bool) (b : Endpoint Bytes) {root pos out log}
    (h : Body .seek (clean root absent) [Scan.gap (boundary high b)] out
      (clean root pos) log) :
    Inner (if high then .seekUpper else .seekLower)
      (clean root absent) [slice b] out (clean root pos) log := by
  have cb : Callback (if high then .upperBody else .lowerBody)
      (.tag (if high then 101 else 100) [.shared (slice b)])
      (clean root absent) out (clean root pos) log := by
    intro rest
    have f := from_bound high b
    cases b <;> cases high <;> exact .call (f _) rfl (.call (h rest) rfl (.done rfl))
  intro rest
  cases high
  · cases b <;> exact .call (restore .lower cb rest) rfl (.done rfl)
  · cases b <;> exact .call (restore .upper cb rest) rfl (.done rfl)

end MutCursor

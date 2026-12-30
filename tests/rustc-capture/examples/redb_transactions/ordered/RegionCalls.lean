-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RegionScan
import RetryFrames

namespace MVCC.RegionCalls
open BitmapOps RegionScan TypedCalls MirEvidenceBuddyMir

structure Try where
  lookup : Call
  attempt : Candidate.Failure

structure Log where
  retry : Call
  steps : List Try
  final : Call

-- Each lookup sees the region tracker left by the preceding retry.
-- It is the same order plane until the helper returns to grow.
def loop (lookup : Plane → List Plane → Option Nat → Call → Prop)
    (attempt : Candidate.Miss → Candidate.Failure → Prop)
    (last : List Plane) (hit : Option Nat) (final : Call) :
    Plane → List Probe → List Try → Prop
  | bits, [], [] => lookup bits last hit final
  | bits, t :: ts, u :: us =>
    lookup bits t.levels (some t.miss.region) u.lookup ∧ attempt t.miss u.attempt ∧
      loop lookup attempt last hit final (mark bits t.miss.region) ts us
  | _, _, _ => False

def find (_ : Plane) (_ : List Plane) (_ : Option Nat) (t : Call) :=
  Uses body_find [] t

def Bound (a : Grid) (low : Bool) (d : Nat) (hit : Option RetryFrames.Hit)
    (s : Plan) (log : Log) :=
  Ready a d (hit.map Prod.fst) s ∧
    RetryFrames.Bound low hit.isSome (misses s.steps) log.retry ∧
    loop find (Candidate.Failed a low d) s.last (hit.map Prod.fst) log.final s.bits
      s.steps log.steps

def get (bits : Plane) (levels : List Plane) : MirView.Service (Option Nat)
  | _, .call 1 _ [.result 0] => some (BitmapSearch.search bits levels)
  | x, _ => some x

def read (bits : Plane) (levels : List Plane) (hit : Option Nat) (t : Call) :=
  MirView.trace body_find [] = some t.events ∧
    ReaderFrames.Completed t (get bits levels) none hit

structure Seen (a : Grid) (low : Bool) (d : Nat) (hit : Option RetryFrames.Hit)
    (s : Plan) (log : Log) : Prop where
  parent : RetryFrames.Seen low (misses s.steps) hit d log.retry
  trace : loop read (Candidate.Exhaustion a low d) s.last (hit.map Prod.fst) log.final s.bits
    s.steps log.steps
  checked : Checked a d (hit.map Prod.fst) s.bits s.steps

def Law :=
  ∀ a low d hit s, (Ready a d (hit.map Prod.fst) s ↔ ∃ log, Bound a low d hit s log) ∧
    ∀ log, Bound a low d hit s log → Seen a low d hit s log

end MVCC.RegionCalls

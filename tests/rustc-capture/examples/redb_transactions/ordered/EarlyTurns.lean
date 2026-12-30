-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DurableTurns
import DeferredTurns

namespace MVCC.EarlyTurns
open Flow TypedCalls ReturnCode MirEvidenceCommitMir

-- Count completed iterations. On a store error, the failed call
-- follows these successes. The two earliest deferred errors occur
-- before the first extract_if.
def body : Durability → MirView.Body
  | .immediate => body_durableCommit
  | .deferred => body_volatileCommit

def repeatBefore {α : Type} (chunk : List α) : Nat → List α → List α
  | 0, tail => tail
  | n + 1, tail => chunk ++ repeatBefore chunk n tail

def path (n : Nat) (r : Repair) (e : Early) :=
  match e with
  | .pending | .firstFlush => e.path r
  | .store | .secondFlush | .finalize =>
    0 :: 0 :: repeatBefore [1] n ((e.path r).drop 2)
  | _ => repeatBefore [1, 0] n (e.path r)

-- Retain both operands of each error conversion. Follow calls on
-- either side of the data and system iterators, including the cut
-- between a successful sweep and a later preparation error.
def watch : Event → Bool
  | .call _ name _ =>
    name == "core::ops::Try::branch" ||
    name == "core::ops::FromResidual::from_residual" ||
    name == "core::iter::Iterator::next" ||
    name == "alloc::vec::Vec::<T, A>::push" ||
    name == TableMir.storeFor.path || name == TableMir.durableSweep.path ||
    name == TableMir.volatileSweep.path
  | .branch (.tag (.result _)) 1 | .branch (.result 59) 1 => true
  | _ => false

structure Site where
  source : Nat
  test : Nat
  ret : Nat

def failure : Early → Site
  | .data => ⟨7, 9, 12⟩
  | .hold => ⟨15, 16, 19⟩
  | .oldest => ⟨24, 25, 28⟩
  | .sweep => ⟨31, 32, 35⟩
  | .allocated => ⟨137, 37, 40⟩
  | .system => ⟨46, 47, 50⟩
  | .delete => ⟨52, 53, 56⟩
  | .repair => ⟨62, 63, 66⟩
  | .checksum => ⟨69, 70, 73⟩
  | .pending => ⟨3, 4, 8⟩
  | .firstFlush => ⟨15, 16, 19⟩
  | .store => ⟨34, 35, 38⟩
  | .secondFlush => ⟨40, 41, 44⟩
  | .finalize => ⟨43, 46, 49⟩

def Site.stop (a : Site) :=
  [tried a.test a.source, arm a.test 1, errorExit a.ret a.test]

def saving := [DurableTurns.next 4 2, arm 4 1,
  Event.call 7 TableMir.storeFor.path [.input 1, component 4 0, component 4 1]]

def previous := saving ++ [tried 9 7]
def sweep := Event.call 31 TableMir.durableSweep.path [.input 1, .result 30]
def holds := [DurableTurns.next 4 2, tried 16 15, tried 25 24, sweep]
def swept := holds ++ [tried 32 31, tried 37 137]
def erased := swept ++ [tried 47 46, tried 53 52]
def pending := Event.call 3 TableMir.volatileSweep.path [.input 1, .result 2]
def flush := [pending, tried 4 3, tried 16 15]
def pushed := [DeferredTurns.next 27 25, arm 27 1,
  Event.call 29 "alloc::vec::Vec::<T, A>::push" [.result 101, payload 27]]

def entering (r : Repair) : Early → List Event
  | .data => saving
  | .hold => [DurableTurns.next 4 2]
  | .oldest => [DurableTurns.next 4 2, tried 16 15]
  | .sweep => holds
  | .allocated => holds ++ [tried 32 31]
  | .system => swept
  | .delete => swept ++ [tried 47 46]
  | .repair => erased
  | .checksum =>
    match r with
    | .enabled => erased ++ [tried 63 62]
    | .blocked => erased ++ [.branch (.result 59) 1]
    | .off => erased
  | .pending => [pending]
  | .firstFlush => [pending, tried 4 3]
  | .store => [DeferredTurns.next 27 25]
  | .secondFlush => [DeferredTurns.next 27 25, tried 35 34]
  | .finalize => [DeferredTurns.next 27 25, tried 35 34, tried 41 40]

def calls (n : Nat) (r : Repair) (e : Early) :=
  let endAt := entering r e ++ (failure e).stop
  match e with
  | .pending | .firstFlush => endAt
  | .store | .secondFlush | .finalize => flush ++ repeatBefore pushed n endAt
  | _ => repeatBefore previous n endAt

def Law := ∀ n r e, Early.possible r e = true →
  (∃ t, Uses (body e.mode) (path n r e) t) ∧
    ∀ t, Uses (body e.mode) (path n r e) t →
      inspect t.events = some before ∧ e.checked t.events = true ∧
        t.events.filter watch = calls n r e

end MVCC.EarlyTurns

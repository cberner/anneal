-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LowestPlan
import ReaderFrames
import BuddyCode
import MirEvidenceBuddyMir

namespace MVCC.LowestLoop
open Flow ReclaimCode BuddyCode TypedCalls MirEvidenceBuddyMir

inductive Move where
  | miss
  | improve
  | retain

def moves (ts : List LowestPlan.Turn) : List Move :=
  ts.filterMap fun t => match t.decision with
    | .first => none
    | .miss => some .miss
    | .improve => some .improve
    | .retain => some .retain

def decision : Move → List Nat
  | .miss => [1, 0]
  | .improve => [1, 1, 1]
  | .retain => [1, 1, 0]

def down : Nat → List Nat
  | 0 => [0, 1]
  | n + 1 => 1 :: 0 :: 0 :: down n

def scan : List Move → Nat → List Nat
  | [], n => 0 :: down n
  | m :: ms, n => decision m ++ scan ms n

def path (ms : List Move) (n : Nat) := 0 :: scan ms n

-- Carry the actual symbolic values across both loops. A repeated
-- call site has the same origin on each visit. The event list keeps
-- the visits in execution order for the corresponding service.
structure Cursor where
  index : Value
  block : Value
  scale : Value

def initial : Cursor := ⟨payload 1, pair (payload 1) (.input 2), .lit 2⟩

def enter := [Event.call 0 BuddyMir.take.path [.input 1, .input 2],
  tried 1 0, arm 1 0, checked (add (.input 2)),
  .call 7 "core::ops::RangeInclusive::<Idx>::new" [val (add (.input 2)), member 1 2],
  iterator 8 (.result 7)]

def test (c : Cursor) (bit : Nat) :=
  let v := mul (payload 12) c.scale
  [arm 12 1, checked v, Event.branch (.op "Lt" [val v, c.index]) bit]

def visit (c : Cursor) (m : Move) :=
  let start := [next 10 (.result 8), arm 10 1,
    .call 12 BuddyMir.take.path [.input 1, payload 10]]
  let update := match m with
    | .miss => [arm 12 0]
    | .improve => test c 1 ++ [.call 17 BuddyMir.give.path
        [.input 1, .field c.block 0, .field c.block 1]]
    | .retain => test c 0 ++ [.call 19 BuddyMir.give.path [.input 1, payload 12, payload 10]]
  start ++ update ++ [checked (twiceIndex c.scale)]

def advance (c : Cursor) (m : Move) : Cursor :=
  let scale := val (twiceIndex c.scale)
  match m with
  | .improve => ⟨val (mul (payload 12) c.scale), pair (payload 12) (payload 10), scale⟩
  | _ => { c with scale }

def lower (b : Value) := sub (.field b 1) (.lit 1)

def child (b : Value) :=
  pair (.field (children (.field b 0)) 0) (val (lower b))

def divide (b : Value) :=
  let x := Value.field b 0
  [Event.branch (.op "Gt" [.field b 1, .input 2]) 1] ++ splitChecks x ++
    [checked (lower b), bitmap 30 (val (lower b)), disabled, disabled,
     clear 43 30 (.field (children x) 1), checked (lower b)]

def finish (i b : Value) :=
  let indices := pair (.field b 0) i
  [Event.branch (.op "Gt" [.field b 1, .input 2]) 0,
   .branch (.op "Eq" [.field indices 0, .field indices 1]) 1,
   .returned (just (.field b 0))]

def halves (i : Value) : Value → Nat → List Event
  | b, 0 => finish i b
  | b, n + 1 => divide b ++ halves i (child b) n

def leave := [next 10 (.result 8), arm 10 0]

def turns : Cursor → List Move → Nat → List Event
  | c, [], n => leave ++ halves c.index c.block n
  | c, m :: ms, n => visit c m ++ turns (advance c m) ms n

def calls (ms : List Move) (n : Nat) := enter ++ turns initial ms n

def Bound (ms : List Move) (n : Nat) (t : Call) :=
  Uses body_findLow (path ms n) t

def Seen (ms : List Move) (n : Nat) (t : Call) :=
  t.events = calls ms n ∧
    ∀ (S : Type) (act : MirView.Service S) x y,
      MirView.fold act x (calls ms n) = some y → ReaderFrames.Completed t act x y

def Law :=
  ∀ ms n, (∃ t, Bound ms n t) ∧ ∀ t, Bound ms n t → Seen ms n t

end MVCC.LowestLoop

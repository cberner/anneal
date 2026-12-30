-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimPolicy
import TypedSteps
import MirEvidenceTrimMir
import TrimMir

namespace MVCC.TrimTurns
open Flow TypedCalls MirEvidenceTrimMir

-- The reduction can be the entire tail, a capped minimum, or a
-- halved count. Keep its origin through the call to reduce_last_region.
inductive Calc where
  | all
  | part (many force : Bool)

def Calc.source : Calc → Value
  | .all => .result 5
  | .part _ true => .result 22
  | .part _ false => .op "Div" [.result 5, .lit 2]

def Calc.decisions : Calc → List Nat
  | .all => [1, 1]
  | .part many force => (if many then [1, 0] else [0]) ++ [if force then 1 else 0]

def index (v : Value) : Value := .field (.op "SubWithOverflow" [v, .lit 1]) 0

def read := [
  Event.call 1 TrimMir.layout.path [.field (.input 1) 0],
  .call 2 TrimMir.count.path [.result 1],
  .call 4 "tree_store::page_store::page_manager::InMemoryState::get_region"
    [.input 1, index (.result 2)],
  .call 5 TrimMir.trailing.path [.result 4],
  .call 6 TrimMir.pages.path [.result 4]]

def compare (c : Calc) := [Event.call 14 TrimMir.count.path [.result 1]] ++
  match c with
  | .part _ true => [.call 22 "core::cmp::min" [index (.result 6), .result 5]]
  | _ => []

def length := "tree_store::page_store::layout::DatabaseLayout::len"

def resize (c : Calc) := [
  Event.call 29 TrimMir.reduce.path [.result 1, c.source],
  .call 30 "tree_store::page_store::page_manager::InMemoryState::allocators_mut" [.input 1],
  .call 31 TrimMir.resizeRegions.path [.result 30, .result 1],
  .call 32 length [.result 1], .call 33 length [.result 1],
  .call 35 TrimMir.install.path [.field (.input 1) 0, .result 1]]

def calls : Event → Bool
  | .call .. => true
  | _ => false

-- An entire call can perform arbitrarily many forced reductions.
-- Taken alone this is a syntactic path. The allocator supplies
-- counts and the mode to select a path through the loop.
inductive Loop where
  | empty
  | scarce
  | zero (small : Bool) (c : Calc)
  | done (small : Bool) (c : Calc)
  | more (small : Bool) (c : Calc) (rest : Loop)

def test (small : Bool) (c : Calc) (rest : List Nat) :=
  (if small then [0, 1, 1] else [0, 0]) ++ (c.decisions ++ rest)

def path : Loop → List Nat
  | .empty => [1]
  | .scarce => [0, 1, 0]
  | .zero small c => test small c [1]
  | .done small c => test small c [0, 1, 0]
  | .more small c rest => test small c (0 :: 1 :: 1 :: path rest)

def actions : Loop → List Event
  | .empty | .scarce => read
  | .zero _ c => read ++ compare c
  | .done _ c => read ++ compare c ++ resize c
  | .more _ c rest => read ++ compare c ++ resize c ++ actions rest

def shrunk : Loop → Bool
  | .done .. | .more .. => true
  | _ => false

def result (flag : Bool) : Value :=
  .op "core::prelude::v1::Ok" [.lit (if flag then 1 else 0)]

def Law :=
  ∀ turn, (∃ t, Uses body_shrink (path turn) t) ∧
    ∀ t, Uses body_shrink (path turn) t →
      t.events.filter calls = actions turn ∧ t.state 0 = result (shrunk turn)

end MVCC.TrimTurns

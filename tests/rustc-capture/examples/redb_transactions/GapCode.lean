-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Protocol
import GapMir

namespace MVCC.GapCode
open Flow GapMir

inductive Motion where
  | next
  | prev
  | peekNext
  | peekPrev

def Motion.outer : Motion → Body
  | .next => GapMir.next
  | .prev => GapMir.prev
  | .peekNext => GapMir.peekNext
  | .peekPrev => GapMir.peekPrev

def Motion.wrap : Motion → Body
  | .next => wrapNext
  | .prev => wrapPrev
  | .peekNext => wrapPeekNext
  | .peekPrev => wrapPeekPrev

def Motion.inner : Motion → Body
  | .next => innerNext
  | .prev => innerPrev
  | .peekNext => innerPeekNext
  | .peekPrev => innerPeekPrev

def Motion.back : Motion → Bool
  | .next | .peekNext => false
  | .prev | .peekPrev => true

def Motion.moves : Motion → Bool
  | .next | .prev => true
  | .peekNext | .peekPrev => false

def front := "tree_store::btree_cursor::Direction::Next"
def back := "tree_store::btree_cursor::Direction::Previous"

-- Empty BtreeCursor and a gap with no entry in this direction give
-- the same result. An error from ensure_has_entry propagates through
-- both wrappers.
def hasTree (b : Nat) := Event.branch (.tag (member 1 0)) b

def seek (b pos : Body) :=
  let calls := [hasTree 1, Event.call 1 pos.path [.input 2],
    .call 2 "tree_store::btree_cursor::Cursor::<K, V>::seek_to"
      [.field (member 1 0) 0, .result 1], tried 3 2]
  trace b [0] = some [hasTree 0, returnedUnit] ∧
  trace b [1, 0] = some (calls ++ [arm 3 0, returnedUnit]) ∧
  trace b [1, 1] = some (calls ++ [arm 3 1, errorExit 7 3, .returned (.result 7)])

def position (p : Body) (n : Nat) (suffix : String) (args : List Value) :=
  trace p [n] = some [
    .branch (.tag (.input 1)) n,
    .returned (.op ("tree_store::btree_cursor::Position::" ++ suffix) args)]

def Bounds :=
  seek seekLower fromLower ∧ seek seekUpper fromUpper ∧
  position fromLower 0 "Before" [member 1 0] ∧
  position fromLower 1 "After" [member 1 0] ∧
  position fromLower 2 "Start" [] ∧
  position fromUpper 0 "After" [member 1 0] ∧
  position fromUpper 1 "Before" [member 1 0] ∧
  position fromUpper 2 "End" []

def wrapCalls (m : Motion) :=
  [hasTree 1, Event.call 1 m.inner.path [.field (member 1 0) 0], tried 3 1]

def Wrap (m : Motion) :=
  trace m.outer [] =
    some [.call 0 m.wrap.path [member 1 0], .returned (.result 0)] ∧
  trace m.wrap [0] = some [hasTree 0, ok nothing] ∧
  trace m.wrap [1, 1] =
    some (wrapCalls m ++ [arm 3 1, errorExit 7 3, .returned (.result 7)]) ∧
  trace m.wrap [1, 0] = some (wrapCalls m ++ [arm 3 0,
    .call 6 "core::option::Option::<T>::map"
      [payload 3, .name (guards.path ++ "::<K, V>")], ok (.result 6)])

def guard (i : Nat) (page range : Value) :=
  Event.call i "tree_store::btree_base::AccessGuard::<'a, V>::with_page" [page, range]

def Guards :=
  trace guards [] = some [
    .call 0 "tree_store::btree_iters::EntryGuard::<K, V>::into_raw" [.input 1],
    cloned 1 (payload 0), guard 2 (.result 1) (field 0 1),
    guard 3 (payload 0) (field 0 2), .returned (pair (.result 2) (.result 3))]

def checkEntry (m : Motion) :=
  [Event.call 0 "tree_store::btree_cursor::Cursor::<K, V>::ensure_has_entry"
    [.input 1, .op (if m.back then back else front) []], tried 1 0]

def gap := field 7 1

def advance (m : Motion) :=
  Value.op (if m.back then "SubWithOverflow" else "AddWithOverflow") [gap, .lit 1]

def success (m : Motion) :=
  let get := if m.moves then "as_mut" else "as_ref"
  let index := if m.moves || m.back then 13 else 12
  let entry := if m.moves || m.back then 9 else 8
  let offset := Value.field (advance m) 0
  let checked := if m.moves || m.back then
    [Event.check (.field (advance m) 1) false] else []
  let changed := if m.moves then [Event.store gap offset] else []
  checkEntry m ++ [arm 1 0, .branch (payload 1) 1,
    .call index ("core::option::Option::<T>::" ++ get) [member 1 2],
    .call 7 "core::option::Option::<T>::expect"
      [.result index, .name "\"cursor must be positioned\""]] ++
    checked ++ changed ++
    [.call entry "tree_store::btree_cursor::entry"
      [.result 7, if m.moves || !m.back then gap else offset], ok (just (.result entry))]

def Inner (m : Motion) :=
  trace m.inner [1] =
    some (checkEntry m ++ [arm 1 1, errorExit 5 1, .returned (.result 5)]) ∧
  trace m.inner [0, 0] =
    some (checkEntry m ++ [arm 1 0, .branch (payload 1) 0, ok nothing]) ∧
  trace m.inner [0, 1] = some (success m)

-- Origins alone do not distinguish a saved position from re-reading
-- the same address after a store. Check the order and actual operands.
-- next uses the old position. prev reads the decremented position.
def entryCall (leaf slot dest : Nat) :=
  Edge.call "tree_store::btree_cursor::entry" [.read ⟨leaf, []⟩, .read ⟨slot, []⟩]
    dest (some 10)

def positionField : Place := ⟨15, [.field 1]⟩

def Timing :=
  fetch innerNext 8 = some ⟨[
    .bind 20 (.use (.read positionField)),
    .bind 21 (.op "AddWithOverflow" [.read positionField, .lit 1])],
    .check (.read ⟨21, [.field 1]⟩) false 9⟩ ∧
  fetch innerNext 9 = some ⟨[
    .store positionField (.use (.read ⟨21, [.field 0]⟩)),
    .bind 24 (.use (.read ⟨15, []⟩)), .bind 25 (.use (.read ⟨20, []⟩))],
    entryCall 24 25 23⟩ ∧
  fetch innerPrev 9 = some ⟨[
    .store positionField (.use (.read ⟨20, [.field 0]⟩)),
    .bind 23 (.use (.read ⟨15, []⟩)), .bind 24 (.use (.read positionField))],
    entryCall 23 24 22⟩

-- Extract direction and movement from the successful path. The M3
-- contract for ensure_has_entry includes normalizing to an adjacent
-- leaf without changing the gap in the overall in-order sequence.
def decode (m : Motion) : Option Motion :=
  match trace m.inner [0, 1], stores m.inner with
  | some (.call 0 _ [_, .op direction []] :: _), [] =>
    if direction == back then some .peekPrev
    else if direction == front then some .peekNext else none
  | some (.call 0 _ [_, .op direction []] :: _), [9] =>
    if direction == back then some .prev
    else if direction == front then some .next else none
  | _, _ => none

def Law := Bounds ∧ Guards ∧ Timing ∧
  ∀ m, Wrap m ∧ Inner m ∧ decode m = some m

end MVCC.GapCode

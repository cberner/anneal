-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanCodeSpec

namespace TableApi

-- The projection keeps the concrete types and call identities separately
-- for the two instantiations. Only the instruction stream is shared: the
-- driver checks that it is identical before emitting this dispatch table.
inductive Method where
  | borrowedNext | borrowedNextBack | borrowedNextBackMap | borrowedNextBackPair
  | borrowedNextMap | borrowedNextPair | btLower | btNew
  | btNext | btOpen | btPeekNext | btPeekPrev
  | btPrev | btUpper | checkLengths | clean
  | cursorNext | cursorPeekNext | cursorPeekPrev | cursorPrev
  | cutNext | cutPrev | editCursor | encodeHalf
  | encodePair | ensureRow | entryGuards | entryParts
  | fromLower | fromUpper | fullBounds | halfBounds
  | halfKey | hasEntry | intoParts | makeCursor
  | makeOwnedAccessGuard | makeOwnedRange | makeRange | mutCursor
  | mutFirst | mutGet | mutGetRoot | mutInsert
  | mutLast | mutLen | mutPopFirst | mutPopFirstMap
  | mutPopLast | mutPopLastMap | mutRangeBounds | mutReadTree
  | mutRemove | newState | openCursor | ownedNext
  | ownedNextBack | ownedNextBackMap | ownedNextBackPair | ownedNextMap
  | ownedNextPair | packBound | pairBounds | pairKey
  | popLeaf | readAll | readAllOwned | readEmpty
  | readGetOwned | readGetOwnedMap | readIter | readLen
  | readLowerBound | readLowerBoundMap | readPair | readPairOwned
  | readRange | readRangeInBounds | readRangeInBoundsMap | readRangeOwned
  | readUpperBound | readUpperBoundMap | removeLeaf | seekFetch
  | seekTo | startMut | writeAll | writeEmpty
  | writeFirst | writeGet | writeInsert | writeIter
  | writeLast | writeLen | writeLowerBound | writeLowerBoundMap
  | writePair | writePopFirst | writePopLast | writeRange
  | writeRangeInBounds | writeRangeInBoundsMap | writeRemove | writeUpperBound
  | writeUpperBoundMap

inductive Service where
  | borrow | cloneTx | deref | branch
  | residual | back | front | clonePage
  | lifetime | encode | toVec | slice
  | arrayRef | boundRef | length | transaction
  | cloneResolver | first | get | last
  | len | fresh | range | merge
  | guard | validate | stepNext | peekNext
  | peekPrev | stepPrev | newCursor | position
  | newMut | removeNext | removePrev | seek
  | pairStart | pairEnd | halfStart | halfEnd | delete | insert | newEdit
  | resolver
  | abort | adjacent | collect | commitEdit
  | descend | ensureRow | eraseSlot | expect
  | getPage | hasEntry | initial | intoIter
  | isNone | makePath | mapParts | optionRef
  | pending | popLeaf | repair | rev
  | revNext | take | vecEmpty | width

inductive Site where
  | service (s : Service)
  | invoke (m : Method)
  | mapOption (m : Method)
  | mapFunction (m : Method)
  | mapResult (m : Method)
  | bindResult (m : Method)
  | mapBound (m : Method)

inductive Term where
  | jump (pc : Nat)
  | switch (x : Scan.Arg) (cases : List (Nat × Nat)) (fallback : Nat)
  | call (site : Site) (args : List Scan.Arg) (dst pc : Nat)
  | drop (p : Scan.Place) (replace : Bool) (pc : Nat)
  | check (cond : Scan.Arg) (expected : Bool) (pc : Nat)
  | abort (args : List Scan.Arg)
  | done
  | dead

structure Block where
  statements : List Scan.Statement
  exit : Term

structure Instance where
  definition : String
  name : String
  method : Method
  arguments : Nat
  types : List String
  targets : List (Nat × String)
  blocks : List Block

end TableApi

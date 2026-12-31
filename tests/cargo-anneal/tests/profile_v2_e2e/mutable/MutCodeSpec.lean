-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanCodeSpec

namespace MutCursor
open Scan (Place Binary)

-- The fixture resolves calls before assigning method tags. Instances
-- share a tag only when arity, locations, control and values agree.
inductive Method where
  | newCursor | usable | latch | finish | close | peekNext | peekPrev | next
  | prev | removeNext | removePrev | insertBefore | insertAfter | lower
  | upper | boundBytes | applyRun | applyBody | endRun | endBody | addBefore
  | beforeBody | addAfter | afterBody | inspectNext | inspectPrev
  | inspectRight | inspectLeft | guards | moveNext | movePrev | moveRight
  | moveLeft | deleteNext | deletePrev | deleteRight | deleteLeft | remember
  | seekLower | seekUpper | lowerBody | upperBody | settle | reseek
  | poisoned | withCursor | ascending | descending | openRun | copyKey
  | ensureRun | flush | copyFirst | check | poison | intoState | seek | fetch
  | ensure | stepNext | stepPrev | forward | backward | right | left
  | takeNext | takePrev | takeEntry | addKey | removeLeaf | available | index
  | shift | fromLower | fromUpper | dropCursor | encodeBound | lengths

inductive Site where
  | invoke (method : Method)
  | borrow | cursorError | releaseBox | intoPath | deref | tryResult
  | emptyBuffer | sameDirection | pageNumber | memory | newBox | copyBytes
  | asSlice | clear | empty | newPath | collect | mapPath | release
  | takeState | boundRef | mapBound | asMut | asRef | expect | isNone
  | mapOption | takeOption | unwrap | isErr | len | poisonTx | fresh | owned
  | access | extend | pushBack | pushFront | size | checkWidth | reader
  | readNext | readSeek | advance | checkRemoved | mutator | attach | drain
  | keyBytes | toGuards | bufferedNext | bufferedPrev | rejects | descend
  | entryGuards | entryRef | keyData | pop | splice | getPage | resolver
  | encode | width | bytes | residual | intoCursor | apply

inductive Arg where
  | copy (p : Place)
  | move (p : Place)
  | bits (n : Nat)
  | unit
  | text
  | parts
  | direction (index : Nat)

inductive Expr where
  | use (x : Arg) (retag : Bool)
  | borrow (p : Place) (mutable : Bool)
  | discr (p : Place)
  | boxPtr (p : Place)
  | binary (op : Binary) (x y : Arg)
  | aggregate (variant : Option Nat) (fields : List Arg)
  | closure (method : Method) (fields : List Arg)

inductive Statement where
  | assign (p : Place) (rhs : Expr)
  | live (slot : Nat)
  | dead (slot : Nat)
  | mention (p : Place)

inductive Term where
  | jump (pc : Nat)
  | switch (x : Arg) (cases : List (Nat × Nat)) (fallback : Nat)
  | call (site : Site) (args : List Arg) (dst pc : Nat)
  | check (cond : Arg) (expected : Bool) (pc : Nat)
  | drop (p : Place) (replace : Bool) (pc : Nat)
  | done
  | abort (args : List Arg)
  | dead

structure Block where
  statements : List Statement
  exit : Term

structure Instance where
  name : String
  method : Method
  arguments : Nat
  types : List String
  targets : List (Nat × String)
  blocks : List Block

end MutCursor

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec

namespace Scan

-- One tag per projected body. The driver checks the blocks agree before
-- sharing a tag between monomorphizations, including the three page-fetch
-- closures. The remaining closures run the seek, select the table root
-- and test the current leaf gap.
inductive Method where
  | rangeBounds | pickRoot | fromBounds | boundsEmpty | empty | close
  | slot | slotMut | opposite | active | activeMut | pending | cursorMut
  | initSide | prepare | remaining | advance | within | inner | nextFrom
  | next | nextBack | newCursor | check | latch | seek | seekBody | fetch
  | branch | adjacent | isNext | lowerEntry | child | descend | moveLeaf
  | prepareLeaf | ensure | entry | ranges | guard | keyBytes
  | forward | backward | normalize | inLeaf | peekNext | peekPrev
  | number | position | compare

inductive Site where
  | invoke (method : Method)
  | width | keyCmp | getPage | cloneResolver | clonePage | memory | pageNo
  | leafNew | pairs | find | keyStart | keyEnd | valueStart | valueEnd
  | cloneSpan | slice
  | branchNew | children | childForKey | childPage
  | mapRoot | noneOr | someTest | noneTest | expect | unwrap | asRef | asMut
  | optBranch | optResidual | resBranch | resResidual | errTest | mapSome
  | boundRef | boundMap | lt | le | gt | ge | orderEq
  | pageEq | indexCmp | checkedSub | thenSome
  | newPath | clear | len | push | truncate | index | indexMut
  | rev | rangeIntoIter | zipIntoIter | revNext | deref | iter | zip | zipNext
  | abort

inductive Projection where
  | deref
  | field (i : Nat)
  | variant (i : Nat)
  | index (localId : Nat)

structure Place where
  slot : Nat
  parts : List Projection

inductive Arg where
  | copy (p : Place)
  | move (p : Place)
  | bits (n : Nat)
  | unit
  | text
  | asSlice
  | someFn
  | ordering (bits : Nat)

inductive Binary where
  | add | sub | eq | ne | lt | gt | ge | div

inductive Expr where
  | use (x : Arg) (retag : Bool)
  | borrow (p : Place) (mutable : Bool)
  | discr (p : Place)
  | len (x : Arg)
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

-- The generated module also retains the monomorphic argument and local
-- types, and the resolved instance called by each call terminator.
structure Instance where
  name : String
  method : Method
  arguments : Nat
  types : List String
  targets : List (Nat × String)
  blocks : List Block

end Scan

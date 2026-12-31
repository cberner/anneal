-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutCallSpec

namespace MutCursor
open Scan (Data Regs load save put absent present unit query ok err flag)

-- Conditional projections of core, alloc and the two reflexive codecs.
-- Model a serialized argument by its bytes. The decoder and comparator
-- conditions on these bytes belong to the table contract.
def core (s : Regs) (dst pc : Nat) : Site → List Data → Transition
  | .tryResult, [.tag 0 [v]] => result s dst pc (ok v)
  | .tryResult, [.tag 1 [e]] => result s dst pc (err (err e))
  | .residual, [.tag 1 [e]] => result s dst pc (err e)
  | .intoCursor, [.tag 1 [e]] => result s dst pc (err (.tag 1 [e]))
  | .cursorError, [e] => result s dst pc (.tag 1 [e])
  | .isErr, [.shared (.tag 1 [_])]
  | .isNone, [.shared (.tag 0 [])] => result s dst pc (.bits 1)
  | .isErr, [.shared (.tag 0 [_])]
  | .isNone, [.shared (.tag 1 [_])] => result s dst pc (.bits 0)
  | .takeOption, [.alias a] => do
    let v ← load s a
    result (← save s a absent) dst pc v
  | .expect, [.tag 1 [v], .shared .text]
  | .unwrap, [.tag 1 [v]] => result s dst pc v
  | .asRef, [.shared (.tag 0 [])] => result s dst pc absent
  | .asRef, [.shared (.tag 1 [v])] => result s dst pc (present (.shared v))
  | .asMut, [.alias a] => do
    match ← load s a with
    | .tag 0 [] => result s dst pc absent
    | .tag 1 [_] => result s dst pc (present (.alias ⟨a.slot, a.fields ++ [0]⟩))
    | _ => none
  | .mapOption, [opt, f] => mapped s dst pc opt f
  | .boundRef, [.shared (.tag 2 [])]
  | .mapBound, [.tag 2 [], .tag 113 []] => result s dst pc (.tag 2 [])
  | .boundRef, [.shared (.tag n [v])] => result s dst pc (.tag n [.shared v])
  | .mapBound, [.tag n [v], f@(.tag 113 [])] =>
    invoke s (.wrap n dst) pc .boundBytes [f, v]
  | .borrow, [.shared (.bytes k)]
  | .bytes, [.shared (.bytes k)] => result s dst pc (query k)
  | .encode, [.shared (.bytes k)] => result s dst pc (.bytes k)
  | .copyBytes, [.shared (.bytes k)] => result s dst pc (.vector k)
  | .asSlice, [.shared (.vector k)]
  | .deref, [.shared (.vector k)] => result s dst pc (query k)
  | .len, [.shared (.bytes k)] => result s dst pc (.bits k.length)
  | .newBox, [v] => result s dst pc (box v)
  | .releaseBox, [.alias _] | .release, [_] => result s dst pc unit
  | .empty, [.shared (.fields xs)] => result s dst pc (flag xs.isEmpty)
  | .clear, [.alias a] => do result (← save s a (.fields [])) dst pc unit
  | .newPath, [] => result s dst pc (.frames [])
  | .intoPath, [.frames xs] => result s dst pc (.iter xs)
  | .mapPath, [.iter xs, .someFn] => result s dst pc (.tag 120 [.frames xs])
  | .collect, [.tag 120 [.frames xs]] => result s dst pc (.frames xs)
  | _, _ => none

def pair (e : Spec.Entry) := Data.fields [.bytes e.1, .bytes e.2]

def size : List Spec.Entry → Nat
  | [] => 0
  | e :: xs => (e.1.length + e.2.length) + size xs

def buffer (xs : List Spec.Entry) := Data.fields [.bits (size xs), .fields (xs.map pair)]

-- Project the Vec length and the logical order of the deque. Both push
-- directions append bytes, only the order of the range pairs differs.
def push (s : Regs) (dst pc : Nat) (back : Bool) : List Data → Transition
  | [.alias a, .shared (.bytes k), .shared (.bytes v)] => do
    let .fields [.bits n, .fields xs] ← load s a | none
    let x := pair (k, v)
    let ys := if back then xs ++ [x] else x :: xs
    let t ← save s a (.fields [.bits (n + (k.length + v.length)), .fields ys])
    result t dst pc unit
  | _ => none

-- with_owned_value covers the whole copied vector and has no drop
-- action. Both buffered peeks and delayed removals return this shape.
def owned (bytes : Spec.Bytes) :=
  Data.fields [.tag 2 [.vector bytes], .bits 0, .bits bytes.length, absent, unit]

def runOp (s : Regs) (dst pc : Nat) : Site → List Data → Transition
  | .emptyBuffer, [] => result s dst pc (buffer [])
  | .sameDirection, [.shared (.tag i []), .shared (.tag j [])] =>
    result s dst pc (flag (i == j))
  | .pushBack, vs => push s dst pc true vs
  | .pushFront, vs => push s dst pc false vs
  | .size, [.shared (.fields [.bits n, .fields _])] => result s dst pc (.bits n)
  | .owned, [.vector v] => result s dst pc (owned v)
  | .pageNumber, [.shared (.page p)] => result s dst pc (.number p)
  | .resolver, [.shared .resolver] => result s dst pc .resolver
  | .fresh, [.alias a] => do
    let t ← load s a
    result s dst pc (.fields [t, blankState, absent])
  | .takeState, [.alias a] => do
    let state ← load s a
    result (← save s a blankState) dst pc state
  | .attach, [.alias a, state] => attach s dst pc a state
  | .apply, vs => applyCursor s dst pc vs
  | .drain, [.alias _] => result s dst pc unit
  | .mutator, [.alias a] => mutator s dst pc a
  | .pop, vs => update s dst pc .pop vs
  | .splice, vs => update s dst pc .splice vs
  | _, _ => none

-- No fallback to an assumed service for malformed internal calls.
def dispatch (s : Regs) (dst pc : Nat) (site : Site) (vs : List Data) : Transition :=
  match site with
  | .invoke m => invoke s (.plain dst) pc m vs
  | .pushFront | .pushBack | .size | .emptyBuffer | .sameDirection | .owned
  | .pageNumber | .resolver | .fresh | .takeState | .attach | .apply | .drain
  | .mutator | .pop | .splice => runOp s dst pc site vs
  | .poisonTx | .checkWidth | .checkRemoved | .advance | .getPage | .descend
  | .entryRef | .keyBytes | .toGuards | .keyData | .reader | .readSeek | .readNext
  | .entryGuards | .width | .access | .memory | .extend
  | .rejects | .bufferedNext | .bufferedPrev => service s dst pc site vs
  | _ => core s dst pc site vs

def destination (n fallback : Nat) : List (Nat × Nat) → Nat
  | [] => fallback
  | (i, pc) :: rest => if i = n then pc else destination n fallback rest

-- Non-cursor drops must be finite and preserve the projected state.
-- Consuming close drops its receiver after finish. Enter the real Drop
-- body here so a second flush would be visible in the same trace.
def terminate (m : Method) (s : Regs) : Term → Transition
  | .jump pc => some (s, .jump pc)
  | .drop p _ pc =>
    match m with
    | .close => do
      let a ← Scan.address s p
      invoke s .discard pc .dropCursor [.alias a]
    | _ => some (s, .jump pc)
  | .switch x cases fallback => do
    match ← operand s x with
    | .bits n => some (s, .jump (destination n fallback cases))
    | .test p => some (s, .choice p (destination 1 fallback cases)
        (destination 0 fallback cases))
    | _ => none
  | .call site args dst pc => do dispatch s dst pc site (← operands s args)
  | .check cond expected pc => do
    let .test p ← operand s cond | none
    some (s, .check (if expected then p else ¬p) pc)
  | .done => do some (s, .done (← s 0))
  | .dead | .abort _ => none

def block (m : Method) (pc : Nat) (s : Regs) : Transition := do
  if pc = 0 then
    let .fields [] ← s 1000 | none
  let bb ← (Mir.code m)[pc]?
  terminate m (← statements s [] bb.statements) bb.exit

end MutCursor

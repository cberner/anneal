-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiPopCursorSpec
import BatchProgressSpec

namespace TableProgress.Buffer
open Spec Point TableApi
open Dispatch (Data unit)
open TreeFlow (entryPair)

-- The two mutable handles of OwnedEntryBuffer. The key/value bytes at
-- each index are exposed by entryPair, not by VecDeque's private layout.
def pairs := Data.token 70
def bytes := Data.token 71
def handle := Data.fields [pairs, bytes]

def span (lo hi : Nat) := Data.fields [.word lo, .word hi]
def iter (r : Data) (back : Bool) := if back then r else Data.fields [r]
def step (back : Bool) := if back then Service.rangeNext else Service.revNext
def push (back : Bool) := if back then Service.pushBack else Service.pushFront

def numbered : Nat → List Entry → List (Nat × Entry)
  | _, [] => []
  | i, x :: xs => (i, x) :: numbered (i + 1) xs

def order (lo : Nat) (xs : List Entry) (back : Bool) :=
  let seq := numbered lo xs
  if back then seq else seq.reverse

def size : List Entry → Nat
  | [] => 0
  | x :: xs => x.1.length + x.2.length + size xs

def next (it : Data) (back : Bool) (v : Data) : Event := ⟨step back, [it], v⟩
def atIndex (a : Data) (i : Nat) (x : Entry) : Event :=
  ⟨.entryAt, [a, .word i], present (entryPair x)⟩
def key (x : Entry) : Event := ⟨.keyOf, [entryPair x], .bytes x.1⟩
def value (x : Entry) : Event := ⟨.valueOf, [entryPair x], .bytes x.2⟩
def store (x : Entry) : Event := ⟨.storePair, [handle, .bytes x.1, .bytes x.2], entryPair x⟩
def enqueue (back : Bool) (x : Entry) : Event := ⟨push back, [pairs, entryPair x], unit⟩

-- Iterator endpoints, the accessed indexes, and the order of writes
-- all come from the slice of the source leaf, not from a service trace.
def calls (it a : Data) (back : Bool) : List (Nat × Entry) → List Event
  | [] => [next it back absent]
  | (i, x) :: xs => next it back (present (.word i)) :: atIndex a i x ::
    key x :: value x :: store x :: enqueue back x :: calls it a back xs

def Copy (back : Bool) : List (Nat × Entry) → List Entry → List Entry
  | [], ys => ys
  | (_, x) :: xs, ys => Copy back xs (if back then ys ++ [x] else x :: ys)

def Extend (a : Data) (lo hi : Nat) (back : Bool) (xs : List Entry) :=
  let r := span lo hi
  let es := Event.mk .iterLength [r] (.word xs.length) ::
    ⟨.reservePairs, [pairs, .word xs.length], unit⟩ ::
    ⟨.pairLength, [a, .word lo, .word hi], .word (size xs)⟩ ::
    ⟨.reserveData, [bytes, .word (size xs)], unit⟩ :: calls (iter r back) a back (order lo xs back)
  Returns .extendLeaf [handle, a, r, .word (if back then 1 else 0)] es unit

def Completed (a : Data) (lo hi : Nat) (back : Bool) (xs seed : List Entry) :=
  Extend a lo hi back xs ∧ (order lo xs back).length = xs.length ∧
    Copy back (order lo xs back) seed = (if back then seed ++ xs else xs ++ seed)

end TableProgress.Buffer

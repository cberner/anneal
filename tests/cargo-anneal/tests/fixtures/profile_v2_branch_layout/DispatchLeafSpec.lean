-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.Data.List.Lemmas
import BuildMir
import DispatchSpec

namespace Dispatch
open Spec BuildMir

def allocator := Data.token 0
def tracker := Data.token 1
def grant (i : Nat) := Data.fields [.token 2, .word i]
def window (i : Nat) := Data.fields [.token 3, .word i]
def writer (i : Nat) := Data.fields [.token 4, .word i]
def ok (v : Data) := Data.tagged 0 [v]

def allocate (i size : Nat) :=
  Event.call 4 [allocator, .word size, tracker] (ok (grant i))

def borrow (i : Nat) := Event.call 8 [grant i] (window i)

def pair (x : Entry) := Data.fields [.bytes x.1, .bytes x.2]

noncomputable def input (c : Config) (xs : List Entry) :=
  Data.fields [.vector (xs.map pair), width c.keyWidth, width c.valueWidth,
    .word (xs.map Prod.fst).flatten.length,
    .word (xs.map Prod.snd).flatten.length, allocator, tracker]

def append (i : Nat) (x : Entry) :=
  Event.call 6 [writer i, .bytes x.1, .bytes x.2] unit

def complete (i : Nat) := Event.call 7 [writer i] unit

noncomputable def newLeaf (c : Config) (i : Nat) (xs : List Entry) :=
  Event.call 5 [window i, .word xs.length, width c.keyWidth,
    width c.valueWidth, .word (xs.map Prod.fst).flatten.length] (writer i)

-- The same size and widths must reach the sizing routine, allocation
-- and raw constructor. The iterator sends one append per pair in order.
noncomputable def leafEvents (c : Config) (xs : List Entry) :=
  let size := leafSize c xs
  Event.call 3 [input c xs, .word xs.length, .word (payload xs)] (.word size) ::
  allocate 0 size :: borrow 0 :: newLeaf c 0 xs ::
  (xs.map (append 0) ++ [complete 0])

def Leaf (c : Config) (xs : List Entry) : Prop :=
  Trace body_0 [input c xs] (leafEvents c xs) (ok (grant 0)) ∧
  Trace body_3 [input c xs, .word xs.length, .word (payload xs)]
    [.call 17 [.word xs.length, .word (payload xs), width c.keyWidth,
      width c.valueWidth] (.word (leafSize c xs))] (.word (leafSize c xs))

end Dispatch

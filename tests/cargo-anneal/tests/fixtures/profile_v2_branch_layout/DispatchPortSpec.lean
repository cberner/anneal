-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DispatchBranchSpec

namespace Dispatch
open Spec BuildMir

-- The replacement storage layer can grant extra capacity and a
-- nonzero fill, or refuse the request. It assigns no physical identity.
-- Keep the ticket passed through the caller separate from the number
-- stored in an individual grant.
structure Port where
  extra : Nat
  limit : Nat
  refuse : Nat
  base : Nat
  p : Page
  fill : BitVec 8

def Port.store (a : Port) := Data.fields [.word a.extra, .word a.limit,
  .word a.refuse, .word a.base, number a.p]

def Port.tracking (a : Port) := Data.fields [.word a.fill.toNat]

def Port.slice (a : Port) (size : Nat) := Data.filled (size + a.extra) a.fill.toNat

def Port.buffer (a : Port) (size : Nat) := Data.fields [a.slice size]

def Port.output (a : Port) (size : Nat) :=
  Data.fields [a.buffer size, number a.p, .fields [.fields []]]

def Port.grants (a : Port) (size : Nat) :=
  size ≠ a.refuse ∧ size + a.extra ≤ a.limit ∧ a.limit < 2 ^ 63

def Grant (a : Port) (size : Nat) :=
  let v := a.slice size
  Trace body_4 [a.store, .word size, a.tracking] [] (ok (a.output size)) ∧
  Trace body_8 [a.output size] [.call 22 [a.buffer size] v] v ∧
  Trace body_22 [a.buffer size] [] v ∧
  size ≤ size + a.extra ∧ size + a.extra < 2 ^ 63

def PortLaw : Prop := ∀ a size, Port.grants a size → Grant a size

def LeafRequest (c : Config) (n bytes : Nat) :=
  Trace body_17 [.word n, .word bytes, width c.keyWidth, width c.valueWidth]
    [] (.word (keyStart c n + bytes))

def BranchRequest (w : Option Nat) (n bytes : Nat) :=
  Trace body_9 [.word n, .word bytes, width w]
    [.call 23 [] (.word 8)] (.word (branchSize n bytes w.isSome)) ∧
  Trace body_23 [] [] (.word 8)

def RequestLaw : Prop :=
  (∀ c n bytes, n ≤ 65535 → keyStart c n + bytes < 2 ^ 64 → LeafRequest c n bytes) ∧
  (∀ w n bytes, branchSize n bytes w.isSome < 2 ^ 64 → BranchRequest w n bytes)

end Dispatch

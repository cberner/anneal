-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProbeSpec

namespace Point
open Spec Dispatch Trusted.MirAst

def getBody (fixed : Bool) := if fixed then GetMir.body_1 else GetMir.body_0
def helper (fixed : Bool) := if fixed then GetMir.body_3 else GetMir.body_2
def create (fixed : Bool) := if fixed then GetMir.body_5 else GetMir.body_4
def valueBody (fixed : Bool) := if fixed then GetMir.body_7 else GetMir.body_6
def withPage (fixed : Bool) := if fixed then GetMir.body_9 else GetMir.body_8
def mapper (fixed : Bool) := if fixed then GetMir.body_36 else GetMir.body_24

-- A scalar argument is its value in the ABI. A slice argument and a
-- page loan are observed only through their bytes in this projection.
def asValue (fixed : Bool) (v : Bytes) :=
  if fixed then Data.word (readNat 8 v) else Data.bytes v

def typed (fixed : Bool) (v : Bytes) := fixed = true → v.length = 8
def fieldWidth (fixed : Bool) : Option Nat := if fixed then some 8 else none

def Types (fixed : Bool) (c : Config) :=
  c.keyWidth = fieldWidth fixed ∧ c.valueWidth = fieldWidth fixed

structure Snapshot where
  page : Page
  image : Bytes

def Snapshot.handle (r : Snapshot) := immutable r.page r.image
def memory (r : Snapshot) := Event.call 12 [r.handle] (.page r.image)

structure Guard where
  source : Snapshot
  offset : Nat
  size : Nat

def Guard.repr (g : Guard) :=
  Data.fields [.tagged 0 [g.source.handle], .word g.offset, .word g.size,
    absent, unit]

-- The store grants a counted reference to the underlying allocation on
-- PageImpl::clone. A page number may later designate a different image.
-- Only the allocation is pinned. When the last owner goes away, even its
-- contents may change. Each operation below concerns this allocation.
structure Backing where
  count : Nat
  bytes : Bytes

inductive Change : Backing → Backing → Prop where
  | retain {n bs} : Change ⟨n + 1, bs⟩ ⟨n + 2, bs⟩
  | drop {n bs} : Change ⟨n + 1, bs⟩ ⟨n, bs⟩
  | reuse {old next} : Change ⟨0, old⟩ ⟨1, next⟩

def clonePage (r : Snapshot) := Event.call 26 [r.handle] r.handle
def dropPage (r : Snapshot) := Event.call 16 [r.handle] unit

-- These are the two page service contracts. They count references to
-- this snapshot, even if the table has since acquired a new root.
inductive PinStep (r : Snapshot) : Event → Backing → Backing → Prop where
  | clone (n) : PinStep r (clonePage r) ⟨n + 1, r.image⟩ ⟨n + 2, r.image⟩
  | drop (n) : PinStep r (dropPage r) ⟨n + 1, r.image⟩ ⟨n, r.image⟩

-- The caller still holds the guard, so no intermediate count is zero.
inductive Held (r : Snapshot) : Backing → Prop where
  | cloned {others b} : PinStep r (clonePage r) ⟨others + 1, r.image⟩ b →
      Held r b
  | later {old next} : Held r old → Change old next → 0 < next.count →
      Held r next

def valueArgs (g : Guard) := [g.repr]

def ValueRead (fixed : Bool) (g : Guard) (v : Bytes) (b : Backing) :=
  let alt := Data.tagged 0 [g.source.handle]
  let bytes := Data.page b.bytes
  Trace GetMir.body_19 [alt] [.call 12 [g.source.handle] bytes] bytes ∧
  Trace (valueBody fixed) (valueArgs g)
    [.call 19 [alt] bytes,
     .call (if fixed then 21 else 20) [.bytes v] (asValue fixed v)]
    (asValue fixed v) ∧
  Trace (if fixed then GetMir.body_21 else GetMir.body_20)
    [.bytes v] [] (asValue fixed v)

-- A witness for a successful lookup includes what the Rust result
-- contains, the pinned interval, and every later read through the guard.
def Delivers (fixed : Bool) (g : Guard) (v : Bytes) :=
  Fields.Slice g.source.image g.offset (g.offset + g.size) v ∧
  ∀ b, Held g.source b → ValueRead fixed g v b

def valueOffset (c : Config) (r : Snapshot) (n : Nat) :=
  Fields.boundary r.image c.valueWidth (Fields.valueTable c n)
    (Fields.valueStart c r.image n)

def guardAt (r : Snapshot) (lo hi : Nat) : Guard := ⟨r, lo, hi - lo⟩

def MakeGuard (fixed : Bool) (r : Snapshot) (a : Data) (i lo hi : Nat) :=
  let out := (guardAt r lo hi).repr
  let args := [r.handle, Data.range lo hi]
  Trace (mapper fixed) [.fields [a, r.handle], .word i]
    [.call 25 [a, .word i] (present (.fields [.word lo, .word hi])),
      clonePage r,
      .call (if fixed then 9 else 8) args out] out ∧
  Trace (withPage fixed) args [] out

end Point

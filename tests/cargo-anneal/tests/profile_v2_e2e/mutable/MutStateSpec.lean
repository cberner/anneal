-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutRunSpec

namespace MutCursor
open Spec
open Scan (Data unit flag ok err absent present query)

-- The transaction and allocator are shared throughout one history.
-- An error payload is carried unchanged, even when a public insert
-- wraps it in CursorError::Storage.
structure Error where
  index : Nat
  fields : List Data

def Error.value (e : Error) := Data.tag e.index e.fields
def Error.result (e : Error) := err e.value
def Error.insert (e : Error) := err (.tag 1 [e.value])
def prior : Error := ⟨4, []⟩
def tooLarge (n : Nat) : Error := ⟨1, [.bits n]⟩
def accepted := ok unit
def rejected := err (.tag 0 [])
def transaction := Data.shared (.hidden 3)

def poisonTx : Event := ⟨.poisonTx, [transaction], unit, []⟩

def checks (k v : Nat) : List Event :=
  [⟨.checkWidth, [.bits k], unit, []⟩, ⟨.checkWidth, [.bits v], unit, []⟩]

-- Check the value before the key. Report their combined length only
-- when both individual sizes are legal.
def invalid (k v : Nat) : Option Error :=
  if 3221225472 < v then some (tooLarge v)
  else if 3221225472 < k then some (tooLarge k)
  else if 4026531840 < v + k then some (tooLarge (v + k))
  else none

def header (p : Page) (length : Nat) :=
  present (.fields [.number p, .hidden 4, .bits length])

def position (x : Scan.Focus) :=
  present (.fields [.frames x.path, Scan.leafValue x.tip])

-- Non-batching public cursors never accumulate deferred deletions or
-- a sparse-leaf rewrite. A removal can defer the next seek until the
-- returned guards have dropped.
structure State where
  root : Data
  pos : Data
  run : Data
  pending : Data
  poisoned : Bool

def clean (root pos : Data) : State := ⟨root, pos, absent, absent, false⟩
def lost (root : Data) : State := ⟨root, absent, absent, absent, true⟩

def State.saved (s : State) :=
  Data.fields [s.pos, .fields [], .bits 0, flag s.poisoned, absent, s.run]

def State.cursor (s : State) := active s.root s.saved
def State.inner (s : State) := Data.fields [tree s.root, s.saved, s.pending]

def State.publicValue (s : State) (failed closed : Bool) :=
  Data.fields [s.inner, transaction, flag failed, flag closed]

def State.live (s : State) := s.publicValue false false
def State.failed (s : State) := s.publicValue true false

def table (root : Data) := Data.fields [.hidden 5, transaction, tree root]

def publicArgs (s : State) (failed : Bool) (args : List Data) :=
  Data.mutable (s.publicValue failed false) :: args

def Public (m : Method) (s : State) (args : List Data) (out : Data)
    (t : State) (failed : Bool) (log : List Event) :=
  Returns m (publicArgs s false args) out [t.publicValue failed false] log

-- close takes self by value, so its ordinary mutable argument list is
-- empty. Track the header loan separately. Slot 1 of the projected frame
-- records the receiver written back by the implicit destructor. The
-- caller receives only the result and retains the updated tree.
def Consumed (s : State) (failed : Bool) (out : Data) (t : State)
    (log : List Event) :=
  ∀ rest, Reached ⟨.close, [1], out, [t.publicValue failed true], rest⟩
    (entry .close [s.publicValue failed false]) (log ++ rest)

def Finished (s : State) (failed : Bool) (out : Data) (t : State)
    (log : List Event) :=
  Returns .close [s.publicValue failed false] out [] log ∧
  Consumed s failed out t log ∧
  Returns .dropCursor (publicArgs s failed []) unit [t.publicValue failed false] log

def Blocked (s : State) :=
  (∀ m, m ∈ [Method.peekNext, .peekPrev, .next, .prev, .removeNext, .removePrev] →
    Returns m (publicArgs s true []) prior.result [s.failed] []) ∧
  ∀ m, m ∈ [Method.insertBefore, .insertAfter] → ∀ k v,
    Returns m (publicArgs s true [.bytes k, .bytes v]) prior.insert [s.failed] []

def Lengths :=
  ∀ k v, Returns .lengths [.bits k, .bits v]
    (match invalid k v with | none => accepted | some e => e.result)
    [] (checks k v)

end MutCursor

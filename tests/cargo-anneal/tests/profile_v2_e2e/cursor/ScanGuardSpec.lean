-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanDataSpec

namespace Scan
open Spec

-- The index used for entry_ranges points at the row consumed at this
-- step. The byte image belongs to the very same leaf in the saved path.
def ReadsRow (c : Config) (s : Store) (tip : Tip) (i : Nat) (e : Entry) : Prop :=
  ∃ page xs, s tip.page = some page ∧ Fields.LeafFields c page xs ∧
    tip.len = xs.length ∧ xs[i]? = some e

-- An EntryGuard holds a page and two Range<usize> values. In particular
-- its representation carries no row bytes or comparison results.
structure Guard where
  page : Page
  keyLo : Nat
  keyHi : Nat
  valueLo : Nat
  valueHi : Nat

def Guard.key (g : Guard) := Data.fields [.bits g.keyLo, .bits g.keyHi]
def Guard.value (g : Guard) := Data.fields [.bits g.valueLo, .bits g.valueHi]
def Guard.data (g : Guard) :=
  Data.fields [.page g.page, g.key, g.value, unit, unit]

def locate (c : Config) (p : Page) (page : Bytes) (n i : Nat) : Guard :=
  let k := Fields.boundary page c.keyWidth 4 (keyStart c n)
  let v := Fields.boundary page c.valueWidth (Fields.valueTable c n)
    (Fields.valueStart c page n)
  ⟨p, k i, k (i + 1), v i, v (i + 1)⟩

def spans (g : Guard) := present (.fields [g.key, g.value])

def Slices (g : Guard) (page : Bytes) (e : Entry) :=
  Fields.Slice page g.keyLo g.keyHi e.1 ∧
    Fields.Slice page g.valueLo g.valueHi e.2

def Backed (w : World) (g : Guard) (e : Entry) :=
  ∃ page xs, ∃ i : Nat, w.store g.page = some page ∧
    Fields.LeafFields w.cfg page xs ∧ xs[i]? = some e ∧
    g = locate w.cfg g.page page xs.length i ∧ Slices g page e

end Scan

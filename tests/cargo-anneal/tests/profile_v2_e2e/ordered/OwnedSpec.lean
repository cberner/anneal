-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableReadSpec

namespace TableRead.Owned
open Spec Dispatch Trusted.MirAst

-- The caller supplies a live transaction handle. The constructor
-- moves it alongside the guard. Cloning and releasing that handle
-- and the Option mapper in get_owned are outside these calls.
def wrap (g : Point.Guard) (tx : Data) := Data.fields [g.repr, tx]

def Build (p : Program) (fixed : Bool) (g : Point.Guard) (tx : Data) :=
  RunAt p (if fixed then 9 else 8) closed [g.repr, tx]

-- Install only AccessGuard::value on the stored guard. The slot map
-- embeds the complete reader. ValueRead checks the inner execution,
-- including the page service and the decoder for this specialization.
def inner (fixed : Bool) (g : Point.Guard) (b : Point.Backing) :
    Point.Answers :=
  fun i args out =>
    slots[if fixed then 7 else 6]? = some i ∧ args = Point.valueArgs g ∧
    ∃ v, Fields.Slice b.bytes g.offset (g.offset + g.size) v ∧
      Point.ValueRead fixed g v b ∧ out = Point.asValue fixed v

def Read (p : Program) (fixed : Bool) (g : Point.Guard) (b : Point.Backing)
    (owner : Data) :=
  RunAt p (if fixed then 11 else 10) (inner fixed g b) [owner]

-- A caller can use the guard supplied by a successful table read, or
-- derive the same decoding guarantee from just the field and its bounds.
-- Every later read requires a live owner of that snapshot.
structure Law : Prop where
  build : ∀ tb fixed g tx out,
    Build (program tb) fixed g tx out ↔ out = wrap g tx
  field : ∀ fixed (g : Point.Guard) v,
    Fields.Slice g.source.image g.offset (g.offset + g.size) v →
    g.source.image.length < 2 ^ 64 → Point.typed fixed v →
    Point.Delivers fixed g v
  read : ∀ tb fixed g v, Point.Delivers fixed g v → ∀ tx b,
    Point.Held g.source b → ∀ out,
      Read (program tb) fixed g b (wrap g tx) out ↔ out = Point.asValue fixed v

end TableRead.Owned

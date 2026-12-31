-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiFreeSpec

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

-- Use the same pointer-sized bias as the projection for both signed
-- indexes. The interval is [lo, hi); an empty interval at zero has the
-- stored end -1. The only arithmetic on biased values is by one.
def bias : Nat := 2 ^ 63

structure Leaf where
  collection : Data
  page : Data
  span : Data
  fixed : Data

def window (l : Leaf) (lo hi : Nat) := Data.fields
  [l.collection, l.page, l.span, l.fixed, .column (some 0),
    .word (bias + lo), .word (bias + hi - 1)]

def inlineState (w : Data) := Data.tagged 1 [w]

def leafCall : Scan.Side → Service
  | .front => .inlineNext
  | .back => .inlineBack

def leafMethod : Scan.Side → Method
  | .front => .inlineNext
  | .back => .inlineBack

def AtIndex (p : Pool) (d : Scan.Side) (w after : Data) (i n : Nat) (g : Data) :=
  Writes (leafMethod d) [w]
    [⟨.tryIndex, [.word (bias + i)], Point.ok (.word i)⟩,
     ⟨.keyAt, [after, .word i], present g⟩] (present g) after ∧
  yields p (inlineState w) (inlineState after) d n
    [⟨leafCall d, [w], .fields [present g, after]⟩] g

def AtEnd (p : Pool) (d : Scan.Side) (w : Data) :=
  Writes (leafMethod d) [w] [] absent w ∧
  Both p (inlineState w) (inlineState w) d 0 0
    [⟨leafCall d, [w], .fields [absent, w]⟩] absent absent []

-- A grant provides the indexed guard, not an iterator reply. It is not
-- consulted out of bounds. The decoder and page grant are total on all
-- slots of the supplied inline collection.
inductive Inline (p : Pool) (l : Leaf) (key : Nat → Data) :
    Nat → Nat → List Scan.Side → Prop where
  | stop {lo hi} (close : Finished p (inlineState (window l lo hi)) (hi - lo)) :
      Inline p l key lo hi []
  | done {i ds} (d : Scan.Side) (call : AtEnd p d (window l i i))
      (rest : Inline p l key i i ds) : Inline p l key i i (d :: ds)
  | front {lo hi ds} (bound : lo < hi)
      (call : AtIndex p .front (window l lo hi) (window l (lo + 1) hi) lo
        (hi - (lo + 1)) (key lo))
      (rest : Inline p l key (lo + 1) hi ds) : Inline p l key lo hi (.front :: ds)
  | back {lo hi ds} (bound : lo < hi)
      (call : AtIndex p .back (window l lo hi) (window l lo (hi - 1)) (hi - 1)
        (hi - 1 - lo) (key (hi - 1)))
      (rest : Inline p l key lo (hi - 1) ds) : Inline p l key lo hi (.back :: ds)

def InlineLaw := ∀ p l key lo hi, lo ≤ hi → hi < bias → ∀ ds, Inline p l key lo hi ds

end TableProgress.Multi

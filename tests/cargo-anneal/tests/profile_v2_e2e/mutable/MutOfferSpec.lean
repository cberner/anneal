-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutServiceSpec

namespace MutCursor
open Spec
open Scan (Data absent flag)

variable {a : Profile}

-- The saved path is used only after applying a run in the opposite
-- direction. A same-direction insertion reuses the existing buffer.
inductive Source (z : Storage a) (i : Image) (desc : Bool) :
    State → List Entry → List Entry → Image → Data → List Event → Prop where
  | idle {pos l r} : Source z i desc (clean i.root pos) l r i pos []
  | reverse {h old xs j pos log} (diff : desc ≠ old)
      (done : Resumed z z.resume i h old xs j pos log) :
    Source z i desc (h.cursor i old xs) (h.live old xs).before (h.live old xs).after j pos log

inductive Start (z : Storage a) (i : Image) (desc : Bool) :
    State → List Entry → List Entry → Image → Home → List Entry → List Event → Prop where
  | keep {h xs} (has : xs ≠ []) :
    Start z i desc (h.cursor i desc xs) (h.live desc xs).before (h.live desc xs).after i h xs []
  | fresh {s l r j pos first h log} (source : Source z i desc s l r j pos first)
      (opened : OpenedRun a j z.access.allow pos l r desc h log) :
    Start z i desc s l r j h [] (first ++ log)

inductive StartFault (z : Storage a) (i : Image) (desc : Bool) :
    State → List Entry → List Entry → Error → State → List Event → Option Image → Prop where
  | flush {h old xs why t log image} (diff : desc ≠ old)
      (fail : Interrupted z z.resume i h old xs why t log image) :
    StartFault z i desc (h.cursor i old xs) (h.live old xs).before (h.live old xs).after
      why t log image
  | read {s l r j pos first next log} (source : Source z i desc s l r j pos first)
      (fail : OpenFault a j z.access.allow pos l r z.access.error next log) :
    StartFault z i desc s l r z.access.error (clean j.root next) (first ++ log) (some j)

def limits (e : Entry) := invalid e.1.length e.2.length
def checked (e : Entry) := checks e.1.length e.2.length

-- The comparison must see exactly the old logical split, even if a
-- preceding deletion or change of direction moved the physical gap.
structure Offer (z : Storage a) (i : Image) (s : State) (l r : List Entry)
    (desc : Bool) (e : Entry) (j : Image) (h : Home) (xs : List Entry)
    (first log : List Event) (refused : Bool) : Prop where
  fits : limits e = none
  prepared : ∃ u, Settled z i l r s u first ∧ Start z i desc u l r j h xs log
  window : Window a j h desc xs
  before : (h.live desc xs).before = l
  after : (h.live desc xs).after = r
  check : Decision a (h.live desc xs) e.1 refused

def tryLog (h : Home) (desc : Bool) (xs : List Entry) (e : Entry) (refused : Bool)
    (first log tail : List Event) :=
  checked e ++ (first ++ (log ++ compareEvent (h.live desc xs) e.1 refused :: tail))

-- Buffer size includes any copied prefix. The eager flush has its own
-- allocation and read decisions, independent of the reversal above.
inductive Stored (z : Storage a) (i : Image) (h : Home) (desc : Bool)
    (xs : List Entry) : Image → State → List Event → Prop where
  | kept (small : size (h.live desc xs).buffer < threshold) :
    Stored z i h desc xs i (h.cursor i desc xs) []
  | sent {j pos log} (full : threshold ≤ size (h.live desc xs).buffer)
      (flushed : Resumed z z.eager i h desc xs j pos log) :
    Stored z i h desc xs j (clean j.root pos) log

end MutCursor

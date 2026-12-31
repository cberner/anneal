-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutChangeSpec

namespace MutCursor
open Spec
open Scan (Data absent)

variable {a : Profile}

-- A close has no reason to resume the search. A delayed deletion may
-- leave its copied key in the dying cursor. The page edit is complete.
inductive Saved (z : Storage a) (i : Image) (l r : List Entry) :
    State → Image → State → List Event → Prop where
  | idle {s : State} (clear : s.run = absent) : Saved z i l r s i s []
  | flushed {h desc xs j q} (rebuilt : Rebuilt z i h desc xs j q)
      (before : l = (h.live desc xs).before) (after : r = (h.live desc xs).after) :
    Saved z i l r (h.cursor i desc xs) j (clean j.root absent)
      (flushLog a i h desc xs accepted j.root)

-- The final header, including the count, describes the exact logical
-- rows. Check consuming close with its implicit drop and standalone
-- drop from the same starting state against the same events.
structure Closed (z : Storage a) (i : Image) (s : State) (l r : List Entry)
    (failed : Bool) (j : Image) : Prop where
  valid : Valid a j
  rows : j.rows = l ++ r
  finish : ∃ t log, Saved z i l r s j t log ∧ t.root = j.root ∧ t.run = absent ∧
    Finished s failed accepted t log

def Finalizes (z : Storage a) (i : Image) (s : State) (l r : List Entry)
    (failed : Bool) :=
  (∃ j, Closed z i s l r failed j) ∨
  ∃ h desc xs why root, s = h.cursor i desc xs ∧
    Pending a i h desc xs ∧ l = (h.live desc xs).before ∧ r = (h.live desc xs).after ∧
    z.allocate i h xs = .failed why root ∧
    Finished s failed why.result (lost root)
      (flushLog a i h desc xs why.result root ++ [poisonTx])

-- A failed detached peek still owns its original position and run.
-- A failed splice has already consumed the run and poisoned the
-- transaction. Other errors leave no work for close. The header
-- returned by a failed page mutation remains opaque.
def CleanUp (z : Storage a) (i : Image) (s : State) (l r : List Entry) (t : State) :=
  Blocked t ∧
  ((t.run = absent ∧ t.poisoned = false ∧ Finished t true accepted t []) ∨
   (∃ root, t = lost root ∧ Finished t true prior.result t [poisonTx]) ∨
   (t = s ∧ t.run ≠ absent ∧ Finalizes z i s l r true))

def Closing : Prop :=
  ∀ a i s l r, Ready a i s l r → ∀ (z : Storage a) failed, Finalizes z i s l r failed

end MutCursor

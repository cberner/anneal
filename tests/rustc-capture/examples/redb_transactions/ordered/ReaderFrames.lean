-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TypedCalls
import ReaderOpen

namespace MVCC.ReaderFrames
open TypedCalls MirEvidenceTxReadMir ReaderCounts

-- The last return marker names the origin of local zero. A counter
-- service ignores that marker. The registration service checks the
-- pair returned after releasing both guards.
def Completed {S} (t : Call) (act : MirView.Service S) (x y : S) :=
  MirView.fold act x t.events = some y ∧
  ∀ (Mem : Type) (op : MirView.Primitive Mem) (read : Mem → S), MirView.Frame op read act →
    ∀ a z, read a = x → MirView.Applies op a t.log z →
      act (read z) (.returned (t.state 0)) = some y

def Checked {S} (b : MirView.Body) (path : List Nat) (act : MirView.Service S)
    (x y : S) :=
  (∃ t, Uses b path t) ∧ ∀ t, Uses b path t → Completed t act x y

-- n is the number of other active references and k the number of
-- persistent pins. The two zero tests differ when k is positive.
def acquirePath (n : Nat) := if n = 0 then [1, 0] else [0]
def releasePath (n : Nat) := [if n = 0 then 1 else 0]

def Removed (n k : Nat) :=
  Checked body_guardDrop [0, 1] ReaderCalls.guard 0 1 ∧
  Checked body_deallocate [] (deallocate k) (n + k + 1) (n + k) ∧
  Checked body_removeRef (releasePath n) changeCount (n + k + 1) (n + k) ∧
  Checked body_decrement (releasePath (n + k)) ReadCode.effect (n + k + 1) (n + k)

def Law :=
  (∀ (M : Type) (h : Header M), Checked body_registerRead [0, 0, 0, 0]
    (ReaderCalls.register (ReaderCalls.pairAt h)) .start (.complete (latest h).user)) ∧
  (∀ n, Checked body_addRef [1, 1] changeCount n n) ∧
  (∀ n k, Checked body_addRef (acquirePath n) changeCount (n + k) (n + k + 1)) ∧
  (∀ n k, Removed n k) ∧
  ∀ f, Checked body_registerRead (ReaderOpen.decisions f) ReaderOpen.errorStep 0
    (match f with | .lock => 1 | _ => 0)

end MVCC.ReaderFrames

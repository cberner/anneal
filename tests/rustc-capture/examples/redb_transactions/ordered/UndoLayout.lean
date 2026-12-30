-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutRead
import UndoImage

namespace MVCC.UndoLayout
open FileGrowth DeviceCall

structure File where
  format : Format
  current : Layout
  saved : Layout

structure Valid (a : File) : Prop where
  present : LayoutMath.Input a.format a.current
  saved : LayoutMath.Input a.format a.saved
  order : a.saved.slots a.format ≤ a.current.slots a.format

abbrev File.grew (a : File) := a.saved.slots a.format < a.current.slots a.format

def File.query (a : File) (io failed : Bool) : UndoImage.Request :=
  ⟨io, a.current.len a.format, a.saved.len a.format, failed⟩

def File.resize (a : File) (q : UndoImage.Request) :=
  if q.io then none else if a.grew then some q.failed else none

abbrev Read (M : Type) := Invocation M LayoutOps.State

structure Calls (M : Type) where
  current : Read M
  saved : Read M
  again : Option (Read M)

variable {M : Type}

def returnsAt (i : Read M) (n : Nat) :=
  (i.view.read i.input.after).get 0 = .number n

def Size (a : File) (q : UndoImage.Request) : Option (Read M) → Prop
  | none => ¬q.original < q.current
  | some i => q.original < q.current ∧ Started (LayoutRead.length a.format a.saved) i ∧
    returnsAt i q.original

-- Link the length fields of the caller to the returned numbers.
-- On the resize branch the length argument comes from a second
-- call on the saved layout, including when storage returns Err.
def Entered (a : File) (q : UndoImage.Request) : Option (Calls M) → Prop
  | none => q.io = true
  | some t => q.io = false ∧ Started (LayoutRead.length a.format a.current) t.current ∧
    Started (LayoutRead.length a.format a.saved) t.saved ∧
    returnsAt t.current q.current ∧ returnsAt t.saved q.original ∧ Size a q t.again

def Checked (a : File) (q : UndoImage.Request) : Option (Calls M) → Prop
  | none => q.io = true ∧ q.change = none
  | some t =>
    q.io = false ∧ q.current = a.current.len a.format ∧ q.original = a.saved.len a.format ∧
    match t.again with
    | none => ¬a.grew
    | some i => a.grew ∧ returnsAt i (a.saved.len a.format)

abbrev Sample := Calls (ReplayDevice.Tracked LayoutOps.State)

def Law :=
  ∀ a, Valid a →
    (∀ io failed, ∃ t : Option Sample, Entered a (a.query io failed) t) ∧
    ∀ M q (t : Option (Calls M)), Entered a q t →
      Checked a q t ∧ q.change = a.resize q

end MVCC.UndoLayout

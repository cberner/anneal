-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeviceCall
import EntryImage
import LockImage

namespace MVCC.SaveCounter
open ControllerPath DeviceCall ReaderCounts MirEvidenceSaveMir

-- The live map counts every reference. A second map counts only
-- persistent ones. Converting a fresh guard changes the second map
-- alone. Deleting it later changes both maps under the tracker lock.
structure State where
  total : Nat
  pins : Option Nat
  borrowed : Bool
  cell : Option Nat
  pair : Option (Nat × Bool)
  read : Option Nat
  test : Option Bool
  ask : Option (Nat × Nat)
  unlock : Bool
  decrement : Option Nat

def begin (t : Nat) (p : Option Nat) : State :=
  ⟨t, p, false, none, none, none, none, none, false, none⟩

def scalar (s : State) : MirView.Input → Option Nat
  | .move ⟨8, [.field 1 _]⟩ | .move ⟨11, [.field 1 _]⟩ =>
    s.pair.map fun pair => Slots.bit pair.2
  | .move ⟨9, []⟩ | .move ⟨12, []⟩ => s.test.map Slots.bit
  | _ => none

def State.write (s : State) : Option State :=
  s.pair.map fun v => { s with pins := some v.1 }

def State.compare (s : State) :=
  s.read.map fun n => { s with test := some (n == 0) }

-- Record both counts at the call to active_transaction_lock_references.
-- The returned scalar must be the checked difference at this point.
def transfer (n : Nat) (overflow : Bool) (s : State) : Instruction → Option State
  | .edge (.call ⟨"alloc::collections::BTreeMap::<K, V, A>::entry", _⟩
      [.move ⟨6, []⟩, .move ⟨7, []⟩] 5 _) => some { s with borrowed := true }
  | .edge (.call ⟨"alloc::collections::btree_map::Entry::<'a, K, V, A>::or_insert", _⟩
      [.move ⟨5, []⟩, .scalar _ 0] 4 _) =>
    if s.borrowed then some { s with cell := some (s.pins.getD 0) } else none
  | .statement (.assign ⟨8, []⟩
      (.binary "AddWithOverflow" (.copy ⟨4, [.deref]⟩) (.scalar _ 1))) =>
    s.cell.map fun k => { s with pair := some (k + 1, overflow) }
  | .statement (.assign ⟨4, [.deref]⟩ (.use (.move ⟨8, [.field 0 _]⟩) true)) =>
    s.write
  | .edge (.call ⟨"transaction_tracker::State::active_transaction_lock_references", _⟩
      [.move ⟨11, []⟩, .move ⟨12, []⟩] 10 _) =>
    some { s with read := some n, ask := some (s.total, s.pins.getD 0) }
  | .statement (.assign ⟨9, []⟩ (.binary "Eq" (.move ⟨10, []⟩) (.scalar _ 0))) =>
    s.compare
  | .edge (.call ⟨"transaction_tracker::State::release_active_transaction_lock", _⟩
      [.move ⟨14, []⟩, .move ⟨15, []⟩] 13 _) => some { s with unlock := true }
  | .edge (.call ..) | .statement (.assign ⟨_, _ :: _⟩ _) => none
  | _ => some s

def release (s : State) : Instruction → Option State
  | .edge (.call ⟨"transaction_tracker::State::decrement_reference_count", _⟩
      [.move ⟨4, []⟩, .move ⟨5, []⟩] 3 _) =>
    (ReadCode.previous s.total).map fun t => { s with total := t, decrement := some s.total }
  | .edge (.call ⟨"alloc::collections::BTreeMap::<K, V, A>::get_mut", _⟩
      [.move ⟨8, []⟩, .move ⟨9, []⟩] 7 _) => some { s with borrowed := true }
  | .edge (.call ⟨"core::option::Option::<T>::unwrap", _⟩ [.move ⟨7, []⟩] 6 _) =>
    if s.borrowed then s.pins.map fun k => { s with cell := some k } else none
  | .statement (.assign ⟨11, []⟩
      (.binary "SubWithOverflow" (.copy ⟨6, [.deref]⟩) (.scalar _ 1))) =>
    s.cell.map fun k => { s with pair := some (k - 1, k == 0) }
  | .statement (.assign ⟨6, [.deref]⟩ (.use (.move ⟨11, [.field 0 _]⟩) true)) =>
    s.write
  | .statement (.assign ⟨13, []⟩ (.use (.copy ⟨6, [.deref]⟩) true)) =>
    some { s with read := s.pins }
  | .statement (.assign ⟨12, []⟩ (.binary "Eq" (.move ⟨13, []⟩) (.scalar _ 0))) =>
    s.compare
  | .edge (.call ⟨"alloc::collections::BTreeMap::<K, V, A>::remove", _⟩
      [.move ⟨15, []⟩, .move ⟨16, []⟩] 14 _) =>
    if s.pins = some 0 then some { s with pins := none } else none
  | .edge (.call ..) | .statement (.assign ⟨_, _ :: _⟩ _) => none
  | _ => some s

def counter (step : State → Instruction → Option State) : MirEval.Device State :=
  ⟨scalar, fun _ op s => step s op⟩

def converted (n k : Nat) (s : State) :=
  s.total = n + k + 1 ∧ s.pins = some (k + 1) ∧ s.ask = some (s.total, k + 1) ∧
  ReadCode.activeLocks s.total (k + 1) = s.read ∧ s.read = some n ∧
  s.unlock = (n == 0) ∧ s.decrement = none

def convert (n k : Nat) : Request State :=
  ⟨body_convertPin, SaveMir.convertPin, counter (transfer n (LockRun.full k 0)),
   begin (n + k + 1) (present k), ReaderFrames.releasePath n, converted n k⟩

def remove (n k : Nat) : Request State :=
  ⟨body_removePin, SaveMir.removePin, counter release,
   begin (n + k + 1) (some (k + 1)), ReaderFrames.releasePath k,
   fun s => s.decrement = some (n + k + 1) ∧ s.total = n + k ∧
     s.read = some k ∧ s.pins = present k ∧ s.unlock = false⟩

def Law :=
  ∀ n k, (n + k < 18446744073709551615 → Valid (convert n k)) ∧ Valid (remove n k)

end MVCC.SaveCounter

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueDevice

namespace MVCC.ProcessDevice
open QueueDevice ProcessLines

-- The copied input and pending-page index have different lifetimes.
-- A successful claim updates the index immediately. It never alters
-- an outstanding vector of the copied input.
structure State where
  index : Unpersisted.State
  remaining : Rows
  queried : Option (Nat × Nat)
  filtered : List (List Nat)
  replacements : Rows
  processed : List Nat

def start (s : Unpersisted.State) : State := ⟨s, [], none, [], [], []⟩

def service (data : Data) (s : State) : String → List Cell → Option (Cell × State)
  | "sync::spin::Mutex::<T>::lock", [_] => some (.lock, s)
  | "core::result::Result::<T, E>::unwrap", [.lock] => some (.guard, s)
  | "core::ops::Deref::deref", [.guard]
  | "core::ops::DerefMut::deref_mut", [.guard] => some (.guard, s)
  | "tree_store::page_store::page_manager::UnpersistedState::data_freed_in_range",
      [.guard, .number lo, .number hi] =>
    some (.rows (selected lo hi data), { s with queried := some (lo, hi) })
  | "alloc::vec::Vec::<T, A>::len", [.rows rs] => some (.number rs.length, s)
  | "alloc::vec::Vec::<T>::with_capacity", [.number _] => some (.ids, s)
  | "core::iter::IntoIterator::into_iter", [.rows rs] =>
    some (.plain, { s with remaining := rs })
  | "core::iter::Iterator::next", [_] =>
    some (.yielded s.remaining.head?, { s with remaining := s.remaining.tail })
  | "core::iter::IntoIterator::into_iter", [.pages ps] => some (.pages ps, s)
  | "core::iter::Iterator::filter", [.pages ps, .predicate] => some (.filter ps, s)
  | "core::iter::Iterator::collect", [.filter ps] =>
    let r := collect s.index ps
    some (.pages r.kept, { s with index := r.state, filtered := ps :: s.filtered })
  | "tree_store::page_store::page_manager::UnpersistedState::replace_data_freed",
      [.guard, .number i, .pages kept] =>
    some (.plain, { s with replacements := (i, kept) :: s.replacements })
  | "alloc::vec::Vec::<T, A>::push", [_, .number i] =>
    some (.plain, { s with processed := i :: s.processed })
  | _, _ => none

-- next and push operate on the sole iterator and output vector.
-- ProcessFrames independently checks these two receiver origins on
-- every lap. Keep the actual id arguments at replace and at push.
def enter (s : Unpersisted.State) (lo hi : Nat) (data : Data) : State :=
  { start s with remaining := selected lo hi data, queried := some (lo, hi) }

def finish (s : State) (rows : Rows) : State :=
  let out := result s.index rows
  let ids := rows.map Prod.fst
  { s with index := out.state, remaining := []
           filtered := (rows.map Prod.snd).reverse ++ s.filtered
           replacements := (ids.zip out.kept).reverse ++ s.replacements
           processed := ids.reverse ++ s.processed }

def request (s : Unpersisted.State) (lo hi : Nat) (data : Data) :
    DeviceCall.Request (Machine State) :=
  ⟨MirEvidenceUnpersistedMir.body_process, UnpersistedMir.process, device (service data),
    begin (start s) (.number lo) (.number hi), ProcessFrames.path (selected lo hi data),
    fun z => z.locals 0 = .ids ∧ z.state = finish (enter s lo hi data) (selected lo hi data)⟩

def Law := ∀ s lo hi data, DeviceCall.Valid (request s lo hi data)

end MVCC.ProcessDevice

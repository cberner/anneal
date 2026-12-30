-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocCells
import CeilRun

namespace MVCC.AllocRun
open Pages AllocCells DeviceCall
open Buddy (Layout address stop Fits)

-- Consume search responses in order. The controller supplies the
-- order and policy for each search, the arguments for address_range
-- and the exact storage request. These are outputs of the check.
def service (s : State) (i : Nat) : String → List Cell → Option State
  | "tree_store::page_store::page_manager::TransactionalMemory::get_page_size",
      [.memory g] => some (s.put i (.number g.size))
  | "core::num::<impl usize>::div_ceil", [.number n, .number size] =>
    some (s.put i (.number (GrantSize.units size n)))
  | "tree_store::page_store::page_manager::ceil_log2", [.number n] =>
    some ((s.put i (.number (GrantSize.ceil n))).note (.round n))
  | "sync::spin::Mutex::<T>::lock", [.mutex] => some (s.put i (.ok .lock))
  | "core::result::Result::<T, E>::unwrap", [.ok v] => some (s.put i v)
  | "core::ops::DerefMut::deref_mut", [.lock] => some (s.put i .lock)
  | "tree_store::page_store::page_manager::TransactionalMemory::allocate_helper_retry",
      [.lock, .number k, .number b] =>
    match s.attempts with
    | [] => none
    | p :: tail =>
      let after := { s with attempts := tail }
      some ((after.put i (.ok (.candidate p))).note (.search k b p))
  | "tree_store::page_store::page_manager::TransactionalMemory::grow",
      [.memory _, .lock, .number k] =>
    some ((s.put i (.ok .plain)).note (.grow k))
  | "core::ops::Try::branch", [.ok x] => some (s.put i (.next x))
  | "core::option::Option::<T>::unwrap", [.candidate (some p)] => some (s.put i (.page p))
  | "core::convert::Into::into", [.number x] => some (s.put i (.number x))
  | "tree_store::page_store::base::PageNumber::address_range",
      [.page p, .number off, .number stride, .number pad, .number size] =>
    let l : Layout := ⟨off, stride, pad, size⟩
    let r := Cell.span (address l (page p)) (stop l (page p))
    some ((s.put i r).note (.address p l))
  | "core::convert::TryInto::try_into", [.number n] => some (s.put i (.ok (.number n)))
  | "core::ops::Deref::deref", [.storage] => some (s.put i .storage)
  | "tree_store::page_store::cached_file::PagedCachedFile::write",
      [.storage, .number a, .number n, .number fresh] =>
    some ((s.put i (.ok (.buffer a n))).note (.write a n fresh))
  | "core::default::Default::default", [] => some (s.put i .plain)
  | _, _ => none

def answers (p : Nat) (grow : Bool) :=
  if grow then [none, some p] else [some p]

-- The log records the last effect first.
def effects (g : Geometry) (n p : Nat) (low grow : Bool) : List Effect :=
  let k := GrantSize.order g.size n
  let b := Slots.bit low
  let past := [Effect.round (GrantSize.units g.size n)]
  let prior := if grow then .grow k :: .search k b none :: past else past
  .unlock :: .write (address g.layout (page p)) (capacity g.size p) 1 ::
    .address p g.layout :: .search k b (some p) :: prior

def request (g : Geometry) (n p : Nat) (low grow : Bool) : Request State :=
  ⟨MirEvidenceBuddyMir.body_allocateHelper, BuddyMir.allocateHelper, device service,
    start (.memory g) (.number n) (.number (Slots.bit low)) (answers p grow),
    PoolFrames.path grow, Result g p (effects g n p low grow)⟩

structure Sized (g : Geometry) (n p : Nat) : Prop where
  positive : 0 < g.size
  valid : (page p).valid
  order : (page p).order = GrantSize.order g.size n
  fits : Fits g.layout (page p)
  limit : stop g.layout (page p) < SpanRun.word

structure Checked (g : Geometry) (n p : Nat) (low grow : Bool) : Prop where
  helper : Valid (request g n p low grow)
  rounding : Valid (CeilRun.request (GrantSize.units g.size n))
  width : SpanRun.Checked g.layout p
  bounds : GrantSize.Rounded g.size n
  enough : n ≤ capacity g.size p
  minimum : ∀ q, n ≤ capacity g.size q → (page p).order ≤ (page q).order
  count : n < SpanRun.word

def Law :=
  ∀ g n p, Sized g n p → ∀ low grow, Checked g n p low grow

end MVCC.AllocRun

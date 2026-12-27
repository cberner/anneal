-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Protocol
import AllocationMir
import OwnershipMir

namespace MVCC.AllocationCode
open Flow AllocationMir

-- Each writer gets a new shared set. Cloning the allocator preserves
-- both the transaction's set and its memory, as required by the two
-- namespaces and the mutator helpers.
def allocator (mem policy pages : Value) :=
  Value.op "tree_store::page_store::page_manager::PageAllocator" [mem, policy, pages]

def Handles :=
  trace freshAllocator [] = some [
    .call 0 "tree_store::page_store::page_manager::UncommittedPages::new" [],
    .call 1 "alloc::sync::Arc::<T>::new" [.result 0],
    .returned (allocator (.input 1) (.input 2) (.result 1))] ∧
  trace cloneAllocator [] = some [cloned 0 (member 1 0), cloned 1 (member 1 1),
    cloned 2 (member 1 2),
    .returned (allocator (.result 0) (.result 1) (.result 2))] ∧
  trace uncommitted [] = some [deref 0 (member 1 2),
    .call 1 "tree_store::page_store::page_manager::UncommittedPages::contains"
      [.result 0, .input 2], .returned (.result 1)] ∧
  trace mutable [] = some [deref 0 (member 1 0),
    .call 1 "tree_store::page_store::page_manager::TransactionalMemory::get_page_mut"
      [.result 0, .input 2], .returned (.result 1)] ∧
  trace query [] = some [deref 0 (member 1 0),
    .call 1 "tree_store::page_store::page_manager::TransactionalMemory::get_page"
      [.result 0, .input 2, .input 3], .returned (.result 1)]

def direct :=
  [Event.branch (.tag (member 1 1)) 0, deref 3 (member 1 0),
   .call 4 "tree_store::page_store::page_manager::TransactionalMemory::allocate"
     [.result 3, .input 2, .input 3], tried 5 4]

def low (k i j : Nat) :=
  [deref k (member 1 0),
   .call i "tree_store::page_store::page_manager::TransactionalMemory::allocate_lowest"
     [.result k, .input 2, .input 3], tried j i]

def policyLow := .branch (.tag (member 1 1)) 1 :: low 2 10 11

def record (i k : Nat) (v : Value) :=
  Event.call i "tree_store::page_store::page_manager::UncommittedPages::insert"
    [.result k, v]

def register (src k i j : Nat) :=
  [arm src 0, deref k (member 1 2),
   .call i "tree_store::page_store::base::Page::get_page_number" [payload src],
   record j k (.result i), ok (payload src)]

def Allocations :=
  trace allocate [0, 0] = some (direct ++ register 5 16 17 18) ∧
  trace allocate [1, 0] = some (policyLow ++ register 11 16 17 18) ∧
  trace lowest [0] = some (low 0 1 2 ++ register 2 12 8 9) ∧
  trace allocate [0, 1] = some (direct ++
    [arm 5 1, errorExit 8 5, .returned (.result 8)]) ∧
  trace allocate [1, 1] = some (policyLow ++
    [arm 11 1, errorExit 14 11, .returned (.result 14)]) ∧
  trace lowest [1] = some (low 0 1 2 ++
    [arm 2 1, errorExit 6 2, .returned (.result 6)])

def remove :=
  [deref 0 (member 1 2),
   .call 1 "tree_store::page_store::page_manager::UncommittedPages::remove"
     [.result 0, .input 2]]

def release (i k : Nat) :=
  [deref k (member 1 0),
   .call i "tree_store::page_store::page_manager::TransactionalMemory::free"
     [.result k, .input 2, .input 3]]

def tryFree :=
  Event.call 0 "tree_store::page_store::page_manager::PageAllocator::free_if_uncommitted"
    [.input 1, .input 2, .input 3]

-- conditional_free queues only the unsuccessful remove. The separate
-- unconditional free entry needs a retirement or rollback certificate.
def Frees :=
  trace freeOwned [1] = some (remove ++ [.branch (.result 1) 1] ++
    release 4 3 ++ [.returned (.lit 1)]) ∧
  trace freeOwned [0] =
    some (remove ++ [.branch (.result 1) 0, .returned (.lit 0)]) ∧
  trace conditional [1] = some [tryFree, .branch (.result 0) 1, .returned unit] ∧
  trace conditional [0] = some [tryFree, .branch (.result 0) 0,
    .call 3 "alloc::vec::Vec::<T, A>::push" [.input 4, .input 2], .returned unit] ∧
  trace free [] = some (remove ++ release 3 2 ++ [.returned unit])

def Transfers :=
  trace takeAll [0] = some [.call 0 "core::default::Default::default" [],
    .call 1 "core::iter::IntoIterator::into_iter" [member 1 0],
    .call 3 "core::iter::Iterator::next" [.result 1], arm 3 0,
    .returned (.result 0)] ∧
  turn takeAll 3 [1] = some [.call 3 "core::iter::Iterator::next" [.input 6],
    arm 3 1, locked 6 (component 3 0), unwrap 8 6, derefMut 9 (.result 8),
    .call 10 "core::mem::take" [.result 9],
    .call 11 "core::iter::Extend::extend" [.input 2, .result 10],
    .drop (.result 8), .stopped 3] ∧
  origins takeAll 0 3 [] [2, 6] = some [.result 0, .result 1] ∧
  trace adopt [0] = some [
    .call 0 "core::iter::IntoIterator::into_iter" [.input 2],
    .call 2 "core::iter::Iterator::next" [.result 0], arm 2 0,
    .drop (.result 0), .returned unit] ∧
  turn adopt 2 [1, 1] = some [
    .call 2 "core::iter::Iterator::next" [.input 5], arm 2 1, deref 5 (member 1 0),
    .call 7 "tree_store::page_store::page_manager::TransactionalMemory::claim_unpersisted"
      [.result 5, payload 2], .branch (.result 7) 1, deref 9 (member 1 2),
    record 11 9 (payload 2), .stopped 2] ∧
  trace claim [] = some [locked 0 (member 1 0), unwrap 1 0, derefMut 2 (.result 1),
    .call 3 "tree_store::page_store::page_manager::UnpersistedState::claim"
      [.result 2, .input 2], .drop (.result 1), .returned (.result 3)]

def Law := Handles ∧ Allocations ∧ Frees ∧ Transfers

end MVCC.AllocationCode

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SaveCode

namespace MVCC.RestoreCode
open Flow ReclaimCode SaveMir

def attempt := [
  Event.call 39 restoreInner.path [.input 1, .input 2],
  .call 40 "core::result::Result::<T, E>::is_err" [.result 39]]

def Validate :=
  trace localId [] = some (HorizonCode.guard ++ [
    .call 3 "alloc::collections::BTreeMap::<K, V, A>::get" [field 2 6, .input 2],
    .call 4 "core::option::Option::<T>::map" [.result 3, .op registryId.path []],
    .drop (.result 1), .returned (.result 4)]) ∧
  trace registryId [] = some [.returned (member 2 0)] ∧
  trace notValid [] = some [
    .call 0 "alloc::collections::BTreeSet::<T, A>::contains"
      [member 1 2, .input 2], .returned (.result 0)] ∧
  slice restore 0 20 [0, 0, 0] = some [
    .call 0 "core::convert::AsRef::as_ref" [member 1 0],
    .call 1 "core::ptr::from_ref" [.result 0],
    .call 2 "tree_store::page_store::savepoint::Savepoint::db_address" [.input 2],
    .branch (.op "Ne" [.result 1, .result 2]) 0, deref 5 (member 1 0),
    .call 6 saveName.path [.input 2], .call 7 localId.path [.result 5, .result 6],
    locked 8 (member 1 16), unwrap 9 8, deref 10 (.result 9),
    .call 11 saveName.path [.input 2], .call 12 notValid.path [.result 10, .result 11],
    .drop (.result 9), .call 14 localKey.path [.input 2],
    .call 15 "core::cmp::PartialEq::ne" [.result 7, just (.result 14)],
    .branch (.result 15) 0, .branch (.result 12) 0, .stopped 20] ∧
  sites restore restoreInner.path = [39] ∧
  exitEvents restore 39 [0] [39, 40, 42] =
    some (attempt ++ [.returned (.result 39)]) ∧
  exitEvents restore 39 [1] [39, 40, 42] = some (attempt ++ [
    .call 42 "transactions::WriteTransaction::poison" [.input 1],
    .returned (.result 39)])

def later (id : Value) := fromKey (key id (.lit 0))

-- Replace the private user root, discard pending table updates and
-- cancel the later data retirements. System retirements stay queued.
def Restore :=
  trace restoreTables [1] = some [
    .call 0 "alloc::collections::BTreeMap::<K, V, A>::is_empty" [member 1 0],
    .branch (.result 0) 1, .call 2 restoreRoot.path [member 1 3, .input 2],
    .returned unit] ∧
  trace restoreRoot [] = some [
    .call 0 "tree_store::btree::BtreeMut::<K, V>::set_root" [member 1 0, .input 2],
    TrackingCode.clearMap 1 3, .returned unit] ∧
  trace allData [] = some [.returned (.lit 1)] ∧
  slice restoreInner 0 49 [0, 0, 0, 0] = some [
    locked 0 (member 1 5), unwrap 1 0, derefMut 2 (.result 1),
    .call 3 savedRoot.path [.input 2],
    .call 4 restoreTables.path [.result 2, .result 3], .drop (.result 1),
    .call 6 saveId.path [.input 2], inc 7 (.result 6), raw 8 (.result 7),
    locked 9 (member 1 6), unwrap 10 9, derefMut 11 (.result 10),
    table 12 (.result 11) data, tried 13 12, arm 13 0,
    extractFrom 165 (payload 13) (later (.result 8)) allData, tried 19 165,
    arm 19 0, iterator 166 (payload 19), next 25 (.result 166), arm 25 0,
    .call 167 "table::ExtractIf::<'a, K, V, F>::close" [payload 19],
    tried 34 167, arm 34 0, .drop (payload 13), .drop (.result 10),
    locked 40 (member 1 5), unwrap 41 40, deref 42 (.result 41),
    .call 43 "tree_store::table_tree::TableTreeMut::page_allocator" [field 42 3],
    deref 44 (.result 41), deref 45 (field 44 1),
    .call 46 BuddyMir.reset.path [.result 45], iterator 47 (.result 46),
    .stopped 49] ∧
  turn restoreInner 25 [1, 0] = some [next 25 (.input 49), arm 25 1,
    tryPayload 27 25, arm 27 0, .drop (payload 27), .stopped 25] ∧
  origins restoreInner 0 49 [0, 0, 0, 0] [13, 76, 79, 91] =
    some [.result 8, .result 41, .result 43, .result 47]

-- Only the current transaction's reset list goes directly to free.
-- Older allocations pass through the data-freed vector at this
-- writer's epoch and await the usual reader test.
def Queue :=
  turn restoreInner 49 [1, 0, 0] = some [next 49 (.input 91), arm 49 1,
    .branch (.lit 0) 0, .branch (.lit 0) 0, trackNone 65,
    free 66 (.input 79) (payload 49) 65, .drop (.result 65), .stopped 49] ∧
  slice restoreInner 49 90 [0, 0, 0] = some [
    next 49 (.input 91), arm 49 0, .drop (.input 91), deref 69 (.input 76),
    deref 70 (field 69 2), locked 71 (.result 70), unwrap 72 71,
    derefMut 73 (.result 72), .call 74 "alloc::vec::Vec::<T, A>::clear" [.result 73],
    locked 75 (member 1 6), unwrap 76 75, derefMut 77 (.result 76),
    table 78 (.result 77) allocated, tried 79 78, arm 79 0,
    range 171 (payload 79) (later (.input 13)), tried 84 171, arm 84 0,
    iterator 86 (payload 84), .stopped 90] ∧
  origins restoreInner 49 90 [0, 0, 0] [121, 161] =
    some [.result 72, .result 86] ∧
  turn restoreInner 90 [1, 0, 0] = some [next 90 (.input 161), arm 90 1,
    tryPayload 92 90, arm 92 0, .drop (component 92 0),
    derefMut 174 (.input 121), value 98 (component 92 1),
    pages 99 98, tried 100 99, arm 100 0, extend 102 (.result 174) (payload 100),
    .drop (component 92 1), .stopped 90] ∧
  sectionEvents restoreInner 90 112 [0] [90, 177, 108, 109, 110] =
    some [next 90 (.input 161), deref 177 (member 1 1),
      .call 108 saveId.path [.input 2],
      .call 109 UnpersistedMir.laterPages.path [.result 177, .result 108],
      iterator 110 (.result 109), .stopped 112] ∧
  turn restoreInner 112 [1] = some [next 112 (.input 200), arm 112 1,
    derefMut 114 (.input 121), push 116 (.result 114) (payload 112), .stopped 112]

def Invalidate :=
  trace laterSaves [] = some (HorizonCode.guard ++ [
    .call 3 "alloc::collections::BTreeMap::<K, V, A>::range" [field 2 6,
      pair (.op "core::ops::Bound::Excluded" [.input 2])
        (.op "core::ops::Bound::Unbounded" [])],
    .call 4 "core::iter::Iterator::map" [.result 3, .op laterId.path []],
    .call 5 "core::iter::Iterator::collect" [.result 4],
    .drop (.result 1), .returned (.result 5)]) ∧
  trace laterId [] = some [.returned (member 2 0)] ∧
  exitEvents restoreInner 112 [0, 0, 0]
    [122, 123, 124, 125, 126, 127, 128, 130, 133, 137, 179] = some [
      deref 122 (member 1 0), .call 123 saveName.path [.input 2],
      .call 124 laterSaves.path [.result 122, .result 123],
      locked 125 (member 1 16), unwrap 126 125, derefMut 127 (.result 126),
      .call 128 invalidated.path [.result 127, .result 124],
      .call 130 "transactions::WriteTransaction::list_persistent_savepoints" [.input 1],
      iterator 133 (payload 131), next 137 (.result 133),
      .call 179 saveId.path [.input 2], .store (member 1 15) (just (.result 179)),
      returnedUnit] ∧
  turn restoreInner 137 [1, 1, 0] = some [next 137 (.input 238), arm 137 1,
    .call 139 saveName.path [.input 2], .branch (.op "Gt" [payload 137, field 139 0]) 1,
    .call 142 deleteSaved.path [.input 1, payload 137], tried 143 142, arm 143 0,
    .stopped 137]

def Law := Validate ∧ Restore ∧ Queue ∧ Invalidate

end MVCC.RestoreCode

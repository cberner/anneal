-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Protocol
import CommitMir
import Publication
import PublishMir
import ReadCode

namespace MVCC.CommitCode
open Flow CommitMir

-- Follow the pending directory into the commit. flush_inner supplies
-- its M3 root, PageTracker::close the allocations, and swap the freed
-- list. Order matters here and at the eventual memory call.
def Flush :=
  trace flushAndClose [0, 0, 0] = some [
    .call 0 "tree_store::table_tree::TableTreeMut::flush_inner" [.input 1],
    arm 0 0, deref 4 (member 1 5),
    .call 5 "tree_store::page_store::base::PageTracker::close" [.result 4],
    tried 6 5, arm 6 0, .call 35 "alloc::vec::Vec::<T>::new" [],
    deref 11 (member 1 4), locked 12 (.result 11),
    checkedLock 13 12, tried 14 13, arm 14 0, derefMut 36 (payload 14),
    .call 19 "core::convert::AsMut::as_mut" [.result 36],
    .call 20 "core::mem::swap" [.result 19, .result 35],
    .drop (payload 14), ok (.op "tuple" [payload 0, payload 6, .result 35])]

def directory :=
  [locked 14 (member 1 5), unwrap 15 14, derefMut 16 (.result 15),
   .call 17 "tree_store::table_tree::TableTreeMut::flush_and_close"
     [field 16 3], tried 18 17]

def collect :=
  [Event.call 44 "core::iter::IntoIterator::into_iter" [component 18 1],
   .call 45 "core::iter::Iterator::collect" [.result 44]]

def restored :=
  [deref 10 (member 1 1),
   .call 11 "tree_store::page_store::page_manager::TransactionalMemory::drop_unpersisted_data_freed_after"
     [.result 10, .field (member 1 15) 0]]

def setTrace (modified : Bool) (mode : Durability) :=
  let ds := match mode, modified with
    | .deferred, false => [0, 0, 1, 0, 0]
    | .deferred, true => [1, 0, 0]
    | .immediate, false => [0, 1, 0, 1]
    | .immediate, true => [1, 1, 1, 1, 0, 1]
  trace setMode ds

def modified :=
  [locked 0 (member 1 16), unwrap 1 0, deref 2 (.result 1),
   .call 3 "transactions::SavepointTransactionState::has_created_or_deleted"
     [.result 2], .drop (.result 1)]

def immediateTag := Value.op "transactions::InternalDurability::Immediate" []
def deferredTag := Value.op "transactions::InternalDurability::None" []

def concurrency (i j k : Nat) :=
  [deref i (member 1 1),
   .call j "tree_store::page_store::page_manager::TransactionalMemory::concurrency_mode"
     [.result i],
   .call k "db::ConcurrencyMode::is_multi_process_writable" [.result j],
   .branch (.result k) 0]

def setDurable :=
  [.branch (.tag (.input 2)) 1, Event.branch (.lit 0) 0,
   .branch (.tag (.input 2)) 1, .store (member 1 10) immediateTag, returnedUnit]

-- The savepoint state is queried while the writer holds its lock.
-- Read the deleted list only when the created set is empty.
def touched (created deleted : List Nat) :=
  match (trace changes [Slots.bit created.isEmpty]).bind List.getLast? with
  | some (.returned (.lit 1)) => some true
  | some (.returned (.op "Not" [.result 2])) => some (!deleted.isEmpty)
  | _ => none

def Changes :=
  trace changes [0] = some
    [.call 0 "alloc::collections::BTreeSet::<T, A>::is_empty" [member 1 0],
     .branch (.result 0) 0, .returned (.lit 1)] ∧
  trace changes [1] = some
    [.call 0 "alloc::collections::BTreeSet::<T, A>::is_empty" [member 1 0],
     .branch (.result 0) 1,
     .call 2 "alloc::vec::Vec::<T, A>::is_empty" [member 1 1],
     .returned (.op "Not" [.result 2])] ∧
  ∀ c d, touched c d = some (!c.isEmpty || !d.isEmpty)

def Modes :=
  setModeTags = [("transactions::Durability::None", 0),
    ("transactions::Durability::Immediate", 1)] ∧
  equalModeTags = [("transactions::InternalDurability::None", 0),
    ("transactions::InternalDurability::Immediate", 1)] ∧
  equalPostTags = [("transactions::PostCommitFree::Enabled", 0),
    ("transactions::PostCommitFree::Disabled", 1)] ∧
  trace equalMode [] = some [.returned (.op "Eq" [.tag (.input 1), .tag (.input 2)])] ∧
  trace equalPost [] = some [.returned (.op "Eq" [.tag (.input 1), .tag (.input 2)])] ∧
  trace helperMode [] = some [.returned immediateTag] ∧
  trace durableCommitMode [] =
    some [.returned (.op "transactions::PostCommitFree::Enabled" [])] ∧
  setTrace false .deferred = some (modified ++
    [.branch (.result 3) 0, .branch (.tag (.input 2)) 0, .branch (.lit 1) 1] ++
    concurrency 15 16 17 ++
    [.branch (.tag (.input 2)) 0, .store (member 1 10) deferredTag, returnedUnit]) ∧
  setTrace true .deferred = some (modified ++
    [.branch (.result 3) 1, .branch (.tag (.input 2)) 0, .branch (.lit 0) 0,
     err (.op "error::SetDurabilityError::PersistentSavepointModified" [])]) ∧
  setTrace false .immediate =
    some (modified ++ [.branch (.result 3) 0] ++ setDurable) ∧
  setTrace true .immediate = some (modified ++
    [.branch (.result 3) 1, .branch (.tag (.input 2)) 1, .branch (.lit 1) 1] ++
    setDurable) ∧
  trace twoPhase [] = some [.store (member 1 11) (.input 2), .returned unit] ∧
  trace quick [1] = some [.branch (.input 2) 1,
    .store (member 1 13) (.input 2), .returned unit] ∧
  trace quick [0, 0] = some [.branch (.input 2) 0, deref 1 (member 1 1),
    .call 2 "tree_store::page_store::page_manager::TransactionalMemory::concurrency_mode"
      [.result 1],
    .call 3 "db::ConcurrencyMode::is_multi_writer" [.result 2],
    .branch (.result 3) 0, .store (member 1 13) (.input 2), .returned unit] ∧
  trace disablePost [] = some [.store (member 1 14)
    (.op "transactions::PostCommitFree::Disabled" []), .returned unit] ∧
  Changes

def configured (changed : Bool) (mode : Durability) :=
  ((setTrace changed mode).map (List.filter (focus []))).bind fun events =>
    match events with
    | [.store (.field (.input 1) 10) (.op "transactions::InternalDurability::Immediate" []),
        .returned _] => some Durability.immediate
    | [.store (.field (.input 1) 10) (.op "transactions::InternalDurability::None" []),
        .returned _] => some Durability.deferred
    | _ => none

def selectCalls (path : List Nat) :=
  (trace helper path).map (List.filter (control
    [3, 4, 5, 10, 11, 14, 15, 16, 17, 24, 26, 27, 28, 29, 34, 35, 36,
     37, 44, 45, 47, 48, 99]))

def finalize (i : Nat) : Event :=
  .call i "transactions::WriteTransaction::apply_savepoint_state_on_commit"
    [.input 1]

def setup (repair restore : Bool) :=
  [Event.branch (member 1 13) (Slots.bit repair)] ++
  (if repair then [.store (member 1 11) (.lit 1)] else []) ++
  concurrency 3 4 5 ++ [.branch (.tag (member 1 15)) (Slots.bit restore)] ++
  (if restore then restored else []) ++ directory

def test (n : Nat) :=
  [arm 18 0, .call 24 "core::cmp::PartialEq::eq"
     [member 1 10, .name helperMode.path],
   .branch (.result 24) n]

def durability (n : Nat) : Event := .branch (.tag (member 1 10)) n

def adopt := test 1 ++ [deref 26 (member 1 1),
  .call 27 "tree_store::page_store::page_manager::TransactionalMemory::take_post_commit_allocations"
    [.result 26],
  .call 28 "transactions::WriteTransaction::page_allocator" [.input 1],
  .call 29 "tree_store::page_store::page_manager::PageAllocator::adopt_unpersisted"
    [.result 28, .result 27], durability 1,
  .call 34 "transactions::WriteTransaction::store_data_freed_pages"
    [.input 1, component 18 2], tried 39 34]

def durableArgs := adopt ++ [arm 39 0] ++ collect ++ [durability 1,
  .call 47 "transactions::WriteTransaction::durable_commit"
    [.input 1, component 18 0, .result 45, .input 2], tried 55 47]

def deferredArgs := test 0 ++ [durability 0,
  .call 35 "alloc::vec::Vec::<T, A>::is_empty" [component 18 2],
  deref 36 (member 1 1),
  .call 37 "tree_store::page_store::page_manager::TransactionalMemory::record_unpersisted_data_freed"
    [.result 36, member 1 4, component 18 2]] ++ collect ++ [durability 0,
  .call 48 "transactions::WriteTransaction::non_durable_commit"
    [.input 1, component 18 0, .result 45, .op "Not" [.result 35]], tried 49 48]

-- Service inputs in order of use. The third response is the result of
-- the selected callee. The second is used only by the immediate path.
def caller (mode : Durability) (repair restore flushError storeError failed : Bool) :=
  let ds := [Slots.bit repair, 0, Slots.bit restore]
  let tail := if failed then [1, 0] else [0, 1, 1]
  selectCalls (ds ++ if flushError then [1] else match mode with
    | .immediate =>
      if storeError then [0, 1, 1, 1, 1] else [0, 1, 1, 0, 1] ++ tail
    | .deferred => [0, 0, 0, 0] ++ tail)

def normal := [Event.branch (.result 68) 1, .branch (.result 84) 1, returnedUnit]

def helperExit (mode : Durability) (failed : Bool) :=
  match mode with
  | .immediate => durableArgs ++
    if failed then [arm 55 1, errorExit 58 55, .branch (.lit 0) 0, .returned (.result 58)]
    else [arm 55 0] ++ normal
  | .deferred => deferredArgs ++
    if failed then [arm 49 1, errorExit 52 49, .branch (.lit 0) 0, .returned (.result 52)]
    else [arm 49 0, finalize 99] ++ normal

def target (events : List Event) : Option Durability :=
  events.findSome? fun e => match e with
    | .call 47 "transactions::WriteTransaction::durable_commit" _ => some .immediate
    | .call 48 "transactions::WriteTransaction::non_durable_commit" _ => some .deferred
    | _ => none

def Dispatch :=
  Modes ∧
  (∀ changed mode, configured changed mode =
    match mode with
    | .deferred => if changed then none else some .deferred
    | .immediate => some .immediate) ∧
  ∀ repair restore,
    let head := setup repair restore
    selectCalls [Slots.bit repair, 0, Slots.bit restore, 1] =
      some (head ++ [arm 18 1, errorExit 22 18, .returned (.result 22)]) ∧
    selectCalls [Slots.bit repair, 0, Slots.bit restore, 0, 1, 1, 1, 1] =
      some (head ++ adopt ++ [arm 39 1, errorExit 42 39, .branch (.lit 1) 1,
        .returned (.result 42)]) ∧
    ∀ mode failed, caller mode repair restore false false failed =
      some (head ++ helperExit mode failed)

-- Assume that draining the pending data queue, processing frees and
-- flushing allocation records preserve the transaction id, input user
-- root and memory handles across the intervening loops. Check both
-- checksum paths and all call sites that publish. Freed-page iteration
-- and its safety are separate obligations.
def finalized (i fromBlock : Nat) : Event :=
  .call i "tree_store::table_tree::TableTreeMut::finalize_dirty_checksums"
    [payload fromBlock]

def flush (i k : Nat) : Event :=
  .call i "tree_store::table_tree::TableTreeMut::flush_table_root_updates"
    [field k 0]

def system :=
  [locked 138 (member 1 6), unwrap 42 138, derefMut 45 (.result 42), flush 46 45,
   tried 47 46]

def durableCall : Event :=
  .call 76 "tree_store::page_store::page_manager::TransactionalMemory::commit"
    [.result 75, .input 2, payload 70, member 1 4, member 1 11,
     member 1 12, .input 4]

def atChecksum (ds : List Nat) :=
  origins durableCommit 0 69 ds [1, 2, 4, 76, 94] =
    some [.input 1, .input 2, .input 4, payload 37, payload 47]

def after :=
  [Event.call 143 "tree_store::page_store::page_manager::PageAllocator::take_allocated_since_commit"
     [.input 147], deref 83 (member 1 0), deref 84 (member 1 1),
   .call 85 "transaction_tracker::TransactionTracker::clear_pending_non_durable_commits"
     [.result 83, .result 84], finalize 102,
   .call 103 "core::cmp::PartialEq::eq" [member 1 14, .name durableCommitMode.path]]

def post : Event :=
  .call 110 "transactions::WriteTransaction::process_data_freed_pages_after_commit"
    [.input 1, .input 2, .input 147, .input 76]

def localOnly :=
  [deref 105 (member 1 1),
   .call 106 "tree_store::page_store::page_manager::TransactionalMemory::concurrency_mode"
     [.result 105],
   .call 107 "db::ConcurrencyMode::is_multi_process_writable" [.result 106]]

def complete (ds : List Nat) :=
  exitEvents durableCommit 78 ds [80, 143, 83, 84, 85, 102, 103, 105, 106, 107, 110, 114]

def Durable :=
  sectionEvents durableCommit 0 48 [0, 0, 0, 0, 0] [138, 42, 45, 46, 47] =
    some (system ++ [.stopped 48]) ∧
  atChecksum [0, 0, 0, 0, 0, 0, 0, 0] ∧
  atChecksum [0, 0, 0, 0, 0, 0, 0, 1, 0, 0] ∧
  slice durableCommit 69 78 [0] = some [
    .call 69 "tree_store::table_tree::TableTreeMut::finalize_dirty_checksums"
      [.input 94], tried 70 69, arm 70 0,
    .call 142 "transactions::WriteTransaction::page_allocator" [.input 1],
    deref 75 (member 1 1), durableCall, tried 77 76, .stopped 78] ∧
  origins durableCommit 69 78 [0] [1, 2, 76, 147, 150] =
    some [.input 1, .input 2, .input 76, .result 142, .result 77] ∧
  slice durableCommit 78 143 [0] =
    some [.branch (.tag (.input 150)) 0, .stopped 143] ∧
  complete [1, 1, 0] = some [
    .call 80 "core::ops::FromResidual::from_residual" [member 150 0],
    .returned (.result 80)] ∧
  complete [0, 0, 0] = some (after ++ [returnedUnit]) ∧
  complete [0, 0, 1, 0, 0] = some (after ++ localOnly ++ [post, returnedUnit]) ∧
  complete [0, 0, 1, 0, 1, 0, 0] =
    some (after ++ localOnly ++ [post, errorExit 114 111, .returned (.result 114)])

def dataAndSystem := pair (payload 46) (payload 35)

def deferredCall : Event :=
  .call 55 "tree_store::page_store::page_manager::TransactionalMemory::non_durable_commit"
    [.result 54, .input 2, .field dataAndSystem 0, member 1 4, .result 52]

def memory := [locked 10 (member 1 6), unwrap 11 10, derefMut 103 (.result 11),
  flush 40 103, tried 41 40, finalized 43 41, tried 46 43,
  .call 51 "transactions::WriteTransaction::page_allocator" [.input 1],
  .call 52 "tree_store::page_store::page_manager::PageAllocator::take_allocated_since_commit"
    [.result 51], deref 54 (member 1 1), deferredCall, tried 56 55]

def allocated := [deref 106 (member 1 1),
  .call 61 "tree_store::page_store::page_manager::TransactionalMemory::record_unpersisted_allocations"
    [.result 106, member 1 4, .input 3],
  deref 65 (member 1 0), deref 66 (member 1 1), deref 67 (member 1 1),
  .call 68 "tree_store::page_store::page_manager::TransactionalMemory::get_last_durable_transaction_id"
    [.result 67], tried 69 68]

def register (hasData : Bool) :=
  allocated ++ [
    .call 71 "transaction_tracker::TransactionTracker::register_non_durable_commit"
      [.result 65, .result 66, member 1 4, payload 69,
       if hasData then .lit 1 else .input 24], tried 74 71]

def deferredPath (ds : List Nat) :=
  exitEvents volatileCommit 57 ds [59, 106, 61, 65, 66, 67, 68, 69, 71, 74]

def Deferred :=
  sectionEvents volatileCommit 0 57 [0, 0, 0, 0, 0, 0]
    [10, 11, 103, 40, 41, 43, 46, 51, 52, 54, 55, 56] =
      some (memory ++ [.stopped 57]) ∧
  origins volatileCommit 0 57 [0, 0, 0, 0, 0, 0] [1, 3, 4, 24, 115] =
    some [.input 1, .input 3, .input 4, .field dataAndSystem 1, .result 56] ∧
  slice volatileCommit 57 106 [0] =
    some [.branch (.tag (.input 115)) 0, .stopped 106] ∧
  deferredPath [1, 1] = some [
    .call 59 "core::ops::FromResidual::from_residual" [member 115 0],
    .returned (.result 59)] ∧
  deferredPath [0, 0, 1, 0] = some (allocated ++ [.returned (.result 72)]) ∧
  deferredPath [0, 0, 0, 1, 0] =
    some (register false ++ [.returned (.result 77)]) ∧
  ∀ hasData : Bool,
    deferredPath [0, Slots.bit hasData, 0, 0, 0] =
      some (register hasData ++ [returnedUnit])

-- The optional data reclamation pass has its own visibility point.
-- Its closure writes freed_any through a reference. Its contract
-- selects the no-op path iff it was never invoked.
def nextId :=
  Event.call 0 "transaction_tracker::TransactionId::next" [member 1 4]

def triple := Value.op "tuple" [payload 35, payload 30, payload 16]

def extra := [nextId, finalized 75 25,
  .call 40 "tree_store::page_store::page_manager::PageAllocator::take_allocated_since_commit"
    [.input 3],
  .call 44 "tree_store::page_store::page_manager::TransactionalMemory::record_post_commit_allocations"
    [.result 41, .result 43], deref 45 (member 1 1),
  .call 46 "tree_store::page_store::page_manager::TransactionalMemory::non_durable_commit"
    [.result 45, .input 2, .field triple 0, .result 0, .result 40], tried 47 46]

def reserved := extra ++ [
  .call 52 "transaction_tracker::TransactionTracker::reserve_transaction_id"
    [.result 77, .result 0, member 1 4],
  .call 55 "transaction_tracker::TransactionTracker::register_non_durable_commit"
    [.result 53, .result 54, .result 0, member 1 4, .field triple 1], tried 56 55]

-- extract_freed_pages receives a closure borrowing local 22. Track
-- exactly this mutable capture, and use its last store to resume at
-- the call's successor. Dropping a borrowed read handle cannot produce
-- this effect. The service contract invokes it once per extracted page.
def extraction :=
  fetch epilogue 15 = some ⟨[
    .bind 37 (.mutRef ⟨38, []⟩), .bind 41 (.use (.read ⟨7, []⟩)),
    .bind 43 (.mutRef ⟨22, []⟩), .bind 44 (.use (.read ⟨1, []⟩)),
    .bind 45 (.use (.read ⟨3, []⟩)),
    .bind 42 (.op afterRelease.path
      [.read ⟨43, []⟩, .read ⟨44, []⟩, .read ⟨45, []⟩])],
    .call "transactions::WriteTransaction::extract_freed_pages"
      [.read ⟨37, []⟩, .name "transactions::DATA_FREED_TABLE", .read ⟨41, []⟩,
       .read ⟨42, []⟩] 36 (some 16)⟩ ∧
  trace afterRelease [0] = some [
    .store (member 1 0) (.lit 1), .branch (.lit 0) 0,
    .call 7 "tree_store::page_store::base::PageTracker::ignore" [],
    .call 8 "tree_store::page_store::page_manager::PageAllocator::free"
      [member 1 2, .input 2, .result 7], .drop (.result 7), .returned unit] ∧
  fetch epilogue 73 = some ⟨[.bind 52 (.use (.read ⟨22, []⟩))],
    .switch (.read ⟨52, []⟩) [(0, 22)] 23⟩

def flagged (pages : List Nat) (initial : Value) : Option Value :=
  match pages with
  | [] => some initial
  | _ :: _ =>
    match trace afterRelease [0] with
    | some (.store (.field (.input 1) 0) value :: _) => some value
    | _ => none

def afterSweep (bounded : Bool) (pages : List Nat) (stop : Option Nat)
    (tail : List Nat) : Option (List Event) :=
  match run epilogue (some 16) (.next 0 .input [Slots.bit bounded] id) with
  | .done before env =>
    match env 22 with
    | .lit 0 =>
      (flagged pages (env 22)).bind fun value =>
        let ds := 0 :: Slots.bit (!pages.isEmpty) :: tail
        (resume epilogue stop (.next 16 (put env 22 value) ds id)).map fun after =>
          before.dropLast ++ after
    | _ => none
  | _ => none

def epiloguePath (bounded : Bool) (pages ds : List Nat) :=
  (afterSweep bounded pages none ds).map
    (List.filter (focus [0, 75, 40, 44, 45, 46, 47, 50, 52, 55, 56, 59, 61]))

def Epilogue :=
  extraction ∧
  (∀ pages, flagged pages (.lit 0) = some (.lit (Slots.bit (!pages.isEmpty)))) ∧
  (∀ bounded, epiloguePath bounded [] [1] = some [nextId, returnedUnit]) ∧
  ∀ bounded p ps,
    epiloguePath bounded (p :: ps) [0, 0, 0, 1] =
      some (extra ++ [errorExit 50 47, .returned (.result 50)]) ∧
    epiloguePath bounded (p :: ps) [0, 0, 0, 0, 1] =
      some (reserved ++ [errorExit 59 56, .returned (.result 59)]) ∧
    epiloguePath bounded (p :: ps) [0, 0, 0, 0, 0] =
      some (reserved ++ [
        .call 61 "transaction_tracker::TransactionTracker::mark_non_durable_freed_pages_processed"
          [.result 78, .field triple 2], returnedUnit])

-- A deferred publication (including the extra system commit) pins
-- the primary id, indexed by the new id. Failure of the first lock or
-- of addRef returns before either insertion. A duplicate is a panic.
def pin := ReadCode.header ++
  [arm 1 0, locked 30 (member 1 0), unwrap 7 30,
   derefMut 8 (.result 7),
   .call 9 TxReadMir.addRef.path [.result 8, .input 2, .input 4, payload 1],
   tried 10 9]

def save := pin ++ [arm 10 0, derefMut 31 (.result 7),
  .call 15 "alloc::collections::BTreeMap::<K, V, A>::insert"
    [field 31 8, .input 3, .input 4],
  .call 16 "core::option::Option::<T>::is_none" [.result 15],
  .branch (.result 16) 1]

def mark := [derefMut 20 (.result 7),
  .call 22 "alloc::collections::BTreeSet::<T, A>::insert"
    [field 20 9, .input 3]]

def unlock := [Event.drop (.result 7), .drop (payload 1)]

-- The ordinary and epilogue controllers use this exact trace on
-- successful registration. Extract the work key from the same trace.
def registered (more : Bool) :=
  trace PublishMir.register [0, 0, 1, Slots.bit more]

def Registration :=
  trace PublishMir.register [1] = some (ReadCode.header ++
    [arm 1 1, errorExit 5 1, .returned (.result 5)]) ∧
  trace PublishMir.register [0, 1] = some (pin ++
    [arm 10 1, errorExit 13 10] ++ unlock ++ [.returned (.result 13)]) ∧
  trace PublishMir.register [0, 0, 0] = none ∧
  ∀ more : Bool,
    registered more =
      some (save ++ [.branch (.input 5) (Slots.bit more)] ++
        (if more then mark else []) ++ unlock ++ [returnedUnit])

-- Decode the actual pin target, inserted pair and optional work key.
def record (id base : Nat) (more : Bool) : Option ((Nat × Nat) × List Nat) :=
  match (registered more).map (List.filter (focus [9, 15, 22])) with
  | some (.call 9 _ [_, _, .input 4, _] ::
      .call 15 _ [.field (.result 31) 8, .input 3, .input 4] :: tail) =>
    match tail with
    | [.returned _] => some ((id, base), [])
    | [.call 22 _ [.field (.result 20) 9, .input 3], .returned _] =>
      some ((id, base), [id])
    | _ => none
  | _ => none

-- The durable path takes the whole map and releases the *value*
-- in each entry. The loop never consumes the separate work set.
def release := [Event.call 6 "core::iter::Iterator::next" [.input 13],
  arm 6 1, derefMut 9 (.input 3),
  .call 11 TxReadMir.removeRef.path [.result 9, .input 2, component 6 1],
  .stopped 6]

def Clearing :=
  trace PublishMir.clear [0] = some [locked 0 (member 1 0), unwrap 1 0,
    derefMut 2 (.result 1), .call 3 "core::mem::take" [field 2 8],
    .call 4 "core::iter::IntoIterator::into_iter" [.result 3],
    .call 6 "core::iter::Iterator::next" [.result 4], arm 6 0,
    .drop (.result 4), .drop (.result 1), .returned unit] ∧
  origins PublishMir.clear 0 6 [] [2, 3, 13] =
    some [.input 2, .result 1, .result 4] ∧
  turn PublishMir.clear 6 [1] = some release

def unpin : List (Nat × Nat) → Option (List Nat)
  | [] => some []
  | (_, base) :: rest =>
    match turn PublishMir.clear 6 [1] with
    | some [_, _, _, .call 11 _ [_, _, .field (.field (.result 6) 0) 1], _] =>
      (unpin rest).map fun tail => base :: tail
    | _ => none

def Tracking :=
  Registration ∧ Clearing ∧
  (∀ id base more, record id base more =
    some ((id, base), if more then [id] else [])) ∧
  ∀ entries, unpin entries = some (entries.map Prod.snd)

def publishers (b : Body) (now later : List Nat) :=
  sites b PublishMir.publish.path = now ∧ sites b PublishMir.barrier.path = later

def Footprint :=
  sites helper durableCommit.path = [47] ∧
  sites helper volatileCommit.path = [48] ∧
  sites durableCommit epilogue.path = [110] ∧
  publishers helper [] [] ∧ publishers durableCommit [76] [] ∧
  publishers volatileCommit [] [55] ∧ publishers epilogue [] [46] ∧
  stores durableCommit = [] ∧ stores volatileCommit = [] ∧ stores epilogue = []

def Law := Flush ∧ Dispatch ∧ Durable ∧ Deferred ∧ Epilogue ∧ Footprint ∧ Tracking

end MVCC.CommitCode

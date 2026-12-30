-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditCode

namespace MVCC.PathCode
open Flow PathMir EditCode

def tree := member 1 0
def root (k i : Nat) := Value.field (.field (member 1 k) 0) i
def hint := Value.op "tree_store::page_store::base::PageHint::None" []

def getPage (i : Nat) (a p : Value) :=
  Event.call i AllocationMir.query.path [a, p, hint]

def getChild (i : Nat) (page key : Value) :=
  Event.call i "tree_store::btree_base::BranchAccessor::<'b, T>::child_for_key"
    [page, key]

def go (i p : Nat) (key : Value) :=
  Event.call i descend.path [.input 1, payload p, key]

-- get_mut can change even the path to a missing key. The destination
-- passed to the next helper is either the checked page or a fresh copy.
-- On return from the latter branch the earlier page has been queued.
def RootPath :=
  slice rootMut 3 5 [1] =
    some [owner 3 tree (member 4 0), .branch (.result 3) 1, .stopped 5] ∧
  sectionEvents rootMut 0 42 [1, 1, 0] [3, 5, 41] = some [
    owner 3 tree (root 2 0), .store (root 2 1) deferred,
    writable 5 tree (root 2 0), go 41 6 (.result 2), .stopped 42] ∧
  sectionEvents rootMut 0 42 [1, 0, 0, 0]
      [3, 18, 22, 51, 52, 33, 34, 37, 38, 41] = some [
    owner 3 tree (root 2 0),
    .call 18 OwnershipMir.pageSize.path [root 2 0, .result 17],
    alloc 22 tree (.result 20) (.result 21), getPage 51 tree (root 2 0),
    mutBytes 52 (payload 23), memory 33 (payload 28),
    copy 34 (.result 52) (.result 33), push 37 (.result 36) (root 2 0),
    number 38 (payload 23), .store (root 2 0) (.result 38),
    .store (root 2 1) deferred, go 41 23 (.result 2), .stopped 42]

def ChildPath :=
  slice descend 22 24 [1] =
    some [owner 22 tree (member 43 1), .branch (.result 22) 1, .stopped 24] ∧
  sectionEvents descend 20 68 [1, 0] [21, 22, 24, 25, 26, 27, 66, 67] = some [
    getChild 21 (.result 20) (.input 3), owner 22 tree (field 21 1),
    mutBytes 24 inputPage, openBranch 25 (.result 24),
    redirect 26 (.result 25) (field 21 0) (field 21 1) deferred,
    writable 27 tree (field 21 1), drop 66 inputPage,
    go 67 28 (.input 3), .stopped 68] ∧
  sectionEvents descend 20 68 [0, 0, 0]
      [21, 22, 40, 44, 75, 76, 55, 56, 59, 60, 61, 62, 63, 66, 67] = some [
    getChild 21 (.result 20) (.input 3), owner 22 tree (field 21 1),
    .call 40 OwnershipMir.pageSize.path [field 21 1, .result 39],
    alloc 44 tree (.result 42) (.result 43), getPage 75 tree (field 21 1),
    mutBytes 76 (payload 45), memory 55 (payload 50),
    copy 56 (.result 76) (.result 55), push 59 (.result 58) (field 21 1),
    mutBytes 60 inputPage, openBranch 61 (.result 60), number 62 (payload 45),
    redirect 63 (.result 61) (field 21 0) (.result 62) deferred,
    drop 66 inputPage, go 67 45 (.input 3), .stopped 68]

def helper (i : Nat) (a b : Value) :=
  Event.call i "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::new"
    [member 1 2, tree, a, b]
def edit (i : Nat) := helper i (member 1 4) (member 1 5)
def key := Value.input 2
def value := Value.input 3
def call (i : Nat) (b : Body) (h v : Value) := Event.call i b.path [h, key, v]

-- For insert_inplace, the caller must first reserve the path to the
-- same key in this transaction. Check both ways of reserving the
-- directory entry and flushing it after the table callback. A branch
-- can retain an earlier reservation when its child identity and
-- checksum are unchanged. Skipping a rewrite confers no new grant.
def unchanged (b : Nat) := noSplit 457 1 ++ [
  .call 314 "core::cmp::PartialEq::eq" [member 603 0, .input 595],
  .branch (.result 314) b]

def sameSum (b : Nat) := Event.branch (.op "Eq" [member 603 1, .input 599]) b

def Reservation :=
  slice TxEditMir.insert 457 317 [1, 1, 1] =
    some (unchanged 1 ++ [sameSum 1, .stopped 317]) ∧
  slice TxEditMir.insert 457 322 [1, 1, 0] =
    some (unchanged 1 ++ [sameSum 0, .stopped 322]) ∧
  slice TxEditMir.insert 457 322 [1, 0] = some (unchanged 0 ++ [.stopped 322]) ∧
  slice TxEditMir.insert 457 322 [0] = some (noSplit 457 0 ++ [.stopped 322]) ∧
  sectionEvents openFlush 0 38 [1, 0, 0, 0, 0, 0] [4, 21, 35] = some [
    call 4 force tree (.result 2),
    .call 21 "core::ops::FnOnce::call_once" [value, .op "tuple" [.result 20]],
    call 35 caller tree (.result 34), .stopped 38] ∧
  sectionEvents createFlush 0 42 [1, 0, 1, 0, 0, 0, 0] [13, 25, 39] = some [
    call 13 treeInsert tree (.result 55),
    .call 25 "core::ops::FnOnce::call_once" [value, pair (.input 1) (.result 24)],
    call 39 caller tree (.result 38), .stopped 42] ∧
  sectionEvents force 0 13 [0, 0] [10] =
    some [call 10 treeInsert (.input 1) (.result 9), .stopped 13] ∧
  slice treeInsert 0 2 [] = some [edit 0, call 1 insertKey (.result 0) value,
    .stopped 2] ∧
  sectionEvents insertKey 0 5 [] [4] = some [
    .call 4 insertBytes.path [.input 1, .result 1, .result 3], .stopped 5] ∧
  sectionEvents insertBytes 0 8 [1, 0] [1, 5] = some [
    getPage 1 allocator (root 0 0),
    .call 5 TxEditMir.insert.path [.input 1, payload 2, root 0 1, key, value, .lit 1],
    .stopped 8]

-- The caller acquires PageMut before entering the asserting helper.
-- Directory.lean derives permission from the reservation and callback
-- history before this call, including for the reselected children.
def AssertPath :=
  slice putInPlace 0 3 [] = some [
    .call 0 "core::option::Option::<T>::expect"
      [member 1 0, .name "\"Key not found (tree is empty)\""],
    writable 1 allocator (field 0 0), tried 2 1, .stopped 3] ∧
  slice replaceInPlace 0 33 [1, 2] = some [
    number 0 inputPage, owner 1 allocator (.result 0),
    .branch (.result 1) 1, memory 3 inputPage,
    .check (.op "Lt" [.lit 0, .op "PtrMetadata" [.result 3]]) true,
    .branch (.index (.result 3) (.lit 0)) 2, width 8,
    .call 29 "tree_store::btree_base::BranchAccessor::<'b, T>::new"
      [inputPage, .result 8],
    getChild 30 (.result 29) value, writable 31 allocator (field 30 1),
    tried 32 31, .stopped 33] ∧
  sectionEvents caller 0 7 [] [4, 5] = some [
    helper 4 (.result 3) (.result 2), call 5 putInPlace (.result 4) value, .stopped 7] ∧
  sectionEvents putInPlace 0 12 [0] [1, 11] = some [
    writable 1 allocator (field 0 0),
    .call 11 replaceInPlace.path [.input 1, payload 2, .result 8, .result 10],
    .stopped 12] ∧
  slice replaceInPlace 0 4 [0] = some [number 0 inputPage,
    owner 1 allocator (.result 0), .branch (.result 1) 0, .stopped 4] ∧
  slice replaceInPlace 0 3 [1] = some [number 0 inputPage,
    owner 1 allocator (.result 0), .branch (.result 1) 1, .stopped 3] ∧
  sectionEvents replaceInPlace 0 28 [1, 1, 1, 1] [0, 1, 22, 26, 27] = some [
    number 0 inputPage, owner 1 allocator (.result 0), mutBytes 22 inputPage,
    openLeaf 26 (.result 22) (.result 24) (.result 25),
    replace 27 (.result 26) (field 13 0) (.input 4), .stopped 28] ∧
  sectionEvents replaceInPlace 0 45 [1, 2, 0, 0] [0, 1, 30, 31, 35, 50, 43, 44] = some [
    number 0 inputPage, owner 1 allocator (.result 0),
    getChild 30 (.result 29) value, writable 31 allocator (field 30 1),
    .call 35 replaceInPlace.path [.input 1, payload 32, value, .input 4],
    mutBytes 50 inputPage, openBranch 43 (.result 50),
    redirect 44 (.result 43) (field 30 0) (field 30 1) deferred, .stopped 45]

def guardPage := Value.field (member 51 0) 0
def sub := Value.op "SubWithOverflow" [field 12 1, field 12 0]
def last := Value.op "AddWithOverflow" [member 1 1, member 1 2]

-- A mutation through a borrowed value uses the exclusively held leaf.
-- Detaching releases it before the fallback goes through insert_bytes.
def Guards :=
  sectionEvents descend 0 17 [1, 1] [14] = some [
    .call 14 makeGuard.path [inputPage, field 12 0, .field sub 0], .stopped 17] ∧
  trace makeGuard [] = some [
    .returned (.op "tree_store::btree_base::AccessGuardMutInPlace"
      [.input 1, .input 2, .input 3, .op "core::marker::PhantomData" []])] ∧
  sectionEvents insertReserve 0 9 [] [3, 6] =
    some [edit 3, call 6 insertKey (.result 3) (.result 5), .stopped 9] ∧
  trace asMutable [] = some [mutBytes 0 (member 1 0),
    .check (.field last 1) false,
    .call 2 "core::ops::IndexMut::index_mut"
      [.result 0, .op "core::ops::Range" [member 1 1, .field last 0]],
    .call 3 "types::MutInPlaceValue::from_bytes_mut" [.result 2],
    .returned (.result 3)] ∧
  slice writeValue 24 31 [1] = some [width 24,
    .call 25 "tree_store::btree_base::LeafMutator::<'b>::sufficient_replace_inplace_space"
      [guardPage, member 51 1, member 1 2, .result 24, .input 7],
    .branch (.result 25) 1, mutBytes 27 guardPage, width 28,
    openLeaf 29 (.result 27) (member 1 2) (.result 28),
    replace 30 (.result 29) (member 51 1) (.input 7), .stopped 31] ∧
  sectionEvents writeValue 24 51 [0, 1] [50] = some [
    .store (member 1 0) (.op "tree_store::btree_base::MutEntry::Detached"
      [.result 44, .input 19]),
    .call 50 "tree_store::btree_base::ReplaceValue::replace_value"
      [member 1 1, .result 48, .input 7], .stopped 51] ∧
  sectionEvents replaceValue 0 3 [] [0, 1] = some [
    edit 0, call 1 insertBytes (.result 0) value, .stopped 3]

def next (i : Nat) (it : Value) :=
  Event.call i "core::iter::Iterator::next" [it]
def into (i : Nat) (v : Value) :=
  Event.call i "core::iter::IntoIterator::into_iter" [v]
def child (i : Nat) (page index : Value) :=
  Event.call i "tree_store::btree_base::BranchAccessor::<'b, T>::child_page"
    [page, index]
def somePage (i k : Nat) :=
  Event.call i "core::option::Option::<T>::unwrap" [.result k]

def dirty (b : Nat) := [owner 0 tree inputPage, .branch (.result 0) b]

def enters (body : Body) :=
  slice body 0 3 [0] = some (dirty 0 ++ [.stopped 3]) ∧
  slice body 0 7 [1, 0] = some (dirty 1 ++ [
    writable 2 tree inputPage, tried 4 2, arm 4 0, .stopped 7])

def sealChild (b : Nat) :=
  [next 20 (.input 37), arm 20 1, child 22 (.input 27) (payload 20),
   somePage 24 22, owner 25 tree (.result 24), .branch (.result 25) b]

-- Only dirty children recurse. The second loop writes their checksums
-- to the mutable parent that was checked on entry.
def Checksums :=
  slice checksum 0 4 [1, 0] = some [
    .branch (.tag (member 1 1)) 1, owner 1 tree (root 1 0),
    .branch (.result 1) 0, .stopped 4] ∧
  slice checksum 0 5 [1, 1] = some [
    .branch (.tag (member 1 1)) 1, owner 1 tree (root 1 0),
    .branch (.result 1) 1, .call 3 sealTree.path [.input 1, root 1 0],
    .stopped 5] ∧
  enters sealTree ∧
  origins sealTree 0 20 [1, 0, 2] [8, 27, 31, 37] =
    some [payload 4, .result 13, .result 16, .result 18] ∧
  turn sealTree 20 [1, 0] = some (sealChild 0 ++ [.stopped 20]) ∧
  turn sealTree 20 [1, 1, 0] = some (sealChild 1 ++ [
    .call 27 sealTree.path [.input 1, .result 24], tried 28 27, arm 28 0,
    push 52 (.input 31) (.op "tuple" [payload 20, .result 24, payload 28]),
    .stopped 20]) ∧
  slice sealTree 20 39 [0] = some [next 20 (.input 37), arm 20 0,
    mutBytes 23 (.input 8), openBranch 36 (.result 23),
    into 37 (.input 31), .stopped 39] ∧
  origins sealTree 20 39 [0] [69, 76] = some [.result 36, .result 37] ∧
  turn sealTree 39 [1] = some [next 39 (.input 76), arm 39 1,
    redirect 41 (.input 69) (component 39 0) (component 39 1) (component 39 2),
    .stopped 39]

def visitChild (b : Nat) :=
  [next 24 (.input 47), arm 24 1, child 26 (.input 39) (payload 24),
   somePage 28 26, owner 29 tree (.result 28), .branch (.result 29) b]

def visitLeaf (pc p i arg : Nat) :=
  [Event.call pc "tree_store::btree_base::LeafPageMut::<'a>::new"
    [payload p, member 1 3, member 1 4],
   .call i "core::ops::Fn::call" [.input arg, .op "tuple" [.result pc]]]

def Visit :=
  slice visitor 2 5 [0] = some [
    owner 2 tree (member 4 0), .branch (.result 2) 0, .stopped 5] ∧
  sectionEvents visitor 0 18 [1, 1, 0, 1] [2, 4, 16, 17] = some
    ([owner 2 tree (payload 0), writable 4 tree (payload 0)] ++
     visitLeaf 16 6 17 2 ++ [.stopped 18]) ∧
  sectionEvents visitor 0 24 [1, 1, 0, 2] [2, 4, 15, 23] = some [
    owner 2 tree (payload 0), writable 4 tree (payload 0), drop 15 (payload 6),
    .call 23 visit.path [.input 1, payload 0, .input 2], .stopped 24] ∧
  enters visit ∧
  sectionEvents visit 0 16 [1, 0, 1] [0, 2, 14, 15] = some
    ([owner 0 tree inputPage, writable 2 tree inputPage] ++
     visitLeaf 14 4 15 3 ++ [.stopped 16]) ∧
  turn visit 24 [1, 0] = some (visitChild 0 ++ [.stopped 24]) ∧
  turn visit 24 [1, 1, 0] = some (visitChild 1 ++ [
    .call 31 visit.path [.input 1, .result 28, .input 3], tried 32 31, arm 32 0,
    .stopped 24]) ∧
  trace TxMoveMir.leafValue [] = some [mutBytes 0 (member 1 0),
    openLeaf 1 (.result 0) (member 1 1) (member 1 2),
    replace 2 (.result 1) (.input 2) (.input 3), .returned unit] ∧
  trace TxMoveMir.mutMemory [] = some [
    .call 0 "tree_store::page_store::cached_file::WritablePage::mem_mut"
      [member 1 0], .returned (.result 0)]

def Inventory :=
  sites rootMut AllocationMir.mutable.path = [5] ∧ sites rootMut mutName = [52] ∧
  sites descend AllocationMir.mutable.path = [27] ∧
  sites descend mutName = [24, 60, 76] ∧
  sites replaceInPlace AllocationMir.mutable.path = [31] ∧
  sites replaceInPlace mutName = [22, 50] ∧
  sites putInPlace AllocationMir.mutable.path = [1] ∧
  sites writeValue mutName = [27] ∧ sites sealTree mutName = [23] ∧
  sites sealTree AllocationMir.mutable.path = [2] ∧
  sites visitor AllocationMir.mutable.path = [4] ∧
  sites visit AllocationMir.mutable.path = [2]

def Law :=
  RootPath ∧ ChildPath ∧ Reservation ∧ AssertPath ∧ Guards ∧
  Checksums ∧ Visit ∧ Inventory

end MVCC.PathCode

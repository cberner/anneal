-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Gates
import TxMoveMir

namespace MVCC.EditCode
open Flow TxEditMir

def allocator := member 1 1
def inputPage := Value.input 2
def owner (pc : Nat) (a p : Value) := Event.call pc AllocationMir.uncommitted.path [a, p]
def writable (pc : Nat) (a p : Value) := Event.call pc AllocationMir.mutable.path [a, p]
def alloc (pc : Nat) (a n tracker : Value) :=
  Event.call pc AllocationMir.allocate.path [a, n, tracker]
def number (pc : Nat) (v : Value) :=
  Event.call pc "tree_store::page_store::base::Page::get_page_number" [v]
def memory (pc : Nat) (v : Value) :=
  Event.call pc "tree_store::page_store::base::Page::memory" [v]
def mutName := "tree_store::page_store::base::PageMut::<'_>::memory_mut"
def mutBytes (pc : Nat) (v : Value) := Event.call pc mutName [v]
def width (pc : Nat) := Event.call pc "types::Value::fixed_width" []
def length (pc : Nat) (v : Value) :=
  Event.call pc "core::slice::<impl [T]>::len" [v]
def copy (pc : Nat) (to src : Value) :=
  Event.call pc "core::slice::<impl [T]>::copy_from_slice" [to, src]
def push (pc : Nat) (to v : Value) :=
  Event.call pc "alloc::vec::Vec::<T, A>::push" [to, v]
def range (i : Nat) := Value.op "core::ops::Range" [field i 0, field i 1]
def deferred := Value.name "tree_store::btree_base::DEFERRED"
def replace (i : Nat) (buf idx v : Value) :=
  Event.call i "tree_store::btree_base::LeafMutator::<'b>::replace" [buf, idx, v]
def openLeaf (i : Nat) (buf k v : Value) :=
  Event.call i "tree_store::btree_base::LeafMutator::<'b>::new" [buf, k, v]
def openBranch (i : Nat) (buf : Value) :=
  Event.call i "tree_store::btree_base::BranchMutator::<'b>::new" [buf]
def redirect (i : Nat) (buf idx child sum : Value) :=
  Event.call i "tree_store::btree_base::BranchMutator::<'b>::write_child_page"
    [buf, idx, child, sum]

def idx := Value.input 19
def found := Value.input 20
def permission (b : Nat) :=
  [number 49 inputPage, owner 50 allocator (.result 49), .branch (.result 50) b]
def fit (b : Nat) :=
  [Event.call 52 "core::ops::Fn::call"
    [.op hasSpace.path [found, inputPage, idx, .input 5, .input 4], .op "tuple" []],
   .branch (.result 52) b]

def Space :=
  slice insert 49 89 [0] = some (permission 0 ++ [.stopped 89]) ∧
  slice insert 49 89 [1, 0] = some (permission 1 ++ fit 0 ++ [.stopped 89]) ∧
  slice insert 49 54 [1, 1] = some (permission 1 ++ fit 1 ++ [.stopped 54]) ∧
  trace hasSpace [1] = some [.branch (member 1 0) 1, width 1, width 2,
    .call 3 "tree_store::btree_base::LeafMutator::<'b>::sufficient_replace_inplace_space"
      [member 1 1, member 1 2, .result 1, .result 2, member 1 3],
    .returned (.result 3)] ∧
  trace hasSpace [0] = some [.branch (member 1 0) 0, width 5, width 6,
    .call 7 "tree_store::btree_base::LeafMutator::<'b>::sufficient_insert_inplace_space"
      [member 1 1, member 1 2, .result 5, .result 6, member 1 4, member 1 3],
    .returned (.result 7)]

def editLeaf (b : Nat) :=
  [drop 63 inputPage, writable 64 allocator (.result 54), tried 65 64, arm 65 0,
   mutBytes 449 (payload 65), width 70, width 71,
   openLeaf 72 (.result 449) (.result 70) (.result 71), .branch found b]

def InPlace :=
  slice insert 54 78 [0, 0, 0] = some
    ([number 54 inputPage, .branch found 0] ++ editLeaf 0 ++
      [.call 76 "tree_store::btree_base::LeafMutator::<'b>::insert"
        [.result 72, idx, .input 4, .input 5], .stopped 78]) ∧
  slice insert 54 78 [1, 0, 1] = some
    ([number 54 inputPage, .branch found 1,
      .call 56 "tree_store::btree_base::LeafAccessor::<'a>::entry" [.input 13, idx],
      .call 57 "core::option::Option::<T>::unwrap" [.result 56],
      .call 58 "tree_store::btree_base::EntryAccessor::<'a>::value" [.result 57],
      .call 59 "alloc::slice::<impl [T]>::to_vec" [.result 58],
      .call 60 "tree_store::btree_base::AccessGuard::<'a, V>::with_owned_value"
        [.result 59]] ++ editLeaf 1 ++
     [replace 74 (.result 72) idx (.input 5), .stopped 78])

def equalSize (b : Nat) :=
  [Event.branch found 1,
   .call 90 "tree_store::btree_base::LeafAccessor::<'a>::entry" [.input 13, idx],
   .call 91 "core::option::Option::<T>::unwrap" [.result 90],
   .call 92 "tree_store::btree_base::EntryAccessor::<'a>::value" [.result 91],
   length 93 (.result 92), length 94 (.input 5),
   .branch (.op "Eq" [.result 93, .result 94]) b]

-- The equal-length patch copies the old leaf before overwriting the
-- value in the new one. Retirement queues the original page number.
def Patch :=
  slice insert 89 126 [0] = some [.branch found 0, .stopped 126] ∧
  slice insert 89 126 [1, 0] = some (equalSize 0 ++ [.stopped 126]) ∧
  slice insert 89 124 [1, 1, 0, 0] = some (equalSize 1 ++ [
    number 96 inputPage, .branch (.lit 0) 0,
    .call 103 "tree_store::btree_base::LeafAccessor::<'a>::value_range"
      [.input 13, idx],
    .call 104 "core::option::Option::<T>::unwrap" [.result 103],
    memory 105 inputPage, length 106 (.result 105), deref 107 (member 1 3),
    alloc 108 allocator (.result 106) (.result 107), tried 109 108, arm 109 0,
    mutBytes 450 (payload 109), memory 114 inputPage,
    copy 115 (.result 450) (.result 114), mutBytes 116 (payload 109),
    .call 117 "core::ops::IndexMut::index_mut" [.result 116, range 104],
    copy 118 (.result 117) (.input 5), number 119 (payload 109),
    length 120 (.input 5),
    .call 121 "tree_store::btree_base::AccessGuardMutInPlace::<'a, V>::new"
      [payload 109, field 104 0, .result 120],
    push 122 (member 1 2) (.result 96),
    .call 123 "tree_store::btree_base::AccessGuard::<'a, V>::with_page"
      [inputPage, range 104], .stopped 124])

def noSplit (i b : Nat) :=
  [Event.call i "core::option::Option::<T>::is_none" [member 603 2],
   .branch (.result i) b]

def introduceParent (b : Nat) :=
  noSplit 322 1 ++
    [number 324 inputPage, owner 325 allocator (.result 324), .branch (.result 325) b]

def update (i k : Nat) :=
  redirect i (.result k) (.input 594) (member 603 0) (member 603 1)

def Parent :=
  slice insert 322 338 [1, 1, 0] = some (introduceParent 1 ++ [
    number 327 inputPage, drop 328 inputPage, writable 329 allocator (.result 327),
    tried 330 329, arm 330 0, mutBytes 458 (payload 330), openBranch 335 (.result 458),
    update 336 335, number 337 (payload 330), .stopped 338]) ∧
  slice insert 322 361 [1, 0, 1, 0] = some (introduceParent 0 ++ noSplit 341 1 ++ [
    number 343 inputPage, memory 344 inputPage, length 345 (.result 344),
    deref 346 (member 1 3), alloc 347 allocator (.result 345) (.result 346),
    tried 348 347, arm 348 0, mutBytes 459 (payload 348), memory 353 inputPage,
    copy 354 (.result 459) (.result 353), mutBytes 355 (payload 348),
    openBranch 356 (.result 355), update 357 356, number 358 (payload 348),
    drop 359 inputPage, .call 360 defer.path [.input 1, .result 343], .stopped 361]) ∧
  slice insert 322 362 [0, 0] = some (noSplit 322 0 ++ noSplit 341 0 ++ [.stopped 362]) ∧
  trace defer [] = some [deref 0 (member 1 3),
    .call 1 AllocationMir.conditional.path [allocator, .input 2, .result 0, member 1 2],
    .returned unit]

def single (b : Nat) :=
  [number 8 inputPage, owner 9 allocator (.result 8),
   .branch (.input 5) 1, .branch (.result 9) b]

def batch (b : Nat) :=
  [number 23 inputPage, .branch (.input 4) 1, owner 25 allocator (.result 23),
   .branch (.result 25) b]

def singleIndex := Value.op "Cast(PointerCoercion(Unsize, Implicit))"
  [.op "array" [.input 3]]

def except := "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::build_leaf_except_indexes"

def Rebuild :=
  slice deleteOne 8 37 [0] = some [
    number 8 inputPage, owner 9 allocator (.result 8),
    .branch (.input 5) 0, .stopped 37] ∧
  slice deleteMany 23 44 [0] = some [
    number 23 inputPage, .branch (.input 4) 0, .stopped 44] ∧
  slice deleteOne 8 47 [1, 0, 2, 0] = some (single 0 ++ [
    .branch (.tag (member 18 1)) 2,
    .call 38 except [.input 1, .input 6, member 18 0, singleIndex],
    tried 42 38, arm 42 0, .stopped 47]) ∧
  origins deleteOne 8 47 [1, 0, 2, 0] [27] = some [.result 9] ∧
  slice deleteMany 23 57 [1, 0, 2, 0] = some (batch 0 ++ [
    .branch (.tag (member 35 1)) 2,
    .call 45 except [.input 1, .input 20, member 35 0, .input 3],
    tried 50 45, arm 50 0, drop 55 inputPage,
    .call 56 defer.path [.input 1, .result 23], .stopped 57])

def delOne :=
  single 1 ++ [
    .call 12 "core::cmp::PartialEq::eq"
      [member 18 1,
       .name "tree_store::btree_mutator::MutateHelper::<'_, '_, K, V>::delete_leaf_at_position::promoted[0]"],
    .branch (.result 12) 1,
    .call 14 "tree_store::btree_base::LeafAccessor::<'a>::value_range"
      [.input 6, .input 3],
    .call 15 "core::option::Option::<T>::unwrap" [.result 14]]

def span := Value.op "SubWithOverflow" [field 15 1, field 15 0]

def whenDropped := [
  number 24 inputPage, drop 25 inputPage, writable 26 allocator (.result 24),
  tried 27 26, arm 27 0, .check (.field span 1) false, width 33,
  .call 34 removeGuard.path [payload 27, field 15 0, .field span 0, .input 3, .result 33],
  .stopped 35]

-- The caller keeps the mutable page exclusively until the guard goes
-- away. If it needs the key too, the key's bytes are copied first.
def Delete :=
  slice deleteOne 8 35 [1, 1, 1, 0, 0] =
    some (delOne ++ [.branch (.input 4) 0] ++ whenDropped) ∧
  slice deleteOne 8 35 [1, 1, 1, 1, 0] = some (delOne ++ [
    .branch (.input 4) 1,
    .call 17 "tree_store::btree_base::LeafAccessor::<'a>::entry" [.input 6, .input 3],
    .call 18 "core::option::Option::<T>::unwrap" [.result 17],
    .call 19 "tree_store::btree_base::EntryAccessor::<'a>::key" [.result 18],
    .call 20 "alloc::slice::<impl [T]>::to_vec" [.result 19],
    .call 21 "tree_store::btree_base::AccessGuard::<'a, V>::with_owned_value"
      [.result 20]] ++ whenDropped) ∧
  trace removeGuard [] = some [
    .returned (.op "tree_store::btree_base::AccessGuard"
      [.op "tree_store::btree_base::EitherPage::Mutable" [.input 1],
       .input 2, .input 3,
       .op "tree_store::btree_base::OnDrop::RemoveEntry" [.input 4, .input 5],
       .op "core::marker::PhantomData" []])] ∧
  trace guardDrop [1, 1] = some [.branch (.tag (member 1 3)) 1,
    .branch (.tag (member 1 0)) 1,
    mutBytes 4 (.field (member 1 0) 0), width 5,
    openLeaf 6 (.result 4) (.field (member 1 3) 1) (.result 5),
    .call 7 "tree_store::btree_base::LeafMutator::<'b>::remove"
      [.result 6, .field (member 1 3) 0], .returned unit] ∧
  trace guardDrop [0] = some [.branch (.tag (member 1 3)) 0, .returned unit] ∧
  slice deleteMany 23 41 [1, 1, 1, 0] = some (batch 1 ++ [
    .call 27 "core::cmp::PartialEq::eq"
      [member 35 1,
       .name "tree_store::btree_mutator::MutateHelper::<'_, '_, K, V>::delete_leaf_indexes::promoted[0]"],
    .branch (.result 27) 1, drop 29 inputPage, writable 30 allocator (.result 23),
    tried 31 30, arm 31 0, mutBytes 61 (payload 31), width 37, width 38,
    openLeaf 39 (.result 61) (.result 37) (.result 38),
    .call 40 "tree_store::btree_base::LeafMutator::<'b>::remove_indices" [.result 39, .input 3],
    .stopped 41])

def childCheck (b : Nat) :=
  [width 0, .call 1 "tree_store::btree_base::BranchAccessor::<'b, T>::new"
    [inputPage, .result 0], number 2 inputPage,
   .call 3 "tree_store::btree_base::BranchAccessor::<'b, T>::child_page"
     [.result 1, .input 3],
   .call 4 "core::option::Option::<T>::unwrap" [.result 3],
   .call 5 "tree_store::btree_base::BranchAccessor::<'b, T>::child_checksum"
     [.result 1, .input 3],
   .call 6 "core::option::Option::<T>::unwrap" [.result 5],
   .call 7 "core::cmp::PartialEq::eq" [.input 4, .result 4], .branch (.result 7) b]

def changeChild (b : Nat) :=
  [owner 13 allocator (.result 2), .branch (.result 13) b]

def ReplaceChild :=
  slice replaceChild 0 10 [1, 1] = some (childCheck 1 ++ [
    .branch (.op "Eq" [.result 6, deferred]) 1, .stopped 10]) ∧
  slice replaceChild 0 27 [1, 0, 0] = some (childCheck 1 ++
    [.branch (.op "Eq" [.result 6, deferred]) 0] ++ changeChild 0 ++ [.stopped 27]) ∧
  slice replaceChild 0 25 [0, 1, 0] = some (childCheck 0 ++ changeChild 1 ++ [
    drop 15 inputPage, writable 16 allocator (.result 2), tried 17 16, arm 17 0,
    mutBytes 45 (payload 17), openBranch 23 (.result 45),
    redirect 24 (.result 23) (.input 3) (.input 4) deferred, .stopped 25]) ∧
  slice replaceChild 0 36 [0, 0, 0] = some (childCheck 0 ++ changeChild 0 ++ [
    deref 27 (member 1 3),
    .call 28 "tree_store::btree_base::BranchAccessor::<'b, T>::count_children"
      [.result 1], width 29,
    .call 30 "tree_store::btree_base::BranchBuilder::<'a, 'b>::new"
      [allocator, .result 27, .result 28, .result 29],
    .call 31 "tree_store::btree_base::BranchBuilder::<'a, 'b>::push_all"
      [.result 30, .result 1],
    .call 32 "tree_store::btree_base::BranchBuilder::<'a, 'b>::replace_child"
      [.result 30, .input 3, .input 4, deferred],
    .call 33 TxMoveMir.branch.path [.result 30], tried 34 33, arm 34 0, .stopped 36])

def splitLeaf := "tree_store::btree_base::LeafBuilder::<'a, 'b>::build_split"
def splitBranch := "tree_store::btree_base::BranchBuilder::<'a, 'b>::build_split"

def build (b : Nat) :=
  [Event.call 199 "tree_store::btree_base::LeafBuilder::<'a, 'b>::should_split"
    [.input 348], .branch (.result 199) b]

def built := build 0 ++ [
  .call 202 TxMoveMir.leaf.path [.input 348], tried 203 202, arm 203 0,
  number 452 inputPage]

def split := build 1 ++ [
  .call 201 splitLeaf [.input 348], tried 236 201, arm 236 0,
  deref 453 (component 236 1),
  .call 241 "alloc::slice::<impl [T]>::to_vec" [.result 453],
  number 242 inputPage]

def oldValue (i j k p b : Nat) := [
  Event.branch found 1,
  .call i "tree_store::btree_base::LeafAccessor::<'a>::value_range" [.input 13, idx],
  .call j "core::option::Option::<T>::unwrap" [.result i],
  owner k allocator (.result p), .branch (.result k) b]

def saveBuffer (i j k m n p r : Nat) := [
  Event.call i "tree_store::page_store::base::PageImpl::to_arc" [inputPage],
  drop j inputPage, deref k (member 1 3),
  .call m AllocationMir.free.path [allocator, .result p, .result k],
  .call n "tree_store::btree_base::AccessGuard::<'a, V>::with_arc_page"
    [.result i, range r]]

def keepPage (i j p r : Nat) := [
  push i (member 1 2) (.result p),
  .call j "tree_store::btree_base::AccessGuard::<'a, V>::with_page"
    [inputPage, range r]]

def afterOwner (allow own : Bool) : List Event :=
  if !allow then [.branch (.input 5) 0]
  else if !own then [.branch (.input 5) 1, .branch (.result 9) 0]
  else [.branch (.input 5) 1, .branch (.result 9) 1,
    .call 12 "core::cmp::PartialEq::eq"
      [member 18 1,
       .name "tree_store::btree_mutator::MutateHelper::<'_, '_, K, V>::delete_leaf_at_position::promoted[0]"],
    .branch (.result 12) 0]

def rebuildPath : Gates.DeletePlan → List Event
  | .delete => [.branch (.tag (member 18 1)) 0]
  | .merge => [.branch (.tag (member 18 1)) 1,
    .call 39 "tree_store::page_store::base::PageImpl::to_arc" [inputPage]]
  | .rebuild => [.branch (.tag (member 18 1)) 2,
    .call 38 TxMoveMir.buildExcept.path [.input 1, .input 6, member 18 0, singleIndex],
    tried 42 38, arm 42 0]

def withArc := "tree_store::btree_base::AccessGuard::<'a, V>::with_arc_page"
def withPage := "tree_store::btree_base::AccessGuard::<'a, V>::with_page"

def keyGuard (i : Nat) (key : Bool) (b : Body) (v : Value) :=
  Event.call i "core::bool::<impl bool>::then"
    [.lit (Slots.bit key), .op b.path [v, field 48 0]]

def saveOrKeep (own key : Bool) : List Event :=
  if own then [
    number 50 inputPage,
    .call 51 "tree_store::page_store::base::PageImpl::to_arc" [inputPage],
    drop 52 inputPage, deref 53 (member 1 3),
    .call 54 AllocationMir.free.path [allocator, .result 50, .result 53],
    keyGuard 55 key arcKey (.result 51), .call 56 withArc [.result 51, field 48 1]]
  else [keyGuard 58 key pageKey inputPage, number 59 inputPage,
    push 60 (member 1 2) (.result 59), .call 61 withPage [inputPage, field 48 1]]

-- Block 49 must use the answer from block 9, independently of the
-- request for a key guard, the in-place flag and the deletion plan.
def SingleRetirement :=
  slice deleteOne 0 8 [1] = some [memory 0 inputPage, width 1, width 2,
    .call 3 "tree_store::btree_base::LeafAccessor::<'a>::new"
      [.result 0, .result 1, .result 2],
    .call 4 "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" [.result 3],
    .branch (.op "Lt" [.input 3, .result 4]) 1,
    .call 6 "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::plan_leaf_delete"
      [.input 1, .result 3, singleIndex], .stopped 8] ∧
  origins deleteOne 0 8 [1] [1, 2, 3, 4, 5, 6, 18] =
    some [.input 1, .input 2, .input 3, .input 4, .input 5, .result 3, .result 6] ∧
  trace arcKey [] = some [cloned 0 (member 1 0),
    .call 1 withArc [.result 0, member 1 1], .returned (.result 1)] ∧
  trace pageKey [] = some [cloned 0 (member 1 0),
    .call 1 withPage [.result 0, member 1 1], .returned (.result 1)] ∧
  ∀ (allow own key : Bool) (plan : Gates.DeletePlan),
    (allow && own && plan.fit) = false →
    Gates.retirePath allow own key plan = some (
      [number 8 inputPage, owner 9 allocator (.result 8)] ++
      afterOwner allow own ++ rebuildPath plan ++ [
        .call 47 "tree_store::btree_base::LeafAccessor::<'a>::entry_ranges"
          [.input 6, .input 3],
        .call 48 "core::option::Option::<T>::unwrap" [.result 47],
        .branch (.result 9) (Slots.bit own)] ++
      saveOrKeep own key ++ [.stopped 63])

-- When returning a value from a replaced leaf, the private case
-- saves the buffer before recycling the allocation. Keeping an Arc
-- to that buffer confers no ownership of the page number.
def Retirement :=
  slice insert 199 218 [0, 0, 1, 1] = some (built ++ oldValue 209 210 211 452 1 ++
    saveBuffer 213 214 215 216 217 452 210 ++ [.stopped 218]) ∧
  slice insert 199 221 [0, 0, 1, 0] = some (built ++ oldValue 209 210 211 452 0 ++
    keepPage 219 220 452 210 ++ [.stopped 221]) ∧
  slice insert 199 253 [1, 0, 1, 1] = some (split ++ oldValue 244 245 246 242 1 ++
    saveBuffer 248 249 250 251 252 242 245 ++ [.stopped 253]) ∧
  slice insert 199 256 [1, 0, 1, 0] = some (split ++ oldValue 244 245 246 242 0 ++
    keepPage 254 255 242 245 ++ [.stopped 256]) ∧
  slice insert 199 225 [0, 0, 0] = some (built ++ [.branch found 0, drop 223 inputPage,
    .call 224 defer.path [.input 1, .result 452], .stopped 225]) ∧
  slice insert 199 260 [1, 0, 0] = some (split ++ [.branch found 0, drop 258 inputPage,
    .call 259 defer.path [.input 1, .result 242], .stopped 260]) ∧
  SingleRetirement

-- Include failure paths and cleanup blocks when accounting for access
-- to existing allocations. The other destinations come from builders.
def Inventory :=
  sites insert AllocationMir.mutable.path = [64, 329] ∧
  sites insert AllocationMir.allocate.path = [108, 347] ∧
  sites insert AllocationMir.free.path = [216, 251] ∧
  sites insert mutName = [116, 355, 449, 450, 458, 459] ∧
  sites deleteOne AllocationMir.mutable.path = [26] ∧
  sites deleteOne AllocationMir.free.path = [54] ∧
  sites deleteMany AllocationMir.mutable.path = [30] ∧
  sites deleteMany mutName = [61] ∧ sites guardDrop mutName = [4] ∧
  sites replaceChild AllocationMir.mutable.path = [16] ∧
  sites replaceChild mutName = [45] ∧
  slice insert 405 409 [1, 0] = some [.branch (.input 827) 1,
    .call 406 splitBranch [.input 737], tried 407 406, arm 407 0, .stopped 409] ∧
  slice insert 405 422 [0, 0] = some [.branch (.input 827) 0,
    .call 419 TxMoveMir.branch.path [.input 737], tried 420 419, arm 420 0, .stopped 422]

def Law :=
  Space ∧ InPlace ∧ Patch ∧ Parent ∧ Rebuild ∧ Delete ∧ ReplaceChild ∧
  Retirement ∧ Inventory

end MVCC.EditCode

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PlanMir
import FlowSitesSpec

namespace RouteCode
open Trusted.MirAst

-- Bind every event ID to its callee. Check the external marker too.
-- Only the listed interface methods can lack bodies in the capture.
def named (p : Program) (i : Nat) (b : Body) (stub : Bool) (path : String) :=
  p.bodies[i]? = some b ∧ b.isExternal = stub ∧
  b.identity = stringAppend "rust-path-v1::" path

section
open FlowMir TreeFlow

def flow0 : Prop :=
  named program Site.applyDeletion body_0 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::apply_child_deletion_result" ∧
  named program Site.delete body_1 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::delete" ∧
  named program Site.deleteKey body_2 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::delete_key" ∧
  named program Site.deleteEntries body_3 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::delete_leaf_entries" ∧
  named program Site.deleteLeaf body_4 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::delete_leaf_helper" ∧
  named program Site.deleteIndexes body_5 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::delete_leaf_indexes" ∧
  named program Site.finish body_6 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::finish_deletion" ∧
  named program Site.insert body_7 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::insert" ∧
  named program Site.insertBytes body_8 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::insert_bytes" ∧
  named program Site.inPlace body_9 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::insert_inplace"

def flow10 : Prop :=
  named program Site.inPlaceHelper body_10 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::insert_inplace_helper" ∧
  named program Site.pop body_11 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::pop_leaf_entry" ∧
  named program Site.replaceLeaves body_12 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::replace_leaf_children" ∧
  named program Site.splice body_13 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::splice_insert_run" ∧
  named program Site.number body_14 false
    "tree_store::btree_mutator::PageImpl::get_page_number" ∧
  named program Site.keyWidth body_15 false
    "<u64 as tree_store::btree_mutator::Value>::fixed_width" ∧
  named program Site.childCount body_16 true
    "tree_store::btree_mutator::BranchAccessor::<'a>::count_children" ∧
  named program Site.newBranch body_17 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::new" ∧
  named program Site.child body_18 true
    "tree_store::btree_mutator::BranchAccessor::<'a>::child_page" ∧
  named program Site.checksum body_19 true
    "tree_store::btree_mutator::BranchAccessor::<'a>::child_checksum"

def flow20 : Prop :=
  named program Site.pushChild body_20 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::push_child" ∧
  named program Site.pageSize body_21 false
    "tree_store::btree_mutator::PageAllocator::get_page_size" ∧
  named program Site.key body_22 true
    "tree_store::btree_mutator::BranchAccessor::<'a>::key" ∧
  named program Site.valueWidth body_23 false
    "<u32 as tree_store::btree_mutator::Value>::fixed_width" ∧
  named program Site.newLeafView body_24 true
    "tree_store::btree_mutator::LeafAccessor::<'a>::new" ∧
  named program Site.pairCount body_25 false
    "tree_store::btree_mutator::LeafAccessor::<'a>::num_pairs" ∧
  named program Site.removedCount body_26 false
    "tree_store::btree_mutator::DeletedPairs::len" ∧
  named program Site.getPage body_27 true
    "tree_store::btree_mutator::PageAllocator::get_page" ∧
  named program Site.memory body_28 false
    "tree_store::btree_mutator::PageImpl::memory" ∧
  named program Site.isLarge body_29 true
    "tree_store::btree_mutator::is_single_large_value"

def flow30 : Prop :=
  named program Site.newLeaf body_30 true
    "tree_store::btree_mutator::LeafBuilder::<'a, 'b>::new" ∧
  named program Site.buildLeaf body_31 true
    "tree_store::btree_mutator::LeafBuilder::<'a, 'b>::build" ∧
  named program Site.pushAll body_32 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::push_all" ∧
  named program Site.builtNumber body_33 false
    "tree_store::btree_mutator::PageMut::<'_>::get_page_number" ∧
  named program Site.replaceChild body_34 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::replace_child" ∧
  named program Site.exceptOne body_35 true
    "tree_store::btree_mutator::LeafBuilder::<'a, 'b>::push_all_except" ∧
  named program Site.splitLeafTest body_36 true
    "tree_store::btree_mutator::LeafBuilder::<'a, 'b>::should_split" ∧
  named program Site.splitBranchTest body_37 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::should_split" ∧
  named program Site.splitBranch body_38 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::build_split" ∧
  named program Site.buildBranch body_39 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::build"

def flow40 : Prop :=
  named program Site.pathLength body_40 true
    "tree_store::btree_mutator::SavedPath::len" ∧
  named program Site.pathStep body_41 true
    "tree_store::btree_mutator::SavedPath::step" ∧
  named program Site.uncommitted body_42 true
    "tree_store::btree_mutator::PageAllocator::uncommitted" ∧
  named program Site.samePlan body_43 false
    "<tree_store::btree_mutator::LeafDeleteDisposition as core::cmp::PartialEq>::eq" ∧
  named program Site.getMutable body_44 true
    "tree_store::btree_mutator::PageAllocator::get_page_mut" ∧
  named program Site.memoryMut body_45 true
    "tree_store::btree_mutator::PageMut::<'_>::memory_mut" ∧
  named program Site.leafMut body_46 false
    "tree_store::btree_mutator::LeafMutator::<'b>::new" ∧
  named program Site.removeIndices body_47 true
    "tree_store::btree_mutator::LeafMutator::<'b>::remove_indices" ∧
  named program Site.share body_48 false
    "tree_store::btree_mutator::PageImpl::to_arc" ∧
  named program Site.copyIndices body_49 true
    "<[usize] as tree_store::btree_mutator::Owned<usize>>::owned"

def flow50 : Prop :=
  named program Site.newRoot body_50 false
    "tree_store::btree_mutator::BtreeHeader::new" ∧
  named program Site.pushPair body_51 true
    "tree_store::btree_mutator::LeafBuilder::<'a, 'b>::push" ∧
  named program Site.writtenMemory body_52 true
    "tree_store::btree_mutator::PageMut::<'_>::memory" ∧
  named program Site.firstValue body_53 true
    "tree_store::btree_mutator::LeafAccessor::<'a>::offset_of_first_value" ∧
  named program Site.entry body_54 true
    "tree_store::btree_mutator::LeafAccessor::<'a>::entry" ∧
  named program Site.value body_55 false
    "tree_store::btree_mutator::Entry::<'a>::value" ∧
  named program Site.replace body_56 true
    "tree_store::btree_mutator::LeafMutator::<'b>::replace" ∧
  named program Site.branchMut body_57 false
    "tree_store::btree_mutator::BranchMutator::<'b>::new" ∧
  named program Site.writeChild body_58 true
    "tree_store::btree_mutator::BranchMutator::<'b>::write_child_page" ∧
  named program Site.bufferedCount body_59 true
    "tree_store::btree_mutator::OwnedEntryBuffer::num_pairs"

def flow60 : Prop :=
  named program Site.bufferedBytes body_60 true
    "tree_store::btree_mutator::OwnedEntryBuffer::total_bytes" ∧
  named program Site.below body_61 true
    "tree_store::btree_mutator::leaf_below_merge_threshold" ∧
  named program Site.extend body_62 true
    "tree_store::btree_mutator::extend" ∧
  named program Site.ownBytes body_63 true
    "<[u8] as tree_store::btree_mutator::Owned<u8>>::owned" ∧
  named program Site.routes body_64 true
    "tree_store::btree_mutator::routes_le" ∧
  named program Site.ownBound body_65 true
    "tree_store::btree_mutator::owned_bound" ∧
  named program Site.redirect body_66 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::replace_branch_child" ∧
  named program Site.equal body_67 false
    "<tree_store::btree_mutator::PageNumber as core::cmp::PartialEq>::eq" ∧
  named program Site.release body_68 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::conditional_free" ∧
  named program Site.releaseIf body_69 true
    "tree_store::btree_mutator::PageAllocator::conditional_free"

def flow70 : Prop :=
  named program Site.branchView body_70 false
    "tree_store::btree_mutator::BranchAccessor::<'_>::new::<tree_store::btree_mutator::PageImpl>" ∧
  named program Site.readPage body_71 false
    "<tree_store::btree_mutator::PageImpl as tree_store::btree_mutator::Read>::read" ∧
  named program Site.openBranch body_72 true
    "tree_store::btree_mutator::BranchAccessor::<'a>::open" ∧
  named program Site.pushSlice body_73 false
    "tree_store::btree_mutator::BranchBuilder::<'_, '_>::push_key::<&[u8]>" ∧
  named program Site.sliceBytes body_74 false
    "<&[u8] as tree_store::btree_mutator::KeyBytes>::bytes" ∧
  named program Site.addKey body_75 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::add_key" ∧
  named program Site.finalize body_76 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::finalize_branch_builder" ∧
  named program Site.singleChild body_77 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::to_single_child" ∧
  named program Site.branchSize body_78 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::required_bytes" ∧
  named program Site.takeParts body_79 true
    "tree_store::btree_mutator::BranchBuilder::<'a, 'b>::into_parts"

def flow80 : Prop :=
  named program Site.exceptDeleted body_80 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::push_all_except_deleted" ∧
  named program Site.exceptIndexes body_81 true
    "tree_store::btree_mutator::LeafBuilder::<'a, 'b>::push_all_except_indexes" ∧
  named program Site.splitLeaf body_82 false
    "tree_store::btree_mutator::LeafBuilder::<'_, '_>::build_split::<'_, u64>" ∧
  named program Site.divideLeaf body_83 true
    "tree_store::btree_mutator::LeafBuilder::<'a, 'b>::split" ∧
  named program Site.pushOwned body_84 false
    "tree_store::btree_mutator::BranchBuilder::<'_, '_>::push_key::<alloc::vec::Vec<u8>>" ∧
  named program Site.vectorBytes body_85 false
    "<alloc::vec::Vec<u8> as tree_store::btree_mutator::KeyBytes>::bytes" ∧
  named program Site.pushBorrowed body_86 false
    "tree_store::btree_mutator::BranchBuilder::<'_, '_>::push_key::<&alloc::vec::Vec<u8>>" ∧
  named program Site.borrowedBytes body_87 false
    "<&alloc::vec::Vec<u8> as tree_store::btree_mutator::KeyBytes>::bytes" ∧
  named program Site.descendDelete body_88 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::delete_helper" ∧
  named program Site.position body_89 false
    "tree_store::btree_mutator::LeafAccessor::<'_>::position::<u64>"

def flow90 : Prop :=
  named program Site.search body_90 true
    "tree_store::btree_mutator::LeafAccessor::<'a>::search" ∧
  named program Site.removeAt body_91 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::delete_leaf_at_position" ∧
  named program Site.valueRange body_92 true
    "tree_store::btree_mutator::LeafAccessor::<'a>::value_range" ∧
  named program Site.entryKey body_93 false
    "tree_store::btree_mutator::Entry::<'a>::key" ∧
  named program Site.entryRanges body_94 true
    "tree_store::btree_mutator::LeafAccessor::<'a>::entry_ranges" ∧
  named program Site.free body_95 true
    "tree_store::btree_mutator::PageAllocator::free" ∧
  named program Site.clonePage body_96 false
    "tree_store::btree_mutator::PageImpl::clone" ∧
  named program Site.defer body_97 true
    "tree_store::btree_mutator::Freed::push" ∧
  named program Site.window body_98 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::delete_leaf_indexes::{closure#0}" ∧
  named program Site.plan body_99 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::plan_leaf_delete"

def flow100 : Prop :=
  named program Site.retained body_100 true
    "tree_store::btree_mutator::retained_after_removals" ∧
  named program Site.buildExcept body_101 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::build_leaf_except_indexes" ∧
  named program Site.descendInsert body_102 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::insert_helper" ∧
  named program Site.lastEntry body_103 true
    "tree_store::btree_mutator::LeafAccessor::<'a>::last_entry" ∧
  named program Site.canReplace body_104 true
    "tree_store::btree_mutator::LeafMutator::<'b>::sufficient_replace_inplace_space" ∧
  named program Site.canInsert body_105 true
    "tree_store::btree_mutator::LeafMutator::<'b>::sufficient_insert_inplace_space" ∧
  named program Site.insertPair body_106 true
    "tree_store::btree_mutator::LeafMutator::<'b>::insert" ∧
  named program Site.valueOffset body_107 true
    "tree_store::btree_mutator::LeafAccessor::<'a>::offset_of_value" ∧
  named program Site.allocate body_108 true
    "tree_store::btree_mutator::PageAllocator::allocate" ∧
  named program Site.lengths body_109 true
    "tree_store::btree_mutator::LeafAccessor::<'a>::length_of_pairs"

def flow110 : Prop :=
  named program Site.splitRequired body_110 true
    "tree_store::btree_mutator::leaf_split_required" ∧
  named program Site.writableGuard body_111 false
    "tree_store::btree_mutator::AccessGuardMutInPlace::<'_, u32>::new" ∧
  named program Site.writeGuard body_112 true
    "tree_store::btree_mutator::write_guard" ∧
  named program Site.branchWriteView body_113 false
    "tree_store::btree_mutator::BranchAccessor::<'_>::new::<tree_store::btree_mutator::PageMut<'_>>" ∧
  named program Site.readMutable body_114 false
    "<tree_store::btree_mutator::PageMut<'_> as tree_store::btree_mutator::Read>::read" ∧
  named program Site.childForKey body_115 false
    "tree_store::btree_mutator::BranchAccessor::<'_>::child_for_key::<u64>" ∧
  named program Site.choose body_116 true
    "tree_store::btree_mutator::BranchAccessor::<'a>::choose" ∧
  named program Site.replacement body_117 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::build_replacement_leaves" ∧
  named program Site.pack body_118 false
    "tree_store::btree_mutator::pack_leaf_ranges" ∧
  named program Site.entryAt body_119 true
    "tree_store::btree_mutator::OwnedEntryBuffer::entry"

def flow120 : Prop :=
  named program Site.earlier body_120 true
    "tree_store::btree_mutator::earlier" ∧
  named program Site.fill body_121 false
    "tree_store::btree_mutator::fill" ∧
  named program Site.rebuildLevel body_122 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::rebuild_branch_level" ∧
  named program Site.preserved body_123 false
    "tree_store::btree_mutator::preserved" ∧
  named program Site.packNodes body_124 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::build_branch_nodes" ∧
  named program Site.bound body_125 false
    "tree_store::btree_mutator::MutateHelper::<'a, 'b, K, V>::build_branch_nodes::separator" ∧
  named program Site.requiredBranch body_126 true
    "tree_store::btree_mutator::RawBranchBuilder::required_bytes" ∧
  named program Site.deleteBranch body_127 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::delete_branch_helper" ∧
  named program Site.savedKey body_128 false
    "tree_store::btree_mutator::AccessGuard::<'_, u64>::with_owned_value" ∧
  named program Site.ownedGuard body_129 true
    "tree_store::btree_mutator::owned_guard"

def flow130 : Prop :=
  named program Site.removeLater body_130 false
    "tree_store::btree_mutator::AccessGuard::<'_, u32>::remove_on_drop" ∧
  named program Site.deferredRemove body_131 true
    "tree_store::btree_mutator::deferred_remove" ∧
  named program Site.sharedKey body_132 false
    "tree_store::btree_mutator::AccessGuard::<'_, u64>::with_arc_page" ∧
  named program Site.sharedGuard body_133 true
    "tree_store::btree_mutator::shared_guard" ∧
  named program Site.sharedValue body_134 false
    "tree_store::btree_mutator::AccessGuard::<'_, u32>::with_arc_page" ∧
  named program Site.keyGuard body_135 false
    "tree_store::btree_mutator::AccessGuard::<'_, u64>::with_page" ∧
  named program Site.pageGuard body_136 true
    "tree_store::btree_mutator::page_guard" ∧
  named program Site.valueGuard body_137 false
    "tree_store::btree_mutator::AccessGuard::<'_, u32>::with_page" ∧
  named program Site.separator body_138 false
    "tree_store::btree_mutator::branch_separator::<u64>" ∧
  named program Site.separateKey body_139 true
    "tree_store::btree_mutator::separator" ∧
  named program Site.savedValue body_140 false
    "tree_store::btree_mutator::AccessGuard::<'_, u32>::with_owned_value"

end

section
open PlanMir

def plan0 : Prop :=
  named program 0 body_0 false
    "tree_store::btree_mutator::MutateHelper::<'_, '_, u64, u32>::plan_leaf_delete" ∧
  named program 1 body_1 false
    "tree_store::btree_base::retained_after_removals" ∧
  named program 2 body_2 false
    "<u64 as types::Value>::fixed_width" ∧
  named program 3 body_3 false
    "<u32 as types::Value>::fixed_width" ∧
  named program 4 body_4 false
    "tree_store::page_store::page_manager::PageAllocator::get_page_size" ∧
  named program 5 body_5 false
    "tree_store::btree_base::leaf_below_merge_threshold" ∧
  named program 6 body_6 false
    "tree_store::btree_base::LeafAccessor::<'a>::num_pairs" ∧
  named program 7 body_7 false
    "tree_store::btree_base::LeafAccessor::<'a>::length_of_pairs" ∧
  named program 8 body_8 false
    "tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes" ∧
  named program 9 body_9 false
    "tree_store::btree_base::LeafAccessor::<'a>::length_of_values"

def plan10 : Prop :=
  named program 10 body_10 false
    "tree_store::btree_base::LeafAccessor::<'a>::length_of_keys" ∧
  named program 11 body_11 false
    "tree_store::btree_base::LeafAccessor::<'a>::value_end" ∧
  named program 12 body_12 false
    "tree_store::btree_base::LeafAccessor::<'a>::value_start" ∧
  named program 13 body_13 false
    "tree_store::btree_base::LeafAccessor::<'a>::key_end" ∧
  named program 14 body_14 false
    "tree_store::btree_base::LeafAccessor::<'a>::key_start" ∧
  named program 15 body_15 false
    "tree_store::btree_base::LeafAccessor::<'a>::key_section_start"

end

def Law : Prop :=
  FlowMir.program.pointerWidthBits = 64 ∧ PlanMir.program.pointerWidthBits = 64 ∧
  flow0 ∧
  flow10 ∧
  flow20 ∧
  flow30 ∧
  flow40 ∧
  flow50 ∧
  flow60 ∧
  flow70 ∧
  flow80 ∧
  flow90 ∧
  flow100 ∧
  flow110 ∧
  flow120 ∧
  flow130 ∧
  plan0 ∧
  plan10

end RouteCode

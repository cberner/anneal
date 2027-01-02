// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end Profile v2 (`mirProfileVersion = 2`) verification regressions.
//!
//! Exercises real `cargo-anneal verify` with `anneal-rustc-capture` and the
//! pinned Lean toolchain across verbatim `zerocopy` byte-slice operations, raw
//! pointer loads and stores, unaligned array accesses through raw pointers,
//! `-Coverflow-checks=yes` arithmetic, fixed-size arrays and slice/vec
//! indexing, mutable slice patterns and `.rodata` ZST references, structs,
//! enums, traits, `Vec`/`Box` heap allocation contracts, `core` library
//! contracts and scalar trap twins, `--panic abort` semantics, panics that
//! unwind, and fail-closed negative rejections.
//!
//! Implementations live in domain submodules under `tests/profile_v2_e2e/`,
//! sharing harness helpers in `profile_v2_e2e/common.rs`. Thin `#[test]`
//! wrappers stay in this crate root so every test keeps its unprefixed name
//! for `nextest` filters, `--exact` invocations, and CI shard duration-weight
//! digests, with zero `ci/` edits.

#[path = "profile_v2_e2e/alloc_and_heap.rs"]
mod alloc_and_heap;
#[path = "profile_v2_e2e/array_access.rs"]
mod array_access;
#[path = "profile_v2_e2e/arrays_and_indexing.rs"]
mod arrays_and_indexing;
#[path = "profile_v2_e2e/auto_safety.rs"]
mod auto_safety;
#[path = "profile_v2_e2e/btree_set.rs"]
mod btree_set;
#[path = "profile_v2_e2e/byte_order.rs"]
mod byte_order;
#[path = "profile_v2_e2e/common.rs"]
mod common;
#[path = "profile_v2_e2e/core_contracts.rs"]
mod core_contracts;
#[path = "profile_v2_e2e/core_scalar_ops.rs"]
mod core_scalar_ops;
#[path = "profile_v2_e2e/derived_impls.rs"]
mod derived_impls;
#[path = "profile_v2_e2e/ebpf_assert.rs"]
mod ebpf_assert;
#[path = "profile_v2_e2e/enums_and_traits.rs"]
mod enums_and_traits;
#[path = "profile_v2_e2e/equivalence.rs"]
mod equivalence;
#[path = "profile_v2_e2e/library_fixture.rs"]
mod library_fixture;
#[path = "profile_v2_e2e/mut_slices_and_rodata.rs"]
mod mut_slices_and_rodata;
#[path = "profile_v2_e2e/narrow_targets.rs"]
mod narrow_targets;
#[path = "profile_v2_e2e/neon_targets.rs"]
mod neon_targets;
#[path = "profile_v2_e2e/option_ops.rs"]
mod option_ops;
#[path = "profile_v2_e2e/overflow.rs"]
mod overflow;
#[path = "profile_v2_e2e/panic_abort.rs"]
mod panic_abort;
#[path = "profile_v2_e2e/raw_ptr.rs"]
mod raw_ptr;
#[path = "profile_v2_e2e/redb.rs"]
mod redb;
#[path = "profile_v2_e2e/stored_refs.rs"]
mod stored_refs;
#[path = "profile_v2_e2e/str_from_bytes.rs"]
mod str_from_bytes;
#[path = "profile_v2_e2e/structs_and_aggregates.rs"]
mod structs_and_aggregates;
#[path = "profile_v2_e2e/unwind.rs"]
mod unwind;
#[path = "profile_v2_e2e/table_lookups.rs"]
mod table_lookups;
#[path = "profile_v2_e2e/vec_ops.rs"]
mod vec_ops;
#[path = "profile_v2_e2e/zerocopy.rs"]
mod zerocopy;

#[test]
fn verifies_profile_v2_vec_and_box_contracts_and_rejects_missing_cap_bound() {
    alloc_and_heap::verifies_profile_v2_vec_and_box_contracts_and_rejects_missing_cap_bound();
}

#[test]
fn verifies_profile_v2_vec_drop_glue_and_rejects_live_buffer() {
    alloc_and_heap::verifies_profile_v2_vec_drop_glue_and_rejects_live_buffer();
}

#[test]
fn verifies_profile_v2_heap_field_structs_and_rejects_wrong_len() {
    alloc_and_heap::verifies_profile_v2_heap_field_structs_and_rejects_wrong_len();
}

#[test]
fn verifies_profile_v2_vec_of_padded_enum_deref_and_rejects_wrong_len() {
    alloc_and_heap::verifies_profile_v2_vec_of_padded_enum_deref_and_rejects_wrong_len();
}

#[test]
fn verifies_profile_v2_box_clone_and_rejects_wrong_bytes() {
    alloc_and_heap::verifies_profile_v2_box_clone_and_rejects_wrong_bytes();
}

#[test]
fn verifies_vec_operations_and_rejects_a_changed_body() {
    vec_ops::verifies_vec_operations_and_rejects_a_changed_body();
}

#[test]
fn verifies_option_operations_and_rejects_a_changed_body() {
    option_ops::verifies_option_operations_and_rejects_a_changed_body();
}

#[test]
fn verifies_btree_set_and_discloses_its_model() {
    btree_set::verifies_btree_set_and_discloses_its_model();
}

#[test]
fn checks_window_cursor_after_short_circuit() {
    redb::checks_window_cursor_after_short_circuit();
}

#[test]
fn verifies_profile_v2_arrays() {
    arrays_and_indexing::verifies_profile_v2_arrays();
}

#[test]
fn rejects_profile_v2_arrays_wrong_le_order() {
    arrays_and_indexing::rejects_profile_v2_arrays_wrong_le_order();
}

#[test]
fn rejects_profile_v2_arrays_wrong_repeat_len() {
    arrays_and_indexing::rejects_profile_v2_arrays_wrong_repeat_len();
}

#[test]
fn rejects_profile_v2_arrays_wrong_tag_eq() {
    arrays_and_indexing::rejects_profile_v2_arrays_wrong_tag_eq();
}

#[test]
fn rejects_profile_v2_arrays_wrong_rodata_pattern() {
    arrays_and_indexing::rejects_profile_v2_arrays_wrong_rodata_pattern();
}

#[test]
fn verifies_array_index_range_and_range_from_twins() {
    arrays_and_indexing::verifies_array_index_range_and_range_from_twins();
}

#[test]
fn verifies_slice_and_vec_index_panic_twins() {
    arrays_and_indexing::verifies_slice_and_vec_index_panic_twins();
}

#[test]
fn verifies_profile_v2_slice_struct_copy_and_rejects_wrong_oob() {
    arrays_and_indexing::verifies_profile_v2_slice_struct_copy_and_rejects_wrong_oob();
}

#[test]
fn verifies_table_lookups_and_rejects_a_larger_entry() {
    table_lookups::verifies_table_lookups_and_rejects_a_larger_entry();
}

#[test]
fn verifies_profile_v2_safe_code_without_user_input() {
    auto_safety::verifies_safe_code_without_user_input();
}

#[test]
fn rejects_profile_v2_unchecked_index_without_user_input() {
    auto_safety::rejects_an_unchecked_index();
}

#[test]
fn fails_an_automatic_profile_v2_proof_at_the_memory_limit() {
    auto_safety::fails_at_the_memory_limit();
}

#[test]
fn refuses_automatic_profile_v2_proofs_for_other_layouts() {
    auto_safety::refuses_other_layouts();
}

#[test]
fn verifies_profile_v2_optimized_functions_without_user_input() {
    equivalence::verifies_optimized_functions_without_user_input();
}

#[cfg(unix)]
#[test]
fn expect_proof_failed_rejects_resource_limit_reasons() {
    common::expect_proof_failed_rejects_resource_limit_reasons();
}

#[test]
fn verifies_core_contracts_and_rejects_missing_preconditions() {
    core_contracts::verifies_core_contracts_and_rejects_missing_preconditions();
}

#[test]
fn verifies_symbolic_calls() {
    core_contracts::verifies_symbolic_calls();
}

#[test]
fn verifies_leaf_occupancy() {
    core_contracts::verifies_leaf_occupancy();
}

#[test]
fn verifies_page_readers() {
    core_contracts::check_page_readers(None);
}

#[test]
fn rejects_shifted_leaf_header() {
    core_contracts::check_page_readers(Some(("page[2..4]", "page[1..3]")));
}

#[test]
fn rejects_wrong_cached_leaf_header_count() {
    core_contracts::check_page_readers(Some(("self.num_pairs\n", "self.page.len()\n")));
}

#[test]
fn rejects_leaf_header_with_omitted_value_offsets() {
    core_contracts::check_page_readers(Some((
        "if self.fixed_value_size.is_none()",
        "if self.fixed_key_size.is_none()",
    )));
}

#[test]
fn rejects_swapped_leaf_entry_slices() {
    core_contracts::check_page_readers(Some((
        "EntryAccessor::new(key, value)",
        "EntryAccessor::new(value, key)",
    )));
}

#[test]
fn rejects_omitted_last_branch_child() {
    core_contracts::check_page_readers(Some(("self.num_keys() + 1", "self.num_keys()")));
}

#[test]
fn verifies_leaf_edits() {
    core_contracts::check_leaf_edits(None);
}

#[test]
fn rejects_leaf_edits_ignored_patch_index() {
    core_contracts::check_leaf_edits(Some((
        "mutator.replace(i, value)",
        "mutator.replace(0, value)",
    )));
}

#[test]
fn rejects_leaf_edits_repeated_key_update() {
    core_contracts::check_leaf_edits(Some((
        "self.update_key_end(j, key_delta)",
        "self.update_key_end(i, key_delta)",
    )));
}

#[test]
fn rejects_leaf_edits_strict_insert_capacity() {
    core_contracts::check_leaf_edits(Some((
        "required_delta <= remaining",
        "required_delta < remaining",
    )));
}

#[test]
fn rejects_leaf_edits_strict_replace_capacity() {
    core_contracts::check_leaf_edits(Some((
        "required_delta <= isize::try_from(remaining).unwrap()",
        "required_delta < isize::try_from(remaining).unwrap()",
    )));
}

#[test]
fn rejects_leaf_edits_double_increment() {
    core_contracts::check_leaf_edits(Some((
        "let new_num_pairs = num_pairs + 1;",
        "let new_num_pairs = num_pairs + 2;",
    )));
}

#[test]
fn rejects_leaf_edits_wrong_move_source() {
    core_contracts::check_leaf_edits(Some((
        "copy_within(shift_value_start..last_value_end, dest)",
        "copy_within(last_value_end..last_value_end, dest)",
    )));
}

#[test]
fn rejects_leaf_edits_shifted_key_slot() {
    core_contracts::check_leaf_edits(Some((
        "let offset = 4 + size_of::<u32>() * i;",
        "let offset = 8 + size_of::<u32>() * i;",
    )));
}

#[test]
fn rejects_leaf_edits_wrong_value_table() {
    core_contracts::check_leaf_edits(Some((
        "offset += size_of::<u32>() * num_pairs;",
        "offset += size_of::<u32>() * i;",
    )));
}

#[test]
fn verifies_leaf_removals() {
    core_contracts::check_leaf_removals(None);
}

#[test]
fn rejects_leaf_removals_collecting_value_spans_as_keys() {
    core_contracts::check_leaf_removals(Some((
        "key_ranges.push(key)",
        "key_ranges.push(value.clone())",
    )));
}

#[test]
fn rejects_leaf_removals_skipping_survivors() {
    core_contracts::check_leaf_removals(Some((
        "removed_ranges.indices[removed] == i",
        "removed_ranges.indices[removed] != i",
    )));
}

#[test]
fn rejects_leaf_removals_copying_deleted_value() {
    core_contracts::check_leaf_removals(Some((
        "let start = value_end;",
        "let start = value_start;",
    )));
}

#[test]
fn rejects_leaf_removals_increasing_count() {
    core_contracts::check_leaf_removals(Some((
        "removed_ranges.num_pairs - indices.len()",
        "removed_ranges.num_pairs + indices.len()",
    )));
}

#[test]
fn rejects_leaf_removals_resuming_inside_hole() {
    core_contracts::check_leaf_removals(Some(("*source = hole.end;", "*source = hole.start;")));
}

#[test]
fn rejects_leaf_removals_wrong_tail_length() {
    core_contracts::check_leaf_removals(Some(("*dest += end - *source;", "*dest += end - *dest;")));
}

#[test]
fn rejects_page_sequence_misplaced_right_key() {
    core_contracts::check_page_sequence(Some(("i - division - 1,", "i - division,")));
}

#[test]
fn rejects_page_sequence_recounting_values_as_keys() {
    core_contracts::check_page_sequence(Some((
        "first_split_key_bytes += self.pairs[i].0.len();",
        "first_split_key_bytes += self.pairs[i].1.len();",
    )));
}

#[test]
fn verifies_mutation_routes() {
    core_contracts::check_mutation_routes(None);
}

#[test]
fn rejects_mutation_routes_recounting_keys_as_values() {
    core_contracts::check_mutation_routes(Some((
        "self.total_value_bytes += value.len();",
        "self.total_value_bytes += key.len();",
    )));
}

#[test]
fn rejects_mutation_routes_skipping_the_wrong_rows() {
    core_contracts::check_mutation_routes(Some((
        "except[next_except] == i",
        "except[next_except] != i",
    )));
}

#[test]
fn rejects_mutation_routes_copying_one_key_per_child() {
    core_contracts::check_mutation_routes(Some((
        "for i in 0..(accessor.count_children() - 1)",
        "for i in 0..accessor.count_children()",
    )));
}

#[test]
fn rejects_mutation_routes_merging_at_threshold() {
    core_contracts::check_mutation_routes(Some((
        "required < page_size / 3",
        "required <= page_size / 3",
    )));
}

#[test]
fn rejects_mutation_routes_wrong_deferred_span() {
    core_contracts::check_mutation_routes(Some(("end - start,", "end,")));
}

#[test]
fn rejects_mutation_routes_redirecting_first_child() {
    core_contracts::check_mutation_routes(Some((
        "builder.replace_child(child_index, new_child, DEFERRED);",
        "builder.replace_child(0, new_child, DEFERRED);",
    )));
}

#[test]
fn rejects_mutation_routes_resetting_root_length() {
    core_contracts::check_mutation_routes(Some((
        "BtreeHeader::new(remaining_child, checksum, new_length)",
        "BtreeHeader::new(remaining_child, checksum, 0)",
    )));
}

#[test]
fn rejects_mutation_routes_releasing_first_leaf_repeatedly() {
    core_contracts::check_mutation_routes(Some(("removed_leaf_pages[i]", "removed_leaf_pages[0]")));
}

#[test]
fn rejects_mutation_routes_freeing_an_unreplaced_parent() {
    core_contracts::check_mutation_routes(Some(("if replaced_page {", "if !replaced_page {")));
}

#[test]
fn rejects_page_sequence_truncating_branch_ends() {
    core_contracts::check_page_sequence(Some((
        "u32::try_from(data_offset + key.len()).unwrap()",
        "((data_offset + key.len()) as u32)",
    )));
}

#[test]
fn rejects_page_sequence_splitting_a_single_row() {
    core_contracts::check_page_sequence(Some(("&& num_pairs > 1", "&& num_pairs > 0")));
}

#[test]
fn rejects_page_sequence_splitting_at_the_maximum_key_count() {
    core_contracts::check_page_sequence(Some((
        "self.keys.len() > usize::from(u16::MAX)",
        "self.keys.len() >= usize::from(u16::MAX)",
    )));
}

#[test]
fn verifies_page_sequence() {
    core_contracts::check_page_sequence(None);
}

#[test]
fn rejects_page_sequence_shifted_checksum() {
    core_contracts::check_page_sequence(Some((
        "let offset = 8 + size_of::<Checksum>() * n;",
        "let offset = 9 + size_of::<Checksum>() * n;",
    )));
}

#[test]
fn verifies_raw_leaf_builder() {
    core_contracts::check_raw_leaf_builder(None);
}

#[test]
fn rejects_shifted_raw_leaf_builder() {
    core_contracts::check_raw_leaf_builder(Some(("page[2..4]", "page[1..3]")));
}

#[test]
fn rejects_skipped_raw_leaf_builder_slot() {
    core_contracts::check_raw_leaf_builder(Some((
        "self.pairs_written += 1",
        "self.pairs_written += 2",
    )));
}

#[test]
fn rejects_raw_leaf_builder_inverted_final_count() {
    core_contracts::check_raw_leaf_builder(Some((
        "assert_eq!(self.pairs_written, self.num_pairs)",
        "assert_ne!(self.pairs_written, self.num_pairs)",
    )));
}

#[test]
fn verifies_raw_branch_builder() {
    core_contracts::check_raw_branch_builder(None);
}

#[test]
fn rejects_stricter_raw_branch_builder() {
    core_contracts::check_raw_branch_builder(Some(("num_keys > 0", "num_keys > 1")));
}

#[test]
fn rejects_skipped_raw_branch_builder_key() {
    core_contracts::check_raw_branch_builder(Some((
        "self.keys_written += 1",
        "self.keys_written += 2",
    )));
}

#[test]
fn rejects_raw_branch_builder_wrong_child() {
    core_contracts::check_raw_branch_builder(Some((
        "PageNumber::serialized_size() * i",
        "PageNumber::serialized_size() * (i + 1)",
    )));
}

#[test]
fn verifies_branch_layout() {
    core_contracts::check_branch_layout(None);
}

#[test]
fn rejects_short_branch_layout_offsets() {
    core_contracts::check_branch_layout(Some(("size_of::<u32>()", "size_of::<u16>()")));
}

#[test]
fn rejects_branch_layout_misplaced_region() {
    core_contracts::check_branch_layout(Some((
        "u64::from(self.region)) << 20",
        "u64::from(self.region)) << 21",
    )));
}

#[test]
fn rejects_branch_layout_wrong_index_mask() {
    core_contracts::check_branch_layout(Some(("0x000F_FFFF >> order", "0x0007_FFFF >> order")));
}

#[test]
fn rejects_branch_layout_wrong_lower_bound() {
    core_contracts::check_branch_layout(Some((
        "Bound::Included(k) => Self::Before(k)",
        "Bound::Included(k) => Self::After(k)",
    )));
}

#[test]
fn rejects_branch_layout_wrong_upper_bound() {
    core_contracts::check_branch_layout(Some((
        "Bound::Excluded(k) => Self::Before(k)",
        "Bound::Excluded(k) => Self::After(k)",
    )));
}

#[test]
fn rejects_branch_layout_right_separator() {
    core_contracts::check_branch_layout(Some((
        "return Cow::Borrowed(a)",
        "return Cow::Borrowed(b)",
    )));
}

#[test]
fn rejects_branch_layout_big_endian_key() {
    core_contracts::check_branch_layout(Some((
        "u64::from_le_bytes(data.try_into().unwrap())",
        "u64::from_be_bytes(data.try_into().unwrap())",
    )));
}

#[test]
fn rejects_branch_layout_reversed_key_order() {
    core_contracts::check_branch_layout(Some((
        "Self::from_bytes(a).cmp(&Self::from_bytes(b))",
        "Self::from_bytes(b).cmp(&Self::from_bytes(a))",
    )));
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_leaf_occupancy() {
    redb::verifies_pinned_redb_leaf_occupancy();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_header() {
    redb::verifies_pinned_redb_header();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_mutator() {
    redb::verifies_pinned_redb_mutator();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn captures_pinned_redb_mutator() {
    redb::captures_pinned_redb_mutator();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn captures_pinned_redb_page_builders() {
    redb::captures_pinned_redb_page_builders();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_byte_separator() {
    redb::checks_pinned_redb_byte_separator();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_builder_leases() {
    redb::checks_pinned_redb_builder_leases();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_builder_splits() {
    redb::checks_pinned_redb_builder_splits();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_entry_ring() {
    redb::checks_pinned_redb_entry_ring();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_transaction_loans() {
    redb::checks_pinned_redb_transaction_loans();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_builder_sizes() {
    redb::checks_pinned_redb_builder_sizes();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_child_updates() {
    redb::checks_pinned_redb_child_updates();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn captures_pinned_redb_retained_bytes() {
    redb::captures_pinned_redb_retained_bytes();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_leaf_planner() {
    redb::checks_pinned_redb_leaf_planner();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_insertion_space() {
    redb::checks_pinned_redb_insertion_space();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_deleted_pairs() {
    redb::verifies_pinned_redb_deleted_pairs();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_branch_occupancy() {
    redb::verifies_pinned_redb_branch_occupancy();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_cursor_bounds() {
    redb::verifies_pinned_redb_cursor_bounds();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_key() {
    redb::verifies_pinned_redb_key();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_slice() {
    redb::verifies_pinned_redb_slice();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn captures_pinned_redb_leaf_accessors() {
    redb::captures_pinned_redb_leaf_accessors();
}

#[test]
fn verifies_delete_plan_and_rejects_skipping_delete() {
    redb::verifies_delete_plan_and_rejects_skipping_delete();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn matches_pinned_redb_delete_plan_source() {
    redb::matches_pinned_redb_delete_plan_source();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_page_number() {
    redb::verifies_pinned_redb_page_number();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn captures_pinned_redb_branch_accessors() {
    redb::captures_pinned_redb_branch_accessors();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_entry_queries() {
    redb::checks_pinned_redb_entry_queries();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_leaf_search() {
    redb::checks_pinned_redb_leaf_search();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn checks_pinned_redb_leaf_count() {
    redb::checks_pinned_redb_leaf_count();
}

#[test]
fn verifies_leaf_new_and_rejects_wrong_count() {
    redb::verifies_leaf_new_and_rejects_wrong_count();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_leaf_new() {
    redb::verifies_pinned_redb_leaf_new();
}

#[test]
fn verifies_slice_compare_and_rejects_reversed_order() {
    redb::verifies_slice_compare_and_rejects_reversed_order();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_compare() {
    redb::verifies_pinned_redb_compare();
}

#[test]
fn verifies_profile_v2_sysroot_arith() {
    core_contracts::verifies_profile_v2_sysroot_arith();
}

#[test]
fn verifies_core_scalar_ops_and_trap_twins() {
    core_scalar_ops::verifies_core_scalar_ops_and_trap_twins();
}

#[test]
fn verifies_ebpf_assert_aborts_under_panic_abort_and_const_div_stays_v1() {
    ebpf_assert::verifies_ebpf_assert_aborts_under_panic_abort_and_const_div_stays_v1();
}

#[test]
fn verifies_sharded_call_ne_binds_partial_eq_eq() {
    enums_and_traits::verifies_sharded_call_ne_binds_partial_eq_eq();
}

#[test]
fn verifies_profile_v2_default_partial_eq_and_ordering() {
    enums_and_traits::verifies_profile_v2_default_partial_eq_and_ordering();
}

#[test]
fn verifies_profile_v2_payload_enum_and_rejects_wrong_variant() {
    enums_and_traits::verifies_profile_v2_payload_enum_and_rejects_wrong_variant();
}

#[test]
fn verifies_profile_v2_question_mark_and_rejects_wrong_break() {
    enums_and_traits::verifies_profile_v2_question_mark_and_rejects_wrong_break();
}

#[test]
fn verifies_profile_v2_reference_partial_eq_and_rejects_negation() {
    enums_and_traits::verifies_profile_v2_reference_partial_eq_and_rejects_negation();
}

#[test]
fn verifies_profile_v2_fieldless_enum_and_rejects_wrong_variant() {
    enums_and_traits::verifies_profile_v2_fieldless_enum_and_rejects_wrong_variant();
}

#[test]
fn verifies_profile_v2_moved_enum_discr_and_rejects_wrong_return() {
    enums_and_traits::verifies_profile_v2_moved_enum_discr_and_rejects_wrong_return();
}

#[test]
fn verifies_derived_impls_and_names_the_rest() {
    derived_impls::verifies_derived_impls_and_names_the_rest();
}

#[test]
fn verifies_safe_mut_slice_pattern_via_fake_ptr_metadata() {
    mut_slices_and_rodata::verifies_safe_mut_slice_pattern_via_fake_ptr_metadata();
}

#[test]
fn verifies_split_at_mut_abort_and_disjoint() {
    mut_slices_and_rodata::verifies_split_at_mut_abort_and_disjoint();
}

#[test]
fn verifies_zero_sized_mut_refs_to_rodata_and_rejects_nonzero_readonly_mut_refs() {
    mut_slices_and_rodata::verifies_zero_sized_mut_refs_to_rodata_and_rejects_nonzero_readonly_mut_refs();
}

#[test]
fn verifies_overflow_checked_guarded_add_under_panic_abort() {
    overflow::verifies_overflow_checked_guarded_add_under_panic_abort();
}

#[test]
fn verifies_overflow_checked_guarded_add_under_panic_unwind() {
    overflow::verifies_overflow_checked_guarded_add_under_panic_unwind();
}

#[test]
fn verifies_wrapping_add_without_overflow_checks() {
    overflow::verifies_wrapping_add_without_overflow_checks();
}

#[test]
fn rejects_wrapping_add_proof_with_overflow_checks() {
    overflow::rejects_wrapping_add_proof_with_overflow_checks();
}

#[test]
fn verifies_panic_abort_div_ceil_and_rejects_panic_unwind() {
    panic_abort::verifies_panic_abort_div_ceil_and_rejects_panic_unwind();
}

#[test]
fn verifies_raw_pointer_load_and_store() {
    raw_ptr::verifies_raw_pointer_load_and_store();
}

#[test]
fn rejects_raw_pointer_load_missing_alignment() {
    raw_ptr::rejects_raw_pointer_load_missing_alignment();
}

#[test]
fn rejects_raw_pointer_load_allowing_null() {
    raw_ptr::rejects_raw_pointer_load_allowing_null();
}

#[test]
fn rejects_raw_pointer_store_without_mutability() {
    raw_ptr::rejects_raw_pointer_store_without_mutability();
}

#[test]
fn refuses_slice_from_raw_parts_mixing_refs_and_raw_ptrs() {
    raw_ptr::refuses_slice_from_raw_parts_mixing_refs_and_raw_ptrs();
}

#[test]
fn refuses_dangling_stack_ref_mixing_refs_and_raw_ptrs() {
    raw_ptr::refuses_dangling_stack_ref_mixing_refs_and_raw_ptrs();
}

#[test]
fn refuses_const_to_mut_raw_ptr_cast() {
    raw_ptr::refuses_const_to_mut_raw_ptr_cast();
}

#[test]
fn verifies_unaligned_array_loads_and_stores() {
    array_access::verifies_unaligned_array_loads_and_stores();
}

#[test]
fn rejects_big_endian_array_load() {
    array_access::rejects_big_endian_array_load();
}

#[test]
fn refuses_access_longer_than_the_array() {
    array_access::refuses_access_longer_than_the_array();
}

#[test]
fn verifies_neon_array_loads_and_stores() {
    array_access::verifies_neon_array_loads_and_stores();
}

#[test]
fn rejects_swapped_neon_lanes() {
    array_access::rejects_swapped_neon_lanes();
}

#[test]
fn refuses_neon_access_longer_than_the_array() {
    array_access::refuses_neon_access_longer_than_the_array();
}

#[test]
fn verifies_neon_array_accesses_for_android() {
    neon_targets::verifies_neon_array_accesses_for_android();
}

#[test]
fn verifies_neon_array_accesses_for_apple() {
    neon_targets::verifies_neon_array_accesses_for_apple();
}

#[test]
fn verifies_neon_array_accesses_for_windows() {
    neon_targets::verifies_neon_array_accesses_for_windows();
}

#[test]
fn verifies_bundled_profile_v2_example() {
    raw_ptr::verifies_bundled_profile_v2_example();
}

#[test]
fn verifies_profile_v2_structs_index_and_calls() {
    structs_and_aggregates::verifies_profile_v2_structs_index_and_calls();
}

#[test]
fn rejects_profile_v2_structs_declaration_order_offset() {
    structs_and_aggregates::rejects_profile_v2_structs_declaration_order_offset();
}

#[test]
fn rejects_profile_v2_structs_inverted_ne() {
    structs_and_aggregates::rejects_profile_v2_structs_inverted_ne();
}

#[test]
fn refuses_profile_v2_structs_custom_drop_and_generic() {
    structs_and_aggregates::refuses_profile_v2_structs_custom_drop_and_generic();
}

#[test]
fn verifies_profile_v2_no_drop_glue_drop() {
    structs_and_aggregates::verifies_profile_v2_no_drop_glue_drop();
}

#[test]
fn verifies_profile_v2_unit_aggregate() {
    structs_and_aggregates::verifies_profile_v2_unit_aggregate();
}

#[test]
fn verifies_profile_v2_unit_aggregate_for_aarch64() {
    structs_and_aggregates::verifies_profile_v2_unit_aggregate_for_aarch64();
}

#[test]
fn verifies_profile_v2_crate_for_armv7_and_rejects_64_bit_value() {
    narrow_targets::verifies_profile_v2_crate_for_armv7_and_rejects_64_bit_value();
}

#[test]
fn verifies_profile_v2_recursive_memory_id_and_rejects_wrong_field() {
    structs_and_aggregates::verifies_profile_v2_recursive_memory_id_and_rejects_wrong_field();
}

#[test]
fn verifies_profile_v2_recursive_struct_aggregate_and_rejects_wrong_field() {
    structs_and_aggregates::verifies_profile_v2_recursive_struct_aggregate_and_rejects_wrong_field(
    );
}

#[test]
fn verifies_stored_reference_and_rejects_proof_without_exit_part() {
    stored_refs::verifies_stored_reference_and_rejects_proof_without_exit_part();
}

#[test]
fn verifies_profile_v2_crate_for_aarch64_be_and_rejects_default_machine() {
    byte_order::verifies_profile_v2_crate_for_aarch64_be_and_rejects_default_machine();
}

#[test]
fn rejects_profile_v2_specification_of_the_other_byte_order() {
    byte_order::rejects_profile_v2_specification_of_the_other_byte_order();
}

#[test]
fn verifies_profile_v2_crate_for_s390x_and_rejects_default_machine() {
    byte_order::verifies_profile_v2_crate_for_s390x_and_rejects_default_machine();
}

#[test]
fn verifies_profile_v2_str_from_checked_bytes() {
    str_from_bytes::verifies_profile_v2_str_from_checked_bytes();
}

#[test]
fn rejects_profile_v2_str_from_other_bytes() {
    str_from_bytes::rejects_profile_v2_str_from_other_bytes();
}

#[test]
fn verifies_functions_that_return_or_unwind() {
    unwind::verifies_functions_that_return_or_unwind();
}

#[test]
fn rejects_unsafe_call_without_its_assertion() {
    unwind::rejects_unsafe_call_without_its_assertion();
}

#[test]
fn verifies_verbatim_zerocopy_split_at_unchecked() {
    zerocopy::verifies_verbatim_zerocopy_split_at_unchecked();
}

#[test]
fn rejects_verbatim_zerocopy_split_at_unchecked_missing_bounds() {
    zerocopy::rejects_verbatim_zerocopy_split_at_unchecked_missing_bounds();
}

#[test]
fn refuses_verbatim_zerocopy_split_at_unchecked_mut_slice() {
    zerocopy::refuses_verbatim_zerocopy_split_at_unchecked_mut_slice();
}

#[test]
fn verifies_verbatim_zerocopy_into_byte_slice_via_v2_symexec() {
    zerocopy::verifies_verbatim_zerocopy_into_byte_slice_via_v2_symexec();
}

#[test]
fn rejects_verbatim_zerocopy_into_byte_slice_wrong_return_via_v2_symexec() {
    zerocopy::rejects_verbatim_zerocopy_into_byte_slice_wrong_return_via_v2_symexec();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_point() {
    redb::ordered::point();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_update() {
    redb::ordered::update();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_range() {
    redb::ordered::range();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn verifies_pinned_redb_relocate() {
    redb::ordered::relocate();
}

#[test]
#[ignore = "set ANNEAL_TEST_REDB to a checkout of cberner/redb at c64caaa"]
fn captures_pinned_redb_ordered() {
    redb::ordered::ordered();
}

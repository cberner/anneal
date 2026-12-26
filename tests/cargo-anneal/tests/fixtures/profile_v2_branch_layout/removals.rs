// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// To repeat this check on the original crate, set F to the absolute
// directory containing this file. In cberner/redb at
// 9203dbccaaf0021baab2898820f32888c4120197, run the following Bash commands
// with this revision of Anneal, nightly-2026-05-31 and Lean 4.35.0 on PATH.
// Use x86_64-unknown-linux-gnu with debug assertions and std disabled.
//
// set -eo pipefail
// sysroot=$(rustc --print sysroot)
// export LD_LIBRARY_PATH="$sysroot/lib:${LD_LIBRARY_PATH:-}"
// out=$(mktemp -d)
// find src -name '*.rs' | LC_ALL=C sort >"$out/files"
// files=()
// while read -r f; do files+=(--source-file "$f"); done <"$out/files"
//
// leaf="tree_store::btree_base::LeafAccessor::<'a>"
// mut="tree_store::btree_base::LeafMutator::<'b>"
// capture=(anneal-rustc-capture capture --sysroot "$sysroot"
//   --crate-root src/lib.rs "${files[@]}" --crate-name redb
//   --edition 2024 --panic abort --overflow-checks
//   --target x86_64-unknown-linux-gnu --experimental-tree-borrows)
// "${capture[@]}" --select "$leaf::new" --select "$leaf::num_pairs" \
//   --select "$leaf::key_end" --select "$leaf::value_end" \
//   --select "$leaf::entry_ranges" --select "$leaf::entry" \
//   --select "$leaf::value_range" --out-dir "$out/readers" \
//   >"$out/readers.json"
//
// "${capture[@]}" --select "$mut::insert" --select "$mut::replace" \
//   --out-dir "$out/edits" >"$out/edits.json"
// "${capture[@]}" --select "$mut::remove" --select "$mut::remove_indices" \
//   --out-dir "$out/deletion" >"$out/deletion.json"
//
// proof=()
// for m in ReadMir EditMir EraseMir; do
//   case $m in
//     ReadMir) dir=readers ;;
//     EditMir) dir=edits ;;
//     EraseMir) dir=deletion ;;
//   esac
//   sed -e "s/^namespace Captured$/namespace $m/" \
//     -e "s/^end Captured$/end $m/" \
//     -e 's/_root_\.Char\.ofNat/Char.ofNat/g' \
//     -e 's/_root_\.List\>/List/g' \
//     -e 's/_root_\.String\.ofList/String.ofList/g' \
//     "$out/$dir/Captured.lean" >"$out/$m.lean"
//   proof+=(--spec-file "$m=$out/$m.lean")
// done
// for m in Spec FieldsSpec PageInputSpec CountSpec ReaderSpec \
//     LeafHeaderSpec LeafBuildSpec LeafInputSpec EditInputSpec \
//     LeafEditSpec EditExecSpec EditTailSpec LeafEraseSpec \
//     RemoveTailSpec BulkTailSpec EraseCalcSpec BulkInputSpec \
//     CompactSpec EraseTraceSpec DispatchDataSpec DispatchBlockSpec \
//     DispatchSpec EraseRouteSpec BulkRouteSpec BulkMovesSpec \
//     BulkScanSpec RemovalsSpec InsertTailSpec; do
//   proof+=(--spec-file "$m=$F/$m.lean")
// done
// for m in HeaderSlice HeaderRun PageInputProofs Tree Decode \
//     FieldBounds SharedTypes ReadTypes SharedTree SharedHeap \
//     SharedRange SharedNodes SharedBorrow SharedSegment SharedRelease \
//     SharedRules CountRoots SharedRoots CountLoad CountSteps TbTrace \
//     CountRun CountReceiver WidthRead TbSteps SharedArith SharedOption \
//     SharedUse SharedFrame ReadRecord SharedCall SharedReturn \
//     SharedMethod SharedFinish SharedSeed SharedEntry SharedSubslice \
//     SharedGet KeySection ReaderCall ReaderBounds WidthEffects \
//     ReaderWidth KeyCheck SharedData SharedTry SharedWord ReaderSlices \
//     KeyTable ValueCheck ValueTable SharedArray ReaderArray OffsetRead \
//     KeyFixed ValueFixed KeyStart ValueStart ReaderRanges EntryReturn \
//     SharedPair EntrySlices EntryCall ReaderProofs HeaderLaws \
//     WriterFields EditShape WriterTree WriterHeap WriterNodes \
//     WriterEvents WriterSegment WriterBorrow WriterRules WriterSteps \
//     EditContext WriterFrame WriterRoots WriterEntry EditState \
//     WriterBytes WriterIndex WriterCopy EditWrite WriterWithin EditBlit \
//     WriterReference WriterLive WriterSlice EditSlice WriterSupported \
//     WriterSource WriterSlots RemoveFrame WriterOverflow WriterSpill \
//     WriterSpillValues WriterArray EditSigned RemoveEncode WriterRetire \
//     EditTemp RemoveLayout RemoveMoveKeyTable RemoveKeySlots \
//     RemoveMoveValueTable RemoveFirst RemoveValueSlots RemoveMoveKeys \
//     RemoveSecond RemoveMoveValues RemoveThird WriterSwitch EditReturn \
//     CompactState CompactStart EditRecord EditTypes EditStart \
//     RemoveEntry LeafEraseProofs RemoveProofs BulkHold CursorCheck \
//     BulkProofs EraseCalcStep GuardConvert GuardSigned EraseBudget \
//     BulkArgs EditCell EditLoad EditWidth EditFlow EditModify \
//     EditInvoke EditHold EditCount LeafEditProofs EditUpdate \
//     CompactSlots CompactPut CompactProofs EraseTraceProofs EraseReads \
//     EraseSingle BulkBounds BulkKeys BulkScan EraseCalls RemovalsVerify; do
//   proof+=(--proof-file "$m=$F/$m.lean")
// done
// cargo anneal verify --export-lean-lib --lean-memory-mb 4096 \
//   --format json --artifacts "$out/art" \
//   --capture "$(command -v anneal-rustc-capture)" --sysroot "$sysroot" \
//   --lean "$(command -v lean)" rustc src/lib.rs \
//   --crate-name redb --edition 2024 --panic abort --overflow-checks \
//   "${files[@]}" --select "$leaf::new" \
//   --spec-decl RemovalsSpec:Removals.specs \
//   --theorem RemovalsVerify:Removals.verify \
//   "${proof[@]}" >"$out/receipt.json"
// for m in ReadMir EditMir EraseMir; do
//   case $m in
//     ReadMir) dir=readers ;;
//     EditMir) dir=edits ;;
//     EraseMir) dir=deletion ;;
//   esac
//   (
//     cd "$out/$dir"
//     export LEAN_PATH="$out/$dir:$out/art/lean-lib"
//     opts=(-j1 -DElab.async=false -Ddebug.skipKernelTC=false)
//     lean "${opts[@]}" -o Captured.olean Captured.lean
//     lean "${opts[@]}" --stdin <<EOF
// prelude
// import Captured
// import $m
// theorem same_program : $m.program = Captured.program := rfl
// theorem same_meta : $m.tbProgramMeta = Captured.tbProgramMeta := rfl
// EOF
//   )
// done
// cargo anneal inspect --format json --verify-artifacts "$out/art" \
//   --allow-anneal-unstable=capture_alpha,mir_ast,mir_semantics,refinement \
//   --require-exact-artifacts "$out/receipt.json"
//
// Keep the three Tree Borrows captures with the LeafAccessor::new
// receipt. EraseTrace links the selected rows to entry_ranges and
// verifies each offset and compaction call on a fresh set of caller
// allocations. The bytes and cursor values flow from call to call.
// RemoveTail.prove resumes remove after updating the offsets and
// checks the count decrement, header write and all four moves through
// return. For bulk deletion, EraseCalc.check executes the count,
// range-length, table and shift arithmetic between queries. After
// compaction, BulkTail.prove resumes remove_index_ranges on a fresh
// receiver to check the last header write and return.
//
// EraseRoute.accessors compares the reader and updater bodies in
// all three captures after renumbering callees. EraseRoute.Single.law
// checks the two offset loops up to the start of RemoveTail.prove.
//
// For a nonempty selection with at least one survivor, the results in
// EraseRoute.Bulk.Args cover three callers.
//
// * collected checks remove_indices from the order and length guards
//   through vector construction, byte totals and the call with both
//   complete range vectors.
// * patched checks update_removed_indices, including the scan position
//   and each signed argument. Single.executed and EraseRoute.bulk link
//   the ordered calls to the Tree Borrows executions on successive pages.
// * remove checks remove_index_ranges from the same vectors through
//   the four compaction loops, cursor updates and final tail call. It
//   supplies the count and receiver at the start of BulkTail.prove.
//
// The caller supplies sorted, distinct indices. BulkInput.admitted
// checks the entry arguments, including their separate word slice.
// Dispatch projects values and control. It assumes successful vector
// allocation, erases loans and drops, and tracks the same page handle
// as the byte proofs thread mutations through independent calls.
//
// At btree_mutator.rs's plan_leaf_delete, zero survivors mean Delete.
// The single and batch callers return DeletedSubtree. A nonempty
// in-place result can be reopened. The single-delete access guard
// defers the edit until drop. No pending edit is assumed committed.
//
// The test inserts these methods alongside edits.rs into pages.rs.
// The commands above use the original redb source directly.

extern crate alloc;
use self::alloc::vec::Vec;

struct RemovedLeafRanges<'a> {
    indices: &'a [usize],
    key_ranges: &'a [Range<usize>],
    value_ranges: &'a [Range<usize>],
    key_bytes: usize,
    value_bytes: usize,
    old_total_len: usize,
    num_pairs: usize,
}

impl<'b> LeafMutator<'b> {
    pub(super) fn remove(&mut self, i: usize) {
        let accessor = LeafAccessor::new(self.page, self.fixed_key_size, self.fixed_value_size);
        let num_pairs = accessor.num_pairs();
        assert!(i < num_pairs);
        assert!(num_pairs > 1);
        let key_start = accessor.key_start(i).unwrap();
        let key_end = accessor.key_end(i).unwrap();
        let value_start = accessor.value_start(i).unwrap();
        let value_end = accessor.value_end(i).unwrap();
        let last_value_end = accessor.value_end(accessor.num_pairs() - 1).unwrap();

        // Update all the pointers
        let key_ptr_size = if self.fixed_key_size.is_none() { size_of::<u32>() } else { 0 };
        let value_ptr_size = if self.fixed_value_size.is_none() { size_of::<u32>() } else { 0 };
        for j in 0..i {
            self.update_key_end(j, -isize::try_from(key_ptr_size + value_ptr_size).unwrap());
            let value_delta = -isize::try_from(key_ptr_size + value_ptr_size).unwrap()
                - isize::try_from(key_end - key_start).unwrap();
            self.update_value_end(j, value_delta);
        }
        for j in (i + 1)..num_pairs {
            let key_delta = -isize::try_from(key_ptr_size + value_ptr_size).unwrap()
                - isize::try_from(key_end - key_start).unwrap();
            self.update_key_end(j, key_delta);
            let value_delta = key_delta - isize::try_from(value_end - value_start).unwrap();
            self.update_value_end(j, value_delta);
        }

        // Left shift all the pointers & data

        let new_num_pairs = num_pairs - 1;
        self.page[2..4].copy_from_slice(&u16::try_from(new_num_pairs).unwrap().to_le_bytes());
        // Left shift the trailing key pointers & preceding value pointers
        let mut dest = 4 + key_ptr_size * i;
        // First trailing key pointer
        let start = 4 + key_ptr_size * (i + 1);
        // Last preceding value pointer
        let end = 4 + key_ptr_size * num_pairs + value_ptr_size * i;
        self.page.copy_within(start..end, dest);
        dest += end - start;
        debug_assert_eq!(dest, 4 + key_ptr_size * new_num_pairs + value_ptr_size * i);

        // Left shift the trailing value pointers & preceding key data
        let start = 4 + key_ptr_size * num_pairs + value_ptr_size * (i + 1);
        let end = key_start;
        self.page.copy_within(start..end, dest);
        dest += end - start;

        let preceding_key_len = key_start - (4 + (key_ptr_size + value_ptr_size) * num_pairs);
        debug_assert_eq!(
            dest,
            4 + (key_ptr_size + value_ptr_size) * new_num_pairs + preceding_key_len
        );

        // Left shift the trailing key data & preceding value data
        let start = key_end;
        let end = value_start;
        self.page.copy_within(start..end, dest);
        dest += end - start;

        // Left shift the trailing value data
        let preceding_data_len =
            value_start - (4 + (key_ptr_size + value_ptr_size) * num_pairs) - (key_end - key_start);
        debug_assert_eq!(
            dest,
            4 + (key_ptr_size + value_ptr_size) * new_num_pairs + preceding_data_len
        );
        let start = value_end;
        let end = last_value_end;
        self.page.copy_within(start..end, dest);
    }

    // `indices` must contain valid leaf indices in strictly ascending order.
    pub(super) fn remove_indices(&mut self, indices: &[usize]) {
        let (key_ranges, value_ranges, key_bytes, value_bytes, old_total_len, num_pairs) = {
            let accessor = LeafAccessor::new(self.page, self.fixed_key_size, self.fixed_value_size);
            assert!(!indices.is_empty());
            assert!(indices.windows(2).all(|pair| pair[0] < pair[1]));
            assert!(*indices.last().unwrap() < accessor.num_pairs());
            assert!(indices.len() < accessor.num_pairs());

            let mut key_ranges = Vec::with_capacity(indices.len());
            let mut value_ranges = Vec::with_capacity(indices.len());
            let mut key_bytes = 0;
            let mut value_bytes = 0;
            for &index in indices {
                let (key, value) = accessor.entry_ranges(index).unwrap();
                key_bytes += key.len();
                value_bytes += value.len();
                key_ranges.push(key);
                value_ranges.push(value);
            }

            (
                key_ranges,
                value_ranges,
                key_bytes,
                value_bytes,
                accessor.total_length(),
                accessor.num_pairs(),
            )
        };

        self.remove_index_ranges(RemovedLeafRanges {
            indices,
            key_ranges: &key_ranges,
            value_ranges: &value_ranges,
            key_bytes,
            value_bytes,
            old_total_len,
            num_pairs,
        });
    }

    fn remove_index_ranges(&mut self, removed_ranges: RemovedLeafRanges<'_>) {
        let indices = removed_ranges.indices;
        debug_assert_eq!(indices.len(), removed_ranges.key_ranges.len());
        debug_assert_eq!(indices.len(), removed_ranges.value_ranges.len());
        debug_assert!(indices.windows(2).all(|pair| pair[0] < pair[1]));
        debug_assert!(*indices.last().unwrap() < removed_ranges.num_pairs);
        debug_assert!(indices.len() < removed_ranges.num_pairs);

        let key_ptr_size = if self.fixed_key_size.is_none() { size_of::<u32>() } else { 0 };
        let value_ptr_size = if self.fixed_value_size.is_none() { size_of::<u32>() } else { 0 };
        let new_num_pairs = removed_ranges.num_pairs - indices.len();
        let removed_pointer_bytes = (key_ptr_size + value_ptr_size) * indices.len();

        self.update_removed_indices(removed_pointer_bytes, &removed_ranges);

        let mut source = 4;
        let mut dest = 4;
        if key_ptr_size != 0 {
            for &index in indices {
                let start = 4 + key_ptr_size * index;
                Self::compact_before_hole(
                    self.page,
                    &mut source,
                    &mut dest,
                    start..start + key_ptr_size,
                );
            }
        }
        if value_ptr_size != 0 {
            let value_pointers_start = 4 + key_ptr_size * removed_ranges.num_pairs;
            for &index in indices {
                let start = value_pointers_start + value_ptr_size * index;
                Self::compact_before_hole(
                    self.page,
                    &mut source,
                    &mut dest,
                    start..start + value_ptr_size,
                );
            }
        }
        for range in removed_ranges.key_ranges {
            Self::compact_before_hole(self.page, &mut source, &mut dest, range.clone());
        }
        for range in removed_ranges.value_ranges {
            Self::compact_before_hole(self.page, &mut source, &mut dest, range.clone());
        }
        Self::compact_tail(self.page, &mut source, &mut dest, removed_ranges.old_total_len);
        debug_assert_eq!(
            dest,
            removed_ranges.old_total_len
                - removed_pointer_bytes
                - removed_ranges.key_bytes
                - removed_ranges.value_bytes
        );
        self.page[2..4].copy_from_slice(&u16::try_from(new_num_pairs).unwrap().to_le_bytes());
    }

    fn update_removed_indices(
        &mut self,
        removed_pointer_bytes: usize,
        removed_ranges: &RemovedLeafRanges<'_>,
    ) {
        let mut removed = 0;
        let mut removed_key_bytes_before = 0;
        let mut removed_value_bytes_before = 0;
        for i in 0..removed_ranges.num_pairs {
            if removed < removed_ranges.indices.len() && removed_ranges.indices[removed] == i {
                removed_key_bytes_before += removed_ranges.key_ranges[removed].len();
                removed_value_bytes_before += removed_ranges.value_ranges[removed].len();
                removed += 1;
                continue;
            }

            if self.fixed_key_size.is_none() {
                let delta =
                    -isize::try_from(removed_pointer_bytes + removed_key_bytes_before).unwrap();
                self.update_key_end(i, delta);
            }
            if self.fixed_value_size.is_none() {
                let delta = -isize::try_from(
                    removed_pointer_bytes + removed_ranges.key_bytes + removed_value_bytes_before,
                )
                .unwrap();
                self.update_value_end(i, delta);
            }
        }
        debug_assert_eq!(removed, removed_ranges.indices.len());
    }

    fn compact_before_hole(
        page: &mut [u8],
        source: &mut usize,
        dest: &mut usize,
        hole: Range<usize>,
    ) {
        debug_assert!(*source <= hole.start);
        if *source < hole.start {
            if *source != *dest {
                page.copy_within(*source..hole.start, *dest);
            }
            *dest += hole.start - *source;
        }
        *source = hole.end;
    }

    fn compact_tail(page: &mut [u8], source: &mut usize, dest: &mut usize, end: usize) {
        if *source < end {
            if *source != *dest {
                page.copy_within(*source..end, *dest);
            }
            *dest += end - *source;
        }
    }
}

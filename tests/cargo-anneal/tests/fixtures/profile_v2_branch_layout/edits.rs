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
//
// cp -R src "$out/"
// (
//   cd "$out"
//   cat >>src/lib.rs <<'RS'
//
// pub struct SpacePage<'a> {
//     pub bytes: &'a [u8],
//     pub order: u8,
// }
//
// impl tree_store::page_store::Page for SpacePage<'_> {
//     fn memory(&self) -> &[u8] {
//         self.bytes
//     }
//
//     fn get_page_number(&self) -> tree_store::page_store::PageNumber {
//         tree_store::page_store::PageNumber::new(0, 0, self.order)
//     }
// }
// RS
//   inst=()
//   for fn in insert replace; do
//     path="$mut::sufficient_${fn}_inplace_space"
//     inst+=(--instantiate "{\"path\":\"$path\",\"args\":[\"SpacePage\"]}")
//   done
//   "${capture[@]}" "${inst[@]}" --out-dir spaces >spaces.json
// )
//
// mkdir "$out/store"
// cp -R src "$out/store/"
// (
//   cd "$out/store"
//   cache=src/tree_store/page_store/cached_file.rs
//   sed -e '26,28c\    data: Vec<u8>,' -e '37c\        \&mut self.data' \
//     -e '41,53d' -e '1124,1126c\            data: data.to_vec(),' \
//     "$cache" >cache.rs
//   mv cache.rs "$cache"
//   patch="tree_store::btree_base::LeafPageMut::<'a>::replace_value"
//   "${capture[@]}" --select "$patch" --out-dir "$out/patch" >"$out/patch.json"
// )
//
// proof=()
// for m in ReadMir EditMir SpaceMir PatchMir; do
//   case $m in
//     ReadMir) dir=readers ;;
//     EditMir) dir=edits ;;
//     SpaceMir) dir=spaces ;;
//     PatchMir) dir=patch ;;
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
//     LeafEditSpec EditExecSpec EditTailSpec InsertTailSpec \
//     EditTraceSpec SpaceSpec DispatchDataSpec DispatchBlockSpec \
//     DispatchSpec EditRouteSpec InsertRouteSpec SpaceRouteSpec \
//     EditViewsSpec EditsSpec; do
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
//     WriterBytes WriterIndex WriterCopy EditWrite WriterRetire \
//     WriterSpill WriterSpillValues EditTemp WriterReference WriterLive \
//     WriterSlice EditSlice EditSigned WriterArray EditCell EditLoad \
//     EditReturn EditWidth EditFlow EditModify EditRecord EditTypes \
//     WriterSupported EditStart EditInvoke EditHold EditCount \
//     LeafEditProofs EditUpdate WriterWithin EditBlit GuardConvert \
//     WriterSource TailBorrow TailProofs WriterSlots InsertFrame \
//     WriterOverflow InsertEncode InsertLayout InsertMoveValue \
//     InsertOpenValue InsertKeepValue InsertCopyValue \
//     InsertAdvanceValueTable InsertHeld InsertOffsets InsertKeepKey \
//     InsertCopyKey InsertAddressValueTable InsertAdvanceKeyTable \
//     InsertAddressKeyTable WriterSwitch InsertSkipValueTable \
//     InsertPlaceValueTable InsertFillValueTable InsertSkipKeyTable \
//     InsertPlaceKeyTable WriterClear InsertFreeKeyTable InsertCleanup \
//     InsertReturn InsertCursors EditTrace GuardSigned GuardWide \
//     SpaceReplace SpaceProofs EditReplace EditPatch InsertRouteProofs \
//     SpaceRouteInsert EditViewsProofs EditsVerify; do
//   proof+=(--proof-file "$m=$F/$m.lean")
// done
// cargo anneal verify --export-lean-lib --lean-memory-mb 4096 \
//   --format json --artifacts "$out/art" \
//   --capture "$(command -v anneal-rustc-capture)" --sysroot "$sysroot" \
//   --lean "$(command -v lean)" rustc src/lib.rs \
//   --crate-name redb --edition 2024 --panic abort --overflow-checks \
//   "${files[@]}" --select "$leaf::new" \
//   --spec-decl EditsSpec:Edits.specs --theorem EditsVerify:Edits.verify \
//   "${proof[@]}" >"$out/receipt.json"
// for m in ReadMir EditMir SpaceMir PatchMir; do
//   case $m in
//     ReadMir) dir=readers ;;
//     EditMir) dir=edits ;;
//     SpaceMir) dir=spaces ;;
//     PatchMir) dir=patch ;;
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
// Keep the four Tree Borrows captures with the v2 receipt for
// LeafAccessor::new. The following results cover the mutation sites.
//
// * EditViews.check identifies each shared accessor across captures,
//   proves the length query and both endpoint starts, and supplies
//   row results from Header.cached using the same cuts as the edit.
// * SpaceRoute.insert and SpaceRoute.replace follow both guards from
//   entry through the decisions, including early returns. Space.insert
//   and Space.replace check the arithmetic between the queries with
//   Tree Borrows. SpacePage supplies the bytes and order.
// * InsertRoute.insert and EditRoute.replace check widths, accessor
//   arguments, capacity, update calls and live inputs of both suffixes.
//   EditTrace.insert and EditTrace.replace execute each offset update
//   over its intermediate page. InsertTail.actual and EditTail.prove
//   resume fresh frames over the shifted bytes and follow the remaining
//   arithmetic, copies, table writes and return.
// * EditRoute.patch follows LeafPageMut::replace_value through the
//   leaf tag check to the same replacement, including for large fixed
//   columns. The temporary store uses an owned Vec in WritablePage,
//   copying on acquisition and omitting writeback. No change to the
//   B-tree source is needed. Edits.reopen checks each resulting reader.
//
// Dispatch projects values and control between calls. It erases loans,
// move invalidation and drops. It uses the leaf positions for accessor
// replies and an identity for the writable buffer as bytes change. The
// helper and suffix proofs use independent Tree Borrows entries. These
// results do not prove one continuous borrow history or cache coherence.
//
// The end-to-end test places these definitions beside the readers in
// pages.rs.

impl<'a> LeafAccessor<'a> {
    pub(crate) fn total_length(&self) -> usize {
        // Values are stored last
        self.value_end(self.num_pairs() - 1).unwrap()
    }
}

pub(super) struct LeafMutator<'b> {
    page: &'b mut [u8],
    fixed_key_size: Option<usize>,
    fixed_value_size: Option<usize>,
}

impl<'b> LeafMutator<'b> {
    pub(super) fn new(
        page: &'b mut [u8],
        fixed_key_size: Option<usize>,
        fixed_value_size: Option<usize>,
    ) -> Self {
        assert_eq!(page[0], LEAF);
        Self { page, fixed_key_size, fixed_value_size }
    }

    // Replacing a value at this position leaves the key unchanged.
    pub(super) fn sufficient_replace_inplace_space(
        page: &'_ impl Page,
        position: usize,
        fixed_key_size: Option<usize>,
        fixed_value_size: Option<usize>,
        new_value: &[u8],
    ) -> bool {
        let accessor = LeafAccessor::new(page.memory(), fixed_key_size, fixed_value_size);
        let remaining = page.memory().len() - accessor.total_length();
        let existing_value_len =
            accessor.value_range(position).map(|(s, e)| e - s).unwrap_or_default();
        let required_delta = isize::try_from(new_value.len()).unwrap()
            - isize::try_from(existing_value_len).unwrap();
        // Same u32 total-length bound as sufficient_insert_inplace_space.
        let new_total_length =
            accessor.total_length() as u64 - existing_value_len as u64 + new_value.len() as u64;
        if new_total_length > u64::from(u32::MAX) {
            return false;
        }
        required_delta <= isize::try_from(remaining).unwrap()
    }

    pub(super) fn sufficient_insert_inplace_space(
        page: &'_ impl Page,
        position: usize,
        fixed_key_size: Option<usize>,
        fixed_value_size: Option<usize>,
        new_key: &[u8],
        new_value: &[u8],
    ) -> bool {
        let accessor = LeafAccessor::new(page.memory(), fixed_key_size, fixed_value_size);
        // The u16 count can saturate while the page still has space.
        if accessor.num_pairs() >= usize::from(u16::MAX) {
            return false;
        }
        // On large pages, only allow appends.
        if page.get_page_number().page_order > 0 && position < accessor.num_pairs() {
            return false;
        }
        let remaining = page.memory().len() - accessor.total_length();
        let mut required_delta = new_key.len() + new_value.len();
        if fixed_key_size.is_none() {
            required_delta += size_of::<u32>();
        }
        if fixed_value_size.is_none() {
            required_delta += size_of::<u32>();
        }
        // In-place appends bypass should_split. Bound the u32 offsets here.
        if accessor.total_length() as u64 + required_delta as u64 > u64::from(u32::MAX) {
            return false;
        }
        required_delta <= remaining
    }

    // Replace the value at index `i` with `value`, leaving the key unchanged.
    pub(super) fn replace(&mut self, i: usize, value: &[u8]) {
        if let Some(value_width) = self.fixed_value_size {
            assert_eq!(value_width, value.len());
        }
        let accessor = LeafAccessor::new(self.page, self.fixed_key_size, self.fixed_value_size);
        let num_pairs = accessor.num_pairs();
        let last_value_end = accessor.value_end(num_pairs - 1).unwrap();
        let shift_value_start = accessor.value_start(i + 1).unwrap_or(last_value_end);
        let existing_value_len =
            accessor.value_range(i).map(|(start, end)| end - start).unwrap_or_default();

        let value_delta =
            isize::try_from(value.len()).unwrap() - isize::try_from(existing_value_len).unwrap();
        assert!(
            isize::try_from(accessor.total_length()).unwrap() + value_delta
                <= isize::try_from(self.page.len()).unwrap()
        );

        // Update value end pointers for i..num_pairs
        for j in i..num_pairs {
            self.update_value_end(j, value_delta);
        }

        // Shift trailing values to accommodate the new value size
        let mut dest: usize =
            (isize::try_from(shift_value_start).unwrap() + value_delta).try_into().unwrap();
        self.page.copy_within(shift_value_start..last_value_end, dest);

        // Write the new value
        dest -= value.len();
        self.page[dest..(dest + value.len())].copy_from_slice(value);
    }

    // Insert the key and value at index i and shift later pairs right.
    pub(super) fn insert(&mut self, i: usize, key: &[u8], value: &[u8]) {
        if let Some(key_width) = self.fixed_key_size {
            assert_eq!(key_width, key.len());
        }
        if let Some(value_width) = self.fixed_value_size {
            assert_eq!(value_width, value.len());
        }
        let accessor = LeafAccessor::new(self.page, self.fixed_key_size, self.fixed_value_size);
        let required_delta = {
            let mut delta = key.len() + value.len();
            if self.fixed_key_size.is_none() {
                delta += size_of::<u32>();
            }
            if self.fixed_value_size.is_none() {
                delta += size_of::<u32>();
            }
            isize::try_from(delta).unwrap()
        };
        assert!(
            isize::try_from(accessor.total_length()).unwrap() + required_delta
                <= isize::try_from(self.page.len()).unwrap()
        );

        let num_pairs = accessor.num_pairs();
        let last_key_end = accessor.key_end(accessor.num_pairs() - 1).unwrap();
        let last_value_end = accessor.value_end(accessor.num_pairs() - 1).unwrap();
        let shift_key_start = accessor.key_start(i).unwrap_or(last_key_end);
        let shift_value_start = accessor.value_start(i).unwrap_or(last_value_end);

        // Update all the pointers
        let key_ptr_size: usize = if self.fixed_key_size.is_none() { 4 } else { 0 };
        let value_ptr_size: usize = if self.fixed_value_size.is_none() { 4 } else { 0 };
        for j in 0..i {
            self.update_key_end(j, (key_ptr_size + value_ptr_size).try_into().unwrap());
            let value_delta: isize =
                (key_ptr_size + value_ptr_size + key.len()).try_into().unwrap();
            self.update_value_end(j, value_delta);
        }
        for j in i..num_pairs {
            let key_delta: isize = (key_ptr_size + value_ptr_size + key.len()).try_into().unwrap();
            self.update_key_end(j, key_delta);
            let value_delta = key_delta + isize::try_from(value.len()).unwrap();
            self.update_value_end(j, value_delta);
        }

        let new_num_pairs = num_pairs + 1;
        self.page[2..4].copy_from_slice(&u16::try_from(new_num_pairs).unwrap().to_le_bytes());

        // Right shift the trailing values
        let mut dest = shift_value_start + key_ptr_size + value_ptr_size + key.len() + value.len();
        let start = shift_value_start;
        let end = last_value_end;
        self.page.copy_within(start..end, dest);

        // Insert the value
        let inserted_value_end: u32 = dest.try_into().unwrap();
        dest -= value.len();
        self.page[dest..(dest + value.len())].copy_from_slice(value);

        // Right shift the trailing key data & preceding value data
        let start = shift_key_start;
        let end = shift_value_start;
        dest -= end - start;
        self.page.copy_within(start..end, dest);

        // Insert the key
        let inserted_key_end: u32 = dest.try_into().unwrap();
        dest -= key.len();
        self.page[dest..(dest + key.len())].copy_from_slice(key);

        // Right shift the trailing value pointers & preceding key data
        let start = 4 + key_ptr_size * num_pairs + value_ptr_size * i;
        let end = shift_key_start;
        dest -= end - start;
        debug_assert_eq!(dest, 4 + key_ptr_size * new_num_pairs + value_ptr_size * (i + 1));
        self.page.copy_within(start..end, dest);

        // Insert the value pointer
        if self.fixed_value_size.is_none() {
            dest -= size_of::<u32>();
            self.page[dest..(dest + size_of::<u32>())]
                .copy_from_slice(&inserted_value_end.to_le_bytes());
        }

        // Right shift the trailing key pointers & preceding value pointers
        let start = 4 + key_ptr_size * i;
        let end = 4 + key_ptr_size * num_pairs + value_ptr_size * i;
        dest -= end - start;
        debug_assert_eq!(dest, 4 + key_ptr_size * (i + 1));
        self.page.copy_within(start..end, dest);

        // Insert the key pointer
        if self.fixed_key_size.is_none() {
            dest -= size_of::<u32>();
            self.page[dest..(dest + size_of::<u32>())]
                .copy_from_slice(&inserted_key_end.to_le_bytes());
        }
        debug_assert_eq!(dest, 4 + key_ptr_size * i);
    }

    fn update_key_end(&mut self, i: usize, delta: isize) {
        if self.fixed_key_size.is_some() {
            return;
        }
        let offset = 4 + size_of::<u32>() * i;
        let mut ptr =
            u32::from_le_bytes(self.page[offset..(offset + size_of::<u32>())].try_into().unwrap());
        ptr = (isize::try_from(ptr).unwrap() + delta).try_into().unwrap();
        self.page[offset..(offset + size_of::<u32>())].copy_from_slice(&ptr.to_le_bytes());
    }

    fn update_value_end(&mut self, i: usize, delta: isize) {
        if self.fixed_value_size.is_some() {
            return;
        }
        let accessor = LeafAccessor::new(self.page, self.fixed_key_size, self.fixed_value_size);
        let num_pairs = accessor.num_pairs();
        let mut offset = 4 + size_of::<u32>() * i;
        if self.fixed_key_size.is_none() {
            offset += size_of::<u32>() * num_pairs;
        }
        let mut ptr =
            u32::from_le_bytes(self.page[offset..(offset + size_of::<u32>())].try_into().unwrap());
        ptr = (isize::try_from(ptr).unwrap() + delta).try_into().unwrap();
        self.page[offset..(offset + size_of::<u32>())].copy_from_slice(&ptr.to_le_bytes());
    }
}

// The fixture uses the same writable buffer boundary as the capture
// above. Keep the alloc import local to avoid colliding with removals.
mod buffer {
    extern crate alloc;

    use alloc::vec::Vec;
    use core::marker::PhantomData;

    use super::PageNumber;

    pub struct WritablePage {
        pub data: Vec<u8>,
    }

    impl WritablePage {
        pub fn mem_mut(&mut self) -> &mut [u8] {
            &mut self.data
        }
    }

    pub struct ScopedBorrow<'a>(pub PhantomData<&'a ()>);

    pub struct PageMut<'txn> {
        pub mem: WritablePage,
        pub page_number: PageNumber,
        pub _lifetime: ScopedBorrow<'txn>,
    }

    impl PageMut<'_> {
        pub fn memory_mut(&mut self) -> &mut [u8] {
            self.mem.mem_mut()
        }
    }
}

use buffer::PageMut;

pub(super) struct LeafPageMut<'a> {
    page: PageMut<'a>,
    fixed_key_size: Option<usize>,
    fixed_value_size: Option<usize>,
}

impl<'a> LeafPageMut<'a> {
    pub(crate) fn replace_value(&mut self, i: usize, value: &[u8]) {
        let mut mutator =
            LeafMutator::new(self.page.memory_mut(), self.fixed_key_size, self.fixed_value_size);
        mutator.replace(i, value);
    }
}

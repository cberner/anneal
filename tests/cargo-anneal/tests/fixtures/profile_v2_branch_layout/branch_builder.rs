// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

// To reproduce this verification on the original crate, set F to the
// absolute directory containing this file. In cberner/redb at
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
// builder=tree_store::btree_base::RawBranchBuilder
// raw="$builder::<'b>"
// drop="<$builder<'_> as core::ops::drop::Drop>::drop"
// capture=(anneal-rustc-capture capture --sysroot "$sysroot"
//   --crate-root src/lib.rs "${files[@]}" --crate-name redb
//   --edition 2024 --panic abort --overflow-checks
//   --target x86_64-unknown-linux-gnu --experimental-tree-borrows)
// mut="tree_store::btree_base::BranchMutator::<'b>"
// "${capture[@]}" --out-dir "$out/writer" --select "$raw::new" \
//   --select "$raw::write_first_page" --select "$raw::write_nth_key" \
//   --select "$mut::write_child_page" --select "$drop" >"$out/writer.json"
//
// m=RawMir
// dir=writer
// proof=()
// sed -e "s/^namespace Captured$/namespace $m/" \
//   -e "s/^end Captured$/end $m/" \
//   -e 's/_root_\.Char\.ofNat/Char.ofNat/g' \
//   -e 's/_root_\.List\>/List/g' \
//   -e 's/_root_\.String\.ofList/String.ofList/g' \
//   "$out/$dir/Captured.lean" >"$out/$m.lean"
// proof+=(--spec-file "$m=$out/$m.lean")
// for m in Spec FieldsSpec PageInputSpec WriteSpec BranchBuildSpec \
//     LeafBuildSpec LeafInputSpec RawInputSpec RawExecSpec \
//     BranchNewSpec; do
//   proof+=(--spec-file "$m=$F/$m.lean")
// done
// for m in Tree Decode FieldBounds PageInputProofs WriteMemory \
//     WriteCount WriteTag WriteCopy WriteRun WriteInput BranchBuildProofs \
//     BranchNewRun CountRoots TbTrace TbSteps SharedArith SharedTree \
//     SharedHeap SharedUse WriterFields RawShape WriterTree SharedRange \
//     SharedRelease SharedNodes SharedBorrow SharedSegment SharedRules \
//     WriterHeap WriterNodes WriterEvents WriterSegment WriterBorrow \
//     WriterRules SharedFrame WriterSteps SharedCall SharedReturn \
//     SharedMethod RawContext SharedRoots SharedFinish SharedSeed \
//     WriterFrame WriterRoots WriterEntry RawState WriterBytes \
//     WriterIndex RawLoan WriterCopy RawWrite WriterRetire RawDispose \
//     WriterSpill WriterSpillValues RawTemp RawPlace WriterReference \
//     RawSlice RawPure WriterLive SharedOption SharedSubslice \
//     SharedArray WriterArray RawCast RawEncode RawMaterial SharedTypes \
//     WriterSupported RawTypesEntry RawStart RawReturn WriterCompare \
//     RawScalar RawRecord RawBegin RawIndex RawCall RawWidth RawSection \
//     RawPayloadKey RawPayload RawOffset WriterSlice RawKeyEnd RawPrior \
//     RawIncrement RawAssert RawAddress RawStep RawChildProofs \
//     BranchNewVerify; do
//   proof+=(--proof-file "$m=$F/$m.lean")
// done
// cargo anneal verify --export-lean-lib --lean-memory-mb 4096 \
//   --format json --artifacts "$out/art" \
//   --capture "$(command -v anneal-rustc-capture)" --sysroot "$sysroot" \
//   --lean "$(command -v lean)" rustc src/lib.rs \
//   --crate-name redb --edition 2024 --panic abort --overflow-checks \
//   "${files[@]}" --select "$raw::new" \
//   --spec-decl BranchNewSpec:BranchNew.specs \
//   --theorem BranchNewVerify:BranchNew.verify \
//   "${proof[@]}" >"$out/receipt.json"
// (
//   m=RawMir
//   cd "$out/$dir"
//   export LEAN_PATH="$out/$dir:$out/art/lean-lib"
//   opts=(-j1 -DElab.async=false -Ddebug.skipKernelTC=false)
//   lean "${opts[@]}" -o Captured.olean Captured.lean
//   lean "${opts[@]}" --stdin <<EOF
// prelude
// import Captured
// import $m
// theorem same_program : $m.program = Captured.program := rfl
// theorem same_meta : $m.tbProgramMeta = Captured.tbProgramMeta := rfl
// EOF
// )
// cargo anneal inspect --format json --verify-artifacts "$out/art" \
//   --allow-anneal-unstable=capture_alpha,mir_ast,mir_semantics,refinement \
//   --require-exact-artifacts "$out/receipt.json"
//
// The Profile v2 receipt selects RawBranchBuilder::new. Keep the writer
// capture with the receipt. The conditional Profile v3 execution laws
// use that program and its Tree Borrows metadata. Both equalities
// check the renamed input against the original capture. There is no
// separate v3 receipt.
//
// Calls start with a mutable page and a receiver in separate allocations,
// plus a shared key slice for write_nth_key. The page and builder bytes
// come from the preceding prefix. Page numbers must be valid. The final
// child has index num_keys. The mutator keeps all bytes outside the two
// selected child fields.

fn panicking() -> bool {
    false
}

pub mod tree_store {
    pub mod btree_base {
        use super::page_store::base::PageNumber;
        type Checksum = u128;
        const BRANCH: u8 = 2;

        pub struct RawBranchBuilder<'b> {
            pub page: &'b mut [u8],
            pub fixed_key_size: Option<usize>,
            pub num_keys: usize,
            pub keys_written: usize,
        }

        impl<'b> RawBranchBuilder<'b> {
            pub fn new(page: &'b mut [u8], num_keys: usize, fixed_key_size: Option<usize>) -> Self {
                assert!(num_keys > 0);
                page[0] = BRANCH;
                page[2..4].copy_from_slice(&u16::try_from(num_keys).unwrap().to_le_bytes());
                RawBranchBuilder { page, fixed_key_size, num_keys, keys_written: 0 }
            }

            pub fn write_first_page(&mut self, page_number: PageNumber, checksum: Checksum) {
                let offset = 8;
                self.page[offset..(offset + size_of::<Checksum>())]
                    .copy_from_slice(&checksum.to_le_bytes());
                let offset = 8 + size_of::<Checksum>() * (self.num_keys + 1);
                self.page[offset..(offset + PageNumber::serialized_size())]
                    .copy_from_slice(&page_number.to_le_bytes());
            }

            fn key_section_start(&self) -> usize {
                let mut offset = 8
                    + (PageNumber::serialized_size() + size_of::<Checksum>()) * (self.num_keys + 1);
                if self.fixed_key_size.is_none() {
                    offset += size_of::<u32>() * self.num_keys;
                }

                offset
            }

            fn key_end(&self, n: usize) -> usize {
                if let Some(fixed) = self.fixed_key_size {
                    return self.key_section_start() + fixed * (n + 1);
                }
                let offset = 8
                    + (PageNumber::serialized_size() + size_of::<Checksum>()) * (self.num_keys + 1)
                    + size_of::<u32>() * n;
                u32::from_le_bytes(
                    self.page[offset..(offset + size_of::<u32>())].try_into().unwrap(),
                ) as usize
            }

            // Write a separator and its right child in increasing key order.
            pub fn write_nth_key(
                &mut self,
                key: &[u8],
                page_number: PageNumber,
                checksum: Checksum,
                n: usize,
            ) {
                assert!(n < self.num_keys);
                assert_eq!(n, self.keys_written);
                self.keys_written += 1;
                let offset = 8 + size_of::<Checksum>() * (n + 1);
                self.page[offset..(offset + size_of::<Checksum>())]
                    .copy_from_slice(&checksum.to_le_bytes());
                let offset = 8
                    + size_of::<Checksum>() * (self.num_keys + 1)
                    + PageNumber::serialized_size() * (n + 1);
                self.page[offset..(offset + PageNumber::serialized_size())]
                    .copy_from_slice(&page_number.to_le_bytes());

                let data_offset =
                    if n > 0 { self.key_end(n - 1) } else { self.key_section_start() };
                if self.fixed_key_size.is_none() {
                    let offset = 8
                        + (PageNumber::serialized_size() + size_of::<Checksum>())
                            * (self.num_keys + 1)
                        + size_of::<u32>() * n;
                    self.page[offset..(offset + size_of::<u32>())].copy_from_slice(
                        &u32::try_from(data_offset + key.len()).unwrap().to_le_bytes(),
                    );
                }

                debug_assert!(data_offset > offset);
                self.page[data_offset..(data_offset + key.len())].copy_from_slice(key);
            }
        }

        impl Drop for RawBranchBuilder<'_> {
            fn drop(&mut self) {
                if !crate::panicking() {
                    assert_eq!(self.keys_written, self.num_keys);
                }
            }
        }

        pub struct BranchMutator<'b> {
            page: &'b mut [u8],
        }

        impl<'b> BranchMutator<'b> {
            pub fn new(page: &'b mut [u8]) -> Self {
                assert_eq!(page[0], BRANCH);
                Self { page }
            }

            fn num_keys(&self) -> usize {
                u16::from_le_bytes(self.page[2..4].try_into().unwrap()) as usize
            }

            pub fn write_child_page(
                &mut self,
                i: usize,
                page_number: PageNumber,
                checksum: Checksum,
            ) {
                debug_assert!(i <= self.num_keys());
                let offset = 8 + size_of::<Checksum>() * i;
                self.page[offset..(offset + size_of::<Checksum>())]
                    .copy_from_slice(&checksum.to_le_bytes());
                let offset = 8
                    + size_of::<Checksum>() * (self.num_keys() + 1)
                    + PageNumber::serialized_size() * i;
                self.page[offset..(offset + PageNumber::serialized_size())]
                    .copy_from_slice(&page_number.to_le_bytes());
            }
        }
    }

    pub mod page_store {
        pub mod base {
            #[derive(Copy, Clone, Eq, PartialEq)]
            pub struct PageNumber {
                pub region: u32,
                pub page_index: u32,
                pub page_order: u8,
            }

            impl PageNumber {
                pub const fn serialized_size() -> usize {
                    8
                }

                pub fn to_le_bytes(self) -> [u8; 8] {
                    let mut n = 0x000F_FFFF & u64::from(self.page_index);
                    n |= (0x000F_FFFF & u64::from(self.region)) << 20;
                    n |= (0b0001_1111 & u64::from(self.page_order)) << 59;
                    n.to_le_bytes()
                }
            }
        }
    }
}

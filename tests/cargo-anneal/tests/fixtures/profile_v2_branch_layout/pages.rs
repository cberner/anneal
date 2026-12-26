// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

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
// branch="tree_store::btree_base::BranchAccessor::<'b, T>"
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
// cp -R src "$out/"
// (
//   cd "$out"
//   cat >>src/lib.rs <<'RS'
//
// pub struct BorrowedPage<'a> {
//     pub bytes: &'a [u8],
// }
// impl tree_store::page_store::Page for BorrowedPage<'_> {
//     fn memory(&self) -> &[u8] { self.bytes }
//     fn get_page_number(&self) -> tree_store::page_store::PageNumber {
//         tree_store::page_store::PageNumber::new(0, 0, 0)
//     }
// }
// RS
//   inst=()
//   for fn in new count_children key child_page child_checksum num_keys; do
//     path="$branch::$fn"
//     inst+=(--instantiate "{\"path\":\"$path\",\"args\":[\"BorrowedPage\"]}")
//   done
//   "${capture[@]}" "${inst[@]}" --out-dir branches >branches.json
// )
//
// proof=()
// for m in ReadMir BranchMir; do
//   if [[ $m = ReadMir ]]; then dir=readers; else dir=branches; fi
//   sed -e "s/^namespace Captured$/namespace $m/" \
//     -e "s/^end Captured$/end $m/" \
//     -e 's/_root_\.Char\.ofNat/Char.ofNat/g' \
//     -e 's/_root_\.List\>/List/g' \
//     -e 's/_root_\.String\.ofList/String.ofList/g' \
//     "$out/$dir/Captured.lean" >"$out/$m.lean"
//   proof+=(--spec-file "$m=$out/$m.lean")
// done
// for m in Spec FieldsSpec PageInputSpec CountSpec ReaderSpec \
//     BranchInputSpec BranchReaderSpec LeafHeaderSpec HeaderSpec; do
//   proof+=(--spec-file "$m=$F/$m.lean")
// done
// for m in Tree Decode FieldBounds PageInputProofs HeaderSlice \
//     HeaderRun TbTrace TbSteps SharedTree SharedHeap SharedNodes \
//     SharedSegment SharedRange SharedBorrow SharedRelease SharedRules \
//     CountRoots SharedRoots CountLoad CountSteps SharedTypes ReadTypes \
//     CountRun CountReceiver WidthRead SharedUse SharedFrame \
//     SharedOption SharedArith ReadRecord KeySection SharedCall \
//     SharedReturn SharedFinish SharedMethod SharedSeed SharedEntry \
//     SharedSubslice SharedGet SharedTry SharedArray SharedWord \
//     WidthEffects SharedData ReaderCall ReaderBounds ReaderWidth \
//     KeyCheck ValueCheck ReaderSlices KeyFixed ValueFixed KeyTable \
//     ValueTable ReaderArray OffsetRead KeyStart ValueStart ReaderRanges \
//     SharedPair EntryReturn EntrySlices EntryCall ReaderProofs \
//     BranchRecord BranchContext BranchReceiver BranchBorrow BranchCount \
//     BranchMemory BranchPlain BranchNumber BranchWidth BranchCall \
//     BranchOffset BranchStart BranchChecksum BranchKey BranchConstruct \
//     BranchChild BranchEnd BranchReadProofs HeaderLaws HeaderVerify; do
//   proof+=(--proof-file "$m=$F/$m.lean")
// done
// cargo anneal verify --export-lean-lib --lean-memory-mb 4096 \
//   --format json --artifacts "$out/art" \
//   --capture "$(command -v anneal-rustc-capture)" --sysroot "$sysroot" \
//   --lean "$(command -v lean)" rustc src/lib.rs \
//   --crate-name redb --edition 2024 --panic abort --overflow-checks \
//   "${files[@]}" --select "$leaf::new" \
//   --spec-decl HeaderSpec:Header.specs --theorem HeaderVerify:Header.verify \
//   "${proof[@]}" >"$out/receipt.json"
// for m in ReadMir BranchMir; do
//   if [[ $m = ReadMir ]]; then dir=readers; else dir=branches; fi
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
// The Profile v2 receipt selects LeafAccessor::new. Header.specs also
// includes conditional Profile v3 execution theorems for the readers.
// Preserve both captures (readers and branches) with the receipt.
// Neither has a separate v3 receipt. Each pair of equalities checks
// the program and metadata against the original capture after changing
// the namespace and removing _root_ qualifiers for the authored spec.
//
// Header.cached discharges the provenance checks for the encoded leaf
// receiver. BranchReader.Law instantiates redb's generic reader with
// a borrowed slice and proves the memory method too. get_page_number
// is unused. The branch theorem assumes valid child numbers. It does
// not cover the production Arc-backed store.

pub mod tree_store {
    pub mod btree_base {
        use core::ops::Range;

        use crate::tree_store::page_store::base::{Page, PageNumber};
        type Checksum = u128;
        const BRANCH: u8 = 2;

        const LEAF: u8 = 1;

        pub struct EntryAccessor<'a> {
            pub key: &'a [u8],
            pub value: &'a [u8],
        }

        impl<'a> EntryAccessor<'a> {
            fn new(key: &'a [u8], value: &'a [u8]) -> Self {
                EntryAccessor { key, value }
            }
        }

        pub struct LeafAccessor<'a> {
            pub page: &'a [u8],
            pub fixed_key_size: Option<usize>,
            pub fixed_value_size: Option<usize>,
            pub num_pairs: usize,
        }

        impl<'a> LeafAccessor<'a> {
            pub fn new(
                page: &'a [u8],
                fixed_key_size: Option<usize>,
                fixed_value_size: Option<usize>,
            ) -> Self {
                debug_assert_eq!(page[0], LEAF);
                let num_pairs = u16::from_le_bytes(page[2..4].try_into().unwrap()) as usize;
                LeafAccessor { page, fixed_key_size, fixed_value_size, num_pairs }
            }

            fn key_section_start(&self) -> usize {
                let mut offset = 4;
                if self.fixed_key_size.is_none() {
                    offset += size_of::<u32>() * self.num_pairs;
                }
                if self.fixed_value_size.is_none() {
                    offset += size_of::<u32>() * self.num_pairs;
                }

                offset
            }

            fn key_start(&self, n: usize) -> Option<usize> {
                if n == 0 { Some(self.key_section_start()) } else { self.key_end(n - 1) }
            }

            fn key_end(&self, n: usize) -> Option<usize> {
                if n >= self.num_pairs() {
                    None
                } else {
                    if let Some(fixed) = self.fixed_key_size {
                        return Some(self.key_section_start() + fixed * (n + 1));
                    }
                    let offset = 4 + size_of::<u32>() * n;
                    let end = u32::from_le_bytes(
                        self.page.get(offset..(offset + size_of::<u32>()))?.try_into().unwrap(),
                    ) as usize;
                    Some(end)
                }
            }

            fn value_start(&self, n: usize) -> Option<usize> {
                if n == 0 { self.key_end(self.num_pairs() - 1) } else { self.value_end(n - 1) }
            }

            fn value_end(&self, n: usize) -> Option<usize> {
                if n >= self.num_pairs() {
                    None
                } else {
                    if let Some(fixed) = self.fixed_value_size {
                        return Some(
                            self.key_end(self.num_pairs.checked_sub(1)?)? + fixed * (n + 1),
                        );
                    }
                    let mut offset = 4 + size_of::<u32>() * n;
                    if self.fixed_key_size.is_none() {
                        offset += size_of::<u32>() * self.num_pairs;
                    }
                    let end = u32::from_le_bytes(
                        self.page.get(offset..(offset + size_of::<u32>()))?.try_into().unwrap(),
                    ) as usize;
                    Some(end)
                }
            }

            pub fn num_pairs(&self) -> usize {
                self.num_pairs
            }

            pub fn value_range(&self, n: usize) -> Option<(usize, usize)> {
                Some((self.value_start(n)?, self.value_end(n)?))
            }

            pub fn entry(&self, n: usize) -> Option<EntryAccessor<'a>> {
                let key = &self.page[self.key_start(n)?..self.key_end(n)?];
                let value = &self.page[self.value_start(n)?..self.value_end(n)?];
                Some(EntryAccessor::new(key, value))
            }

            pub fn entry_ranges(&self, n: usize) -> Option<(Range<usize>, Range<usize>)> {
                let key = self.key_start(n)?..self.key_end(n)?;
                let value = self.value_start(n)?..self.value_end(n)?;
                Some((key, value))
            }
        }

        pub struct BranchAccessor<'b, T: Page> {
            page: &'b T,
            num_keys: usize,
            fixed_key_size: Option<usize>,
        }

        impl<'b, T: Page> BranchAccessor<'b, T> {
            pub fn new(page: &'b T, fixed_key_size: Option<usize>) -> Self {
                debug_assert_eq!(page.memory()[0], BRANCH);
                let num_keys = u16::from_le_bytes(page.memory()[2..4].try_into().unwrap()) as usize;
                BranchAccessor { page, num_keys, fixed_key_size }
            }

            fn key_section_start(&self) -> usize {
                if self.fixed_key_size.is_none() {
                    8 + (PageNumber::serialized_size() + size_of::<Checksum>())
                        * self.count_children()
                        + size_of::<u32>() * self.num_keys()
                } else {
                    8 + (PageNumber::serialized_size() + size_of::<Checksum>())
                        * self.count_children()
                }
            }

            fn key_offset(&self, n: usize) -> usize {
                if n == 0 { self.key_section_start() } else { self.key_end(n - 1).unwrap() }
            }

            fn key_end(&self, n: usize) -> Option<usize> {
                if let Some(fixed) = self.fixed_key_size {
                    return Some(self.key_section_start() + fixed * (n + 1));
                }
                let offset = 8
                    + (PageNumber::serialized_size() + size_of::<Checksum>())
                        * self.count_children()
                    + size_of::<u32>() * n;
                Some(u32::from_le_bytes(
                    self.page
                        .memory()
                        .get(offset..(offset + size_of::<u32>()))?
                        .try_into()
                        .unwrap(),
                ) as usize)
            }

            pub fn key(&self, n: usize) -> Option<&[u8]> {
                if n >= self.num_keys() {
                    return None;
                }
                let offset = self.key_offset(n);
                let end = self.key_end(n)?;
                Some(&self.page.memory()[offset..end])
            }

            pub fn count_children(&self) -> usize {
                self.num_keys() + 1
            }

            pub fn child_checksum(&self, n: usize) -> Option<Checksum> {
                if n >= self.count_children() {
                    return None;
                }

                let offset = 8 + size_of::<Checksum>() * n;
                Some(Checksum::from_le_bytes(
                    self.page.memory()[offset..(offset + size_of::<Checksum>())]
                        .try_into()
                        .unwrap(),
                ))
            }

            pub fn child_page(&self, n: usize) -> Option<PageNumber> {
                if n >= self.count_children() {
                    return None;
                }

                let offset = 8
                    + size_of::<Checksum>() * self.count_children()
                    + PageNumber::serialized_size() * n;
                Some(PageNumber::from_le_bytes(
                    self.page.memory()[offset..(offset + PageNumber::serialized_size())]
                        .try_into()
                        .unwrap(),
                ))
            }

            pub fn num_keys(&self) -> usize {
                self.num_keys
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
                pub(crate) fn new(region: u32, page_index: u32, page_order: u8) -> Self {
                    debug_assert!(region <= 0x000F_FFFF);
                    debug_assert!(page_index <= 0x000F_FFFF);
                    debug_assert!(page_order <= 20);
                    Self { region, page_index, page_order }
                }

                pub const fn serialized_size() -> usize {
                    8
                }

                pub fn from_le_bytes(bytes: [u8; 8]) -> Self {
                    let temp = u64::from_le_bytes(bytes);
                    let order = (temp >> 59) as u8;
                    let index = u32::try_from(temp & (0x000F_FFFF >> order)).unwrap();
                    let region = ((temp >> 20) & 0x000F_FFFF) as u32;

                    Self { region, page_index: index, page_order: order }
                }
            }

            pub trait Page {
                fn memory(&self) -> &[u8];

                fn get_page_number(&self) -> PageNumber;
            }
        }
    }
}

pub struct BorrowedPage<'a> {
    pub bytes: &'a [u8],
}

impl tree_store::page_store::base::Page for BorrowedPage<'_> {
    fn memory(&self) -> &[u8] {
        self.bytes
    }

    fn get_page_number(&self) -> tree_store::page_store::base::PageNumber {
        tree_store::page_store::base::PageNumber { region: 0, page_index: 0, page_order: 0 }
    }
}

pub struct SpacePage<'a> {
    pub bytes: &'a [u8],
    pub order: u8,
}

impl tree_store::page_store::base::Page for SpacePage<'_> {
    fn memory(&self) -> &[u8] {
        self.bytes
    }

    fn get_page_number(&self) -> tree_store::page_store::base::PageNumber {
        tree_store::page_store::base::PageNumber::new(0, 0, self.order)
    }
}

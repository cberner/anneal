// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

// To verify the same claim on redb, set F to the absolute directory
// containing this file. From cberner/redb at
// c64caaa41b960e0daa5bb3e06e91f88387c39dda, run in Bash with this
// revision of Anneal and its pinned tools on PATH for x86_64-unknown-linux-gnu
// (nightly-2026-05-31, no_std, Profile v2).
//
// sysroot=$(rustc --print sysroot)
// export LD_LIBRARY_PATH="$sysroot/lib:${LD_LIBRARY_PATH:-}"
// out=$(mktemp -d)
// files=()
// while read -r f; do files+=(--source-file "$f"); done < <(
//   find src -name '*.rs' | LC_ALL=C sort
// )
// proof=()
// for m in Proof Tree Occupancy Decode PageCodec; do
//   proof+=(--proof-file "$m=$F/$m.lean")
// done
// size="tree_store::btree_base::RawBranchBuilder::<'b>::required_bytes"
// page=tree_store::page_store::base::PageNumber
// cargo anneal verify --format json --artifacts "$out/art" \
//   --capture "$(command -v anneal-rustc-capture)" --sysroot "$sysroot" \
//   --lean "$(command -v lean)" rustc src/lib.rs \
//   --crate-name redb --edition 2024 --panic abort --overflow-checks \
//   "${files[@]}" --select "$size" \
//   --select "${page}::serialized_size" \
//   --select "${page}::to_le_bytes" \
//   --select "${page}::from_le_bytes" \
//   --spec-file "Spec=$F/Spec.lean" "${proof[@]}" >"$out/receipt.json"
// cargo anneal inspect --format json --verify-artifacts "$out/art" \
//   --allow-anneal-unstable=capture_alpha,mir_ast,mir_semantics,refinement \
//   --require-exact-artifacts "$out/receipt.json"
//
// The selection checks the named Rust bodies. The page store and tree
// operations are Lean models. The recursive redb operations still need
// their own capture and proof.

// Keep redb's item paths so that this proof also checks a selection
// from the original crate. The child identifier and checksum occupy
// distinct arrays with one entry for each of the n + 1 children.
pub mod tree_store {
    pub mod btree_base {
        use super::page_store::base::PageNumber;

        pub struct RawBranchBuilder<'b> {
            pub page: &'b mut [u8],
        }

        impl<'b> RawBranchBuilder<'b> {
            pub fn required_bytes(n: usize, bytes: usize, width: Option<usize>) -> usize {
                if width.is_none() {
                    let prefix = 8
                        + (PageNumber::serialized_size() + size_of::<u128>()) * (n + 1)
                        + size_of::<u32>() * n;
                    bytes + prefix
                } else {
                    let prefix = 8 + (PageNumber::serialized_size() + size_of::<u128>()) * (n + 1);
                    bytes + prefix
                }
            }
        }
    }

    pub mod page_store {
        pub mod base {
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

                pub fn from_le_bytes(bytes: [u8; 8]) -> Self {
                    let n = u64::from_le_bytes(bytes);
                    let order = (n >> 59) as u8;
                    let index = u32::try_from(n & (0x000F_FFFF >> order)).unwrap();
                    let region = ((n >> 20) & 0x000F_FFFF) as u32;
                    Self { region, page_index: index, page_order: order }
                }
            }
        }
    }
}

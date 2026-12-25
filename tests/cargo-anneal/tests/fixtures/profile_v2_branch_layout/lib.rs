// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

extern crate alloc;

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
// for m in Proof Tree Occupancy Decode PageCodec Lex Map \
//     WordOrder WordDecode WordCompare Fixed; do
//   proof+=(--proof-file "$m=$F/$m.lean")
// done
// size="tree_store::btree_base::RawBranchBuilder::<'b>::required_bytes"
// page=tree_store::page_store::base::PageNumber
// cut='{"path":"tree_store::btree_base::branch_separator","args":["u64"]}'
// cursor="tree_store::btree_cursor::Position::<'a>"
// cargo anneal verify --format json --artifacts "$out/art" \
//   --capture "$(command -v anneal-rustc-capture)" --sysroot "$sysroot" \
//   --lean "$(command -v lean)" rustc src/lib.rs \
//   --crate-name redb --edition 2024 --panic abort --overflow-checks \
//   "${files[@]}" --select "$size" \
//   --select "${cursor}::from_lower_bound" \
//   --select "${cursor}::from_upper_bound" \
//   --select "${page}::serialized_size" \
//   --select "${page}::to_le_bytes" \
//   --select "${page}::from_le_bytes" \
//   --select "<u64 as types::Key>::compare" \
//   --instantiate "$cut" \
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
        use alloc::borrow::Cow;

        use super::page_store::base::PageNumber;
        use crate::types::Key;

        // Fixed-width keys must keep their stride in a branch page.
        pub fn branch_separator<'a, K: Key>(a: &'a [u8], b: &'a [u8]) -> Cow<'a, [u8]> {
            debug_assert!(K::compare(a, b).is_lt());
            if K::fixed_width().is_some() {
                return Cow::Borrowed(a);
            }
            let sep = K::separator(a, b);
            debug_assert!(K::compare(a, &sep).is_le(), "below lower bound");
            debug_assert!(K::compare(&sep, b).is_lt(), "not below upper bound");
            sep
        }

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

    pub mod btree_cursor {
        use core::ops::Bound;

        pub enum Position<'a> {
            Start,
            End,
            Before(&'a [u8]),
            After(&'a [u8]),
        }

        impl<'a> Position<'a> {
            pub fn from_lower_bound(b: Bound<&'a [u8]>) -> Self {
                match b {
                    Bound::Included(k) => Self::Before(k),
                    Bound::Excluded(k) => Self::After(k),
                    Bound::Unbounded => Self::Start,
                }
            }

            pub fn from_upper_bound(b: Bound<&'a [u8]>) -> Self {
                match b {
                    Bound::Included(k) => Self::After(k),
                    Bound::Excluded(k) => Self::Before(k),
                    Bound::Unbounded => Self::End,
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

// Comparing u64 keys calls the decoder twice. Keep the shared
// references to the two decoded integers until cmp returns.
pub mod types {
    use alloc::borrow::Cow;
    use core::cmp::Ordering;

    pub trait Value: Sized {
        fn fixed_width() -> Option<usize>;
        fn from_bytes(data: &[u8]) -> Self;
    }

    pub trait Key: Value {
        fn compare(a: &[u8], b: &[u8]) -> Ordering;

        fn separator<'a>(a: &'a [u8], b: &'a [u8]) -> Cow<'a, [u8]> {
            debug_assert!(Self::compare(a, b).is_lt());
            Cow::Borrowed(a)
        }
    }

    impl Key for u64 {
        fn compare(a: &[u8], b: &[u8]) -> Ordering {
            Self::from_bytes(a).cmp(&Self::from_bytes(b))
        }
    }

    impl Value for u64 {
        fn fixed_width() -> Option<usize> {
            Some(size_of::<Self>())
        }

        fn from_bytes(data: &[u8]) -> Self {
            u64::from_le_bytes(data.try_into().unwrap())
        }
    }
}

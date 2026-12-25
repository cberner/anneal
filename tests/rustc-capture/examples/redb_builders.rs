// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Generate a selected-unit fixture for redb's three page builders.
//! Use a checkout of cberner/redb at the revision below. All three
//! files are checked before any source is emitted. The slices preserve
//! the bodies of the builders, their raw writers and destructors.
//!
//! ```text
//! cargo run --locked --offline -p anneal-rustc-capture-tests \
//!   --example redb_builders -- "$REDB_ROOT" > builders.rs
//! anneal-rustc-capture capture --sysroot "$SYSROOT" \
//!   --crate-root builders.rs --source-file builders.rs --crate-name builders \
//!   --edition 2024 --target x86_64-unknown-linux-gnu --panic abort \
//!   --overflow-checks --experimental-tree-borrows --out-dir "$OUT" \
//!   --select "tree_store::btree_base::LeafBuilder::<'a, 'b>::build" \
//!   --select "tree_store::btree_base::BranchBuilder::<'a, 'b>::build" \
//!   --select "tree_store::btree_base::BranchBuilder::<'a, 'b>::build_split"
//! ```
//!
//! This generates a separate crate. Review its assumptions together with
//! the capture inputs. A claim about the fixture does not establish that
//! the storage engine implements these assumptions.

#![forbid(unsafe_code)]

use std::{env, error::Error, fs, path::Path};

use sha2::{Digest, Sha256};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const PREAMBLE: &str = r#"// Selected source from Christopher Berner and the redb contributors.
// https://github.com/cberner/redb/tree/9203dbccaaf0021baab2898820f32888c4120197
// See the original project's licenses.
//
// Assumptions for this single-threaded, no_std, panic=abort fixture
//
// * On success allocate returns a fresh, exclusively writable buffer
//   with size + extra initialized bytes, filled with the caller's fill
//   byte. No other live allocation aliases it. Allocation follows the
//   modeled Global Vec contract, including its capacity bounds.
// * The page owns the buffer until drop. memory_mut exposes the whole
//   buffer for the duration of its mutable loan. The original ScopedBorrow
//   retains the transaction lifetime through drop. Returning a page to
//   the cache ends access to its buffer and is modeled by freeing it.
// * Requests for fail_size and requests exceeding the configured byte
//   limit return distinct scalar error tokens. Equal-sized requests have
//   the same outcome. Failure does not grant a buffer. The actual Result
//   control flow, including cleanup after a second failure, still runs.
// * Page IDs, cache bookkeeping, locks, tracking, storage errors and
//   commit are outside the fixture. They must neither change live
//   contents nor cause additional failures during access or drop.
//
// No input relates builder counts to lengths or assumes a valid output.
#![no_std]
#![allow(dead_code)]
extern crate alloc;
"#;

const STORAGE: &str = r#"
pub mod tree_store {
pub mod btree_base {
use alloc::borrow::Cow;
use alloc::vec::Vec;
use core::marker::PhantomData;
use core::mem::size_of;
type Result<T> = core::result::Result<T, usize>;

pub(super) struct PageAllocator {
    extra: usize,
    limit: usize,
    fail_size: usize,
}

pub(super) struct PageTracker {
    fill: u8,
}

pub(super) struct PageMut<'txn> {
    data: Vec<u8>,
    marker: ScopedBorrow<'txn>,
}

impl PageAllocator {
    pub(super) fn allocate<'a>(
        &self,
        size: usize,
        tracker: &PageTracker,
    ) -> Result<PageMut<'a>> {
        if size == self.fail_size {
            return Err(1);
        }
        if size > self.limit || self.extra > self.limit - size {
            return Err(2);
        }
        let capacity = size + self.extra;
        let mut data = Vec::with_capacity(capacity);
        data.resize(capacity, tracker.fill);
        Ok(PageMut { data, marker: ScopedBorrow(PhantomData) })
    }
}

impl PageMut<'_> {
    fn memory_mut(&mut self) -> &mut [u8] {
        &mut self.data
    }
}
"#;

fn pinned(root: &Path, file: &str, expected: &str) -> Result<String> {
    let src = fs::read_to_string(root.join(file))?;
    if format!("{:x}", Sha256::digest(src.as_bytes())) != expected {
        return Err(format!("{file} differs from the pinned redb revision").into());
    }
    Ok(src)
}

// Inclusive, one-based lines at the pinned revision. Preserve the source
// locations as comments so a reader can compare each section directly.
fn copy(out: &mut String, file: &str, src: &str, ranges: &[(usize, usize)]) {
    let lines: Vec<_> = src.lines().collect();
    for &(start, end) in ranges {
        out.push_str(&format!("\n// {file} lines {start}-{end}\n"));
        for line in &lines[start - 1..end] {
            out.push_str(line);
            out.push('\n');
        }
    }
}

fn builders(root: &Path) -> Result<String> {
    let lib = pinned(
        root,
        "src/lib.rs",
        "98ac1f6945b789354f6cee188cd1f43c58dce8198064b10fdb9ae39292e71750",
    )?;
    let page = pinned(
        root,
        "src/tree_store/page_store/base.rs",
        "725f68afc23926ed3ccc308d475c1df0581261c9e22d814354ca277574f1726f",
    )?;
    let tree = pinned(
        root,
        "src/tree_store/btree_base.rs",
        "eee1fdb550b5644cd3fe64ba72daf084098d41158ba3574b7a169a102137857e",
    )?;
    let mut out = PREAMBLE.to_owned();
    // Use the original no_std panic hook and the original lifetime guard.
    copy(&mut out, "lib.rs", &lib, &[(143, 145)]);
    out.push_str(STORAGE);
    copy(&mut out, "page_store/base.rs", &page, &[(211, 221), (34, 39), (75, 78), (91, 96)]);
    out.push_str("}\n"); // impl PageNumber
    copy(
        &mut out,
        "btree_base.rs",
        &tree,
        &[
            (18, 19),
            (78, 78), // page kinds and Checksum
            (727, 735),
            (863, 872),
            (1009, 1030), // LeafBuilder
            (1166, 1322), // RawLeafBuilder
            (2031, 2040),
            (2099, 2117),
            (2131, 2180), // BranchBuilder
            (2197, 2329), // RawBranchBuilder
        ],
    );
    out.push_str("}\n}\n");
    Ok(out)
}

fn main() -> Result<()> {
    let root = env::args_os().nth(1).ok_or("expected a redb checkout path")?;
    print!("{}", builders(Path::new(&root))?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_source_drift_before_selecting_lines() {
        let root = tempfile::tempdir().unwrap();
        fs::create_dir(root.path().join("src")).unwrap();
        fs::write(root.path().join("src/lib.rs"), "pub fn other() {}").unwrap();
        let error = builders(root.path()).unwrap_err();
        assert!(error.to_string().contains("src/lib.rs differs"), "{error}");
    }
}

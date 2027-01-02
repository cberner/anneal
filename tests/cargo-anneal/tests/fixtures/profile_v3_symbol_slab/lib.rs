// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `SymbolSlab::get_pair_mut` of `raptorq`, without the reordering of symbols.
//! Upstream keeps its fields private, and so can rely on their invariant. The
//! code from `raptorq` is under the Apache License, Version 2.0 only (see
//! `THIRD_PARTY_NOTICES.md`).

pub struct SymbolSlab {
    pub data: Vec<u8>,
    pub count: usize,
    pub symbol_size: usize,
}

impl SymbolSlab {
    /// # Safety
    ///
    /// `data` must have at least `count * symbol_size` bytes.
    ///
    /// The contract in `Spec.lean` asks two more things of the caller, which
    /// Rust does not need. The model cannot follow the function without them.
    /// - No byte of `count`, `symbol_size`, and the capacity and the length of
    ///   `data` is part of a pointer.
    /// - If `data` has no buffer, its pointer has no provenance.
    pub unsafe fn get_pair_mut(&mut self, dest: usize, src: usize) -> (&mut [u8], &[u8]) {
        assert_ne!(dest, src, "dest and src must differ");
        assert!(dest < self.count, "dest out of range");
        assert!(src < self.count, "src out of range");

        let ss = self.symbol_size;
        let dest_start = dest * ss;
        let src_start = src * ss;

        // SAFETY:
        // - dest/src are in-bounds (asserts above), so both ranges are within
        //   self.data.
        // - dest != src, and every symbol range has length `ss`, so ranges do
        //   not overlap.
        // - we only create one mutable slice (dest) and one shared slice (src).
        unsafe {
            let ptr = self.data.as_mut_ptr();
            let dest_slice = core::slice::from_raw_parts_mut(ptr.add(dest_start), ss);
            let src_slice = core::slice::from_raw_parts(ptr.add(src_start), ss);
            (dest_slice, src_slice)
        }
    }
}

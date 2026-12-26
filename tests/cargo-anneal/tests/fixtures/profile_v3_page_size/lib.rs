// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

extern crate alloc;
use alloc::sync::Arc;

pub struct Storage {
    page: Arc<[u8; 4096]>,
    _index: usize,
}

impl Storage {
    #[inline(never)]
    pub fn size(&self) -> usize {
        self.page.len()
    }
}

pub fn page_size(storage: &Storage) -> usize {
    storage.size()
}

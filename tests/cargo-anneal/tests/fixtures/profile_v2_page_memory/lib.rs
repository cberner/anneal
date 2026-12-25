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

pub struct PageImpl {
    mem: Arc<[u8]>,
    page_number: u32,
}

impl PageImpl {
    pub fn memory(&self) -> &[u8] {
        &self.mem
    }

    pub fn number(&self) -> u32 {
        self.page_number
    }
}

pub fn is_leaf(page: &PageImpl) -> bool {
    page.memory()[0] == 1
}

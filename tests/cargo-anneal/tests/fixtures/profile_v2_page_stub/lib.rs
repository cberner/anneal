// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

pub struct Store {
    pub base: usize,
}

impl Store {
    pub fn page_byte(&self, n: u32) -> u8 {
        (self.base as u8).wrapping_add(n as u8)
    }
}

pub fn is_leaf(store: &Store, n: u32) -> bool {
    store.page_byte(n) == 1
}

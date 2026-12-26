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

pub struct Page {
    bytes: Arc<[u8]>,
    index: usize,
}

pub fn choose<'a>(descended: &'a Option<Page>, root: &'a Page) -> &'a Page {
    descended.as_ref().unwrap_or(root)
}

pub fn descend(p: Page) -> Option<Page> {
    Some(p)
}

pub fn transfer(p: Option<Page>) -> Option<Page> {
    p
}

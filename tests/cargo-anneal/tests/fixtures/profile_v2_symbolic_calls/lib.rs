// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

pub fn none(o: Option<usize>) -> bool {
    o.is_none()
}

pub fn twice(a: u8) -> u8 {
    a.wrapping_mul(2)
}

pub fn call(a: u8) -> u8 {
    twice(a)
}

pub fn add(a: usize, b: usize) -> usize {
    a + b
}

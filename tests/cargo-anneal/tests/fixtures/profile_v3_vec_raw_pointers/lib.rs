// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A function that returns two slices of a vector at once, which it makes from
//! the pointer to the buffer.

pub struct Slab {
    pub data: Vec<u8>,
    pub size: usize,
}

impl Slab {
    pub fn pair_mut(&mut self, i: usize, j: usize) -> (&mut [u8], &[u8]) {
        assert_ne!(i, j);
        let n = self.size;
        assert!(i * n + n <= self.data.len() && j * n + n <= self.data.len());
        let p = self.data.as_mut_ptr();
        unsafe {
            (
                core::slice::from_raw_parts_mut(p.add(i * n), n),
                core::slice::from_raw_parts(p.add(j * n), n),
            )
        }
    }
}

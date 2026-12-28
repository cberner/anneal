// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A safe function with undefined behavior for some arguments, so no proof of
//! its safety may be found.

pub fn unchecked(values: &[u8], index: usize) -> u8 {
    unsafe { *values.get_unchecked(index) }
}

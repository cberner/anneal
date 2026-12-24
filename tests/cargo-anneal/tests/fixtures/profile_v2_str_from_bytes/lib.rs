// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]
use core::mem::transmute;

/// The byte as text, if it is an ASCII character.
pub fn text(byte: &[u8; 1]) -> Option<&str> {
    if byte[0] < 0x80 { Some(unsafe { transmute::<&[u8], &str>(byte) }) } else { None }
}

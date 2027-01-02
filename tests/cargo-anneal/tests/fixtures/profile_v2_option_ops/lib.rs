// Copyright 2027 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

extern crate alloc;

use alloc::vec::Vec;

pub fn is_none(o: &Option<Vec<u8>>) -> bool {
    o.is_none()
}

pub fn as_ref(o: &Option<Vec<u8>>) -> bool {
    o.as_ref().is_some()
}

pub fn map(o: Option<u32>) -> Option<u64> {
    o.map(u64::from)
}

pub fn expect(r: Result<u32, ()>) -> u32 {
    r.expect("a value")
}

pub fn unwrap(r: Result<u32, u8>) -> u32 {
    r.unwrap()
}

pub fn from_bool(b: bool) -> u8 {
    u8::from(b)
}

fn convert<T: Into<u32>>(x: T) -> u32 {
    x.into()
}

pub fn into_same(x: u32) -> u32 {
    convert(x)
}

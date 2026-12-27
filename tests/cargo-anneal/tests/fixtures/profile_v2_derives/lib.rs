// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Derived impls on structs with a `Vec`, `Option`, `bool`, or integer field.
//! The receipt lists the `Hash` and `Debug` impls as unverified, because these
//! call back into an arbitrary hasher or formatter.

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DVec {
    pub v: Vec<u8>,
    pub n: usize,
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DOpt {
    pub v: Option<Vec<u8>>,
    pub b: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DScalar {
    pub v: u8,
}

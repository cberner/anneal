// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

// Match redb's trait path and zero-copy decoder so the standalone and
// pinned captures exercise the same proof.
pub mod types {
    pub trait Value {
        type SelfType<'a>
        where
            Self: 'a;

        fn from_bytes<'a>(data: &'a [u8]) -> Self::SelfType<'a>
        where
            Self: 'a;
    }

    impl Value for &[u8] {
        type SelfType<'a>
            = &'a [u8]
        where
            Self: 'a;

        fn from_bytes<'a>(data: &'a [u8]) -> &'a [u8]
        where
            Self: 'a,
        {
            data
        }
    }
}

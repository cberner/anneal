// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The byte order of the capture target, in which the byte image of a constant
//! holds its scalars.

use std::cell::Cell;

/// `Trusted.MirSemantics.TargetEndian`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetEndian {
    Little,
    Big,
}

thread_local! {
    static CURRENT: Cell<TargetEndian> = const { Cell::new(TargetEndian::Little) };
}

impl TargetEndian {
    /// The byte order in effect on this thread, [`Self::Little`] outside
    /// [`with_target_endian`]. `capture::lowering::collect` enters that of the
    /// compiler session. Family capture admits only a little-endian target.
    pub fn current() -> Self {
        CURRENT.with(Cell::get)
    }

    /// The unsigned value of at most 16 `bytes`, as
    /// `Trusted.MirSemantics.decodeUInt` and `read_target_uint` read it:
    /// "source.read_exact(&mut buf[..source.len()])?;
    /// Ok(u128::from_le_bytes(buf))" for `Endian::Little` and
    /// "source.read_exact(&mut buf[16 - source.len()..])?;
    /// Ok(u128::from_be_bytes(buf))" for `Endian::Big`.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/mod.rs#L584-L601
    pub fn decode_uint(self, bytes: &[u8]) -> u128 {
        let mut buf = [0; 16];
        match self {
            Self::Little => {
                buf[..bytes.len()].copy_from_slice(bytes);
                u128::from_le_bytes(buf)
            }
            Self::Big => {
                buf[16 - bytes.len()..].copy_from_slice(bytes);
                u128::from_be_bytes(buf)
            }
        }
    }
}

/// Run `f` with [`TargetEndian::current`] set to `endian`, restoring the
/// previous byte order on normal return or unwind.
pub fn with_target_endian<R>(endian: TargetEndian, f: impl FnOnce() -> R) -> R {
    struct ResetGuard(TargetEndian);
    impl Drop for ResetGuard {
        fn drop(&mut self) {
            CURRENT.with(|cell| cell.set(self.0));
        }
    }
    let _guard = ResetGuard(CURRENT.with(|cell| cell.replace(endian)));
    f()
}

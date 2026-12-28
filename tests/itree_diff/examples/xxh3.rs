// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Replay proofs about captures of XXH3.
//!
//! For xxh3 4123acc32593a33559c55ed2018a67277ceb3381 or its soft-float
//! fix 0c09e3ec1a6072768dfe9a5f4064024b22ce2ed1, use `--hash` to replay
//! the four public hash proofs for a target. For
//! `--target=aarch64-unknown-none-softfloat` only, the replay applies
//! the exact cfg fix to a temporary copy of the earlier source and checks
//! its digest. Use `--short` to check all four functions on slices
//! of up to 240 bytes across every
//! build for the target, including every pair of x86 detector answers.
//! Use `--matrix DIR` for concrete comparisons including longer inputs.
//!
//! The following modes retain the two-entry API and its exact source pin.
//!
//! Use an offline checkout of https://github.com/cberner/xxh3 at
//! 673e605d8104278e44117598d8754113f8156aa4. From the Anneal root, run
//! `cargo run --locked -p anneal-itree-diff --example xxh3 -- /path/to/xxh3`
//! with the pinned Rust and Lean toolchains on x86_64 Linux. This replays x86
//! array loads, array stores and stripes on the whole crate. After the
//! checkout path, append one of these for other proofs:
//!
//! - `--word` selects only `xxh3::mul128_and_xor` and proves the result
//!   against its emitted program with WordProof.
//! - `--hash` checks the modules under `tests/xxh3/hash` that run the hash
//!   functions of the whole crate on every valid query. Constants such as
//!   `HASH_PROOFS` and `NEON_PROOFS` list the ones that state results for each
//!   target. For x86 it also captures the three builds of `--no-std` and
//!   proves their results. For aarch64 it does the same for the build without
//!   the std feature.
//! - `--scalar` selects the 32 functions that use no vector registers and
//!   checks the modules of `SCALAR_PROOFS`, from the same directory.
//! - `--no-std` and one of `baseline`, `avx2` and `avx512f` captures the crate
//!   without the std feature, built with that x86 target feature. There the
//!   choice of the backend is made at compile time. The proof runs the two
//!   seeded hash functions up to the call that the build selects, for all
//!   inputs, and checks that the recorded feature covers it.
//!
//! `--target=aarch64-unknown-linux-gnu` captures `--word`, `--scalar` or
//! `--hash` for that target. It needs the target's standard library in the
//! pinned Rust toolchain. The captures of `--word` for the two targets differ
//! only in the `target` field of the program, which each run checks, and both
//! replay the same proofs. So do those of `--scalar`. The whole crate selects
//! its NEON functions instead of the x86 ones.
//!
//! `--target=x86_64-unknown-linux-musl`, `--target=x86_64-pc-windows-msvc` and
//! `--target=x86_64-apple-darwin` work in every mode, with the target's
//! standard library in the pinned Rust toolchain (`rustup target add`). Each
//! capture for one of them is the one for `x86_64-unknown-linux-gnu` except for
//! the `target` field, which each run checks. So the CPU feature detection, the
//! recorded target features and the panic strategy are the same, and all proofs
//! for the GNU target replay on it unchanged.
//!
//! `--target=riscv64gc-unknown-linux-gnu` captures `--word`, `--scalar` or
//! `--hash` with the target's standard library. The captures of `--word` and
//! `--scalar` are again the ones for `x86_64-unknown-linux-gnu` except for the
//! `target` field. The crate has no vector code for this target, so its public
//! functions detect no CPU feature and call the generic code for long inputs.
//! For the same reason the build without the std feature is the same program,
//! which `--hash` captures too and compares.
//!
//! `--target=aarch64-linux-android` works with `--hash`. Install the standard
//! library of the target with `rustup target add`. Its two captures are those
//! for `aarch64-unknown-linux-gnu` except for the `target` field, which each
//! run checks. The proofs of `NEON_PROOFS` replay on them unchanged, and the
//! modules of `ANDROID_PROOFS` state the results for the target.
//!
//! The same holds for `--target=aarch64-apple-darwin` and `APPLE_ARM64_PROOFS`.
//! It also holds for `--target=aarch64-pc-windows-msvc` and
//! `WINDOWS_ARM64_PROOFS`.
//!
//! `--target=aarch64_be-unknown-linux-gnu` captures `--hash` for that
//! big-endian target, for which the crate compiles only its generic functions.
//! The trusted Lean files are the same as for every other target. The theory
//! and the proofs are compiled again with the byte order of the target. The
//! build without the std feature is the same program, which `--hash` captures
//! too and compares.
//!
//! Rust ships no standard library for `aarch64_be-unknown-linux-gnu`. To build
//! one, copy the sysroot of the pinned nightly toolchain with its `rust-src`
//! component. For an empty `no_std` library with `panic = "abort"`, run `cargo
//! build --release -Zbuild-std=std,panic_abort --target
//! aarch64_be-unknown-linux-gnu`. Copy the `.rlib` and `.rmeta` files of the
//! standard library from its `deps` directory to
//! `lib/rustlib/aarch64_be-unknown-linux-gnu/lib` of the sysroot, and set
//! `ANNEAL_SYSROOT` to that sysroot. For `aarch64-unknown-linux-gnu`, a library
//! built like this gives the same three captures as the one that Rust ships.
//!
//! `--target=aarch64-unknown-none-softfloat` captures `--hash` for that
//! bare-metal target, without the std feature and with the target's `core`
//! (`rustup target add`). Its ABI excludes NEON, but the crate still compiles
//! its NEON functions, and capture refuses to translate them. The capture
//! therefore selects the functions in `SCALAR` and the two public ones. It
//! records the two NEON functions that these name behind
//! `cfg!(target_feature = "neon")` as stubs, without a body. The proofs also
//! show that no run of a public function calls one.
//!
//! `--target=armv7-unknown-linux-gnueabihf` captures `--scalar` or `--hash`
//! for a target with 32-bit pointers, with the target's standard library
//! (`rustup target add`). The trusted Lean files are the same as for every
//! other target. The theory and the proofs are compiled again with the data
//! layout of the target, and the proofs first get the changes that
//! `PTR32_WORDS` and `hash/Ptr32.patch` describe. The crate has no vector code
//! for 32-bit Arm, so its public functions detect no CPU feature and call the
//! generic code for long inputs on every processor, with or without NEON. For
//! the same reason the build without the std feature is the same program, which
//! `--hash` captures too and compares.
//!
//! `--target=s390x-unknown-linux-gnu` captures `--hash` for a big-endian
//! target with 64-bit pointers and 8-byte alignment of `u128`, with the
//! target's standard library (`rustup target add`). This capture differs from
//! the one for aarch64_be only in the machine that it names, and gets the same
//! proofs. The theory and the proofs are compiled again with the byte order and
//! the alignments of the target.
//!
//! `--target=powerpc-unknown-linux-gnu` captures `--hash` for a big-endian
//! target with 32-bit pointers, with the target's standard library
//! (`rustup target add`). It gets the big-endian proofs with the changes for
//! 32-bit pointers.
//!
//! `--target=thumbv6m-none-eabi` captures `--hash` only. This bare-metal target
//! has no std, so there is one build, without the std feature. It is compiled
//! with `panic=abort`, the default of the target. Each run checks that the
//! capture is the recorded one for armv7 except for the name of the target, the
//! panic strategy, and calls that say they do not unwind. All proofs for armv7
//! replay on it.
//!
//! `--target=wasm32-unknown-unknown` captures `--hash` only, with the target's
//! standard library (`rustup target add`). The builds with and without the std
//! feature are the same program, as for armv7. They too are compiled with
//! `panic=abort` and compared with the capture for armv7. The data layouts
//! differ only in the alignment of `u128`, so the proofs for armv7 are compiled
//! again with the layout of wasm32.
//!
//! `--target=msp430-none-elf` captures `--hash` only, for a target with 16-bit
//! pointers. There are no proofs for `--scalar` alone. The build has no std and
//! `panic=abort`, as for thumbv6m. The proofs for 32-bit pointers get the words
//! of `PTR16_WORDS` and the changes of `hash/Ptr16.patch`. The pinned toolchain
//! has no library for this target. To make one, copy the sysroot, build `core`
//! from the rust-src component with
//! `cargo build -p xxh3 -Zbuild-std=core --release --no-default-features` and
//! this target in the xxh3 checkout, copy the `.rlib` and `.rmeta` files of
//! `core` and `compiler_builtins` from `target/msp430-none-elf/release/deps` to
//! `lib/rustlib/msp430-none-elf/lib` of the copy, and set `ANNEAL_SYSROOT` to
//! the copy.
//!
//! `--target=i686-unknown-linux-gnu --hash` captures the x86 backends with
//! 32-bit pointers, with the target's standard library (`rustup target add`).
//! It replays the same results as for x86_64, changed as for armv7, on the
//! build with the std feature and on the three without it, and those of
//! `target_proofs`. `--target=x86_64-unknown-linux-gnux32 --hash` does the same
//! for x32, which has the architecture of x86_64 and 32-bit pointers.
//!
//! `--target=aarch64-unknown-linux-gnu_ilp32 --hash` captures the NEON backend
//! with 32-bit pointers, in the builds with and without the std feature, and
//! replays `NEON_PROOFS`, changed in the same way. The target is tier 3, so
//! `rustup` has no standard library for it. Build one in any library crate,
//! with the pinned toolchain and its `rust-src` component:
//!
//! ```sh
//! cargo build --release -Zbuild-std=std,panic_abort \
//!     --target aarch64-unknown-linux-gnu_ilp32
//! ```
//!
//! Copy the `*.rlib` and `*.rmeta` files from the directory `deps` of that
//! build to `lib/rustlib/aarch64-unknown-linux-gnu_ilp32/lib` in a copy of the
//! toolchain, and name that copy with `ANNEAL_SYSROOT`.
//!
//! The proofs of `--hash` and `--scalar` take about half an hour of
//! processor time, on up to three cores, and up to 4 GB of memory for one
//! module. The limits of these modes are therefore higher than those of the
//! others.
//!
//! Only the two pinned Rust files are staged. Only the three builds of
//! `--no-std`, the second one of `--hash` for riscv64, armv7, s390x, powerpc,
//! wasm32 or an aarch64 target, big-endian or not, and those for the soft-float
//! target, thumbv6m and msp430 lack the std feature. Every capture has one
//! module so body indices remain stable. Check the entire generated Lean file
//! before running any proofs. No external build scripts, prebuilt proofs or
//! object files from xxh3 are used.

use std::{
    collections::HashSet,
    env, fs,
    num::NonZero,
    path::{Path, PathBuf},
    sync::{Condvar, Mutex},
    thread,
};

use anneal_itree_diff::{
    lean_trace_runner::{
        LeanTraceSession, build_capture_invocation_with_env, build_lean_invocation_with_env,
        expected_base_olean_rel_paths,
    },
    resolve_default_cache_root,
    rustc_runner::run_supervised_with_prefix,
    workspace_anneal_root,
};
use anneal_testkit::{Invocation, Termination};
use sha2::{Digest, Sha256};

#[cfg(test)]
#[path = "xxh3/layouts.rs"]
mod layouts;

const X86_64: &str = "x86_64-unknown-linux-gnu";
const AARCH64: &str = "aarch64-unknown-linux-gnu";
const X86_64_MUSL: &str = "x86_64-unknown-linux-musl";
const X86_64_MSVC: &str = "x86_64-pc-windows-msvc";
const RISCV64: &str = "riscv64gc-unknown-linux-gnu";
const X86_64_DARWIN: &str = "x86_64-apple-darwin";
const ANDROID: &str = "aarch64-linux-android";
const APPLE_ARM64: &str = "aarch64-apple-darwin";
const WINDOWS_ARM64: &str = "aarch64-pc-windows-msvc";
const AARCH64_BE: &str = "aarch64_be-unknown-linux-gnu";
const AARCH64_SOFTFLOAT: &str = "aarch64-unknown-none-softfloat";
const ARMV7: &str = "armv7-unknown-linux-gnueabihf";
const S390X: &str = "s390x-unknown-linux-gnu";
const POWERPC: &str = "powerpc-unknown-linux-gnu";
const THUMBV6M: &str = "thumbv6m-none-eabi";
const WASM32: &str = "wasm32-unknown-unknown";
const MSP430: &str = "msp430-none-elf";
const I686: &str = "i686-unknown-linux-gnu";
const X32: &str = "x86_64-unknown-linux-gnux32";
const ILP32: &str = "aarch64-unknown-linux-gnu_ilp32";

/// The scalar hash paths and the helpers they call, in source order. None of
/// them detects a CPU feature or uses a vector intrinsic.
const SCALAR: [&str; 32] = [
    "secret_window",
    "get_u32",
    "get_u64",
    "xxh64_avalanche",
    "xxh3_avalanche",
    "merge_accumulators",
    "scramble_accumulators_generic",
    "xorshift",
    "rrmxmx",
    "mul128_and_xor",
    "mix16",
    "mix32",
    "gen_secret_generic",
    "accumulate_stripe_generic",
    "hash64_0",
    "hash64_1to3",
    "hash64_4to8",
    "hash64_9to16",
    "hash64_0to16",
    "hash64_17to128",
    "hash64_129to240",
    "hash64_0to240",
    "hash64_large_generic",
    "hash128_0",
    "hash128_1to3",
    "hash128_4to8",
    "hash128_9to16",
    "hash128_0to16",
    "hash128_17to128",
    "hash128_129to240",
    "hash128_0to240",
    "hash128_large_generic",
];

/// The public functions, and the NEON functions that they call where the build
/// enables NEON.
const PUBLIC: [&str; 2] = ["hash64_with_seed", "hash128_with_seed"];
const PUBLIC_NEON: [&str; 2] = ["hash64_large_neon", "hash128_large_neon"];

/// The modules under `tests/xxh3/hash` that state results of `--hash` for the
/// x86 targets.
const HASH_PROOFS: &[&str] = &[
    "Result.ScalarTotal",
    "Result.Reference",
    "Result.Windows",
    "Result.Avx2",
    "Result.Avx512",
    "Result.NoStd",
    "Result.Public",
    "Result.Dispatch",
];

/// Those for aarch64.
const NEON_PROOFS: &[&str] = &[
    "Result.NeonWindows",
    "Result.Neon",
    "Result.NeonPublic",
    "Result.NeonDispatch",
    "Result.NeonNoStd",
];

/// Those for a target without vector code in the crate.
const GENERIC_PROOFS: &[&str] = &["Result.GenericPublic", "Result.GenericDispatch"];

/// Those for aarch64-linux-android. They import all of `NEON_PROOFS`.
const ANDROID_PROOFS: &[&str] = &["Result.Android"];

/// Those for aarch64-apple-darwin. They import all of `NEON_PROOFS`.
const APPLE_ARM64_PROOFS: &[&str] = &["Result.AppleArm64"];

/// Those for aarch64-pc-windows-msvc. They import all of `NEON_PROOFS`.
const WINDOWS_ARM64_PROOFS: &[&str] = &["Result.WindowsArm64"];

/// Those for a target with pointers of 32 or 16 bits and no vector code in the
/// crate.
const PTR32_PROOFS: &[&str] =
    &["Result.GenericPublic", "Result.GenericDispatch", "Result.Ptr32Public"];

/// Further ones of `--hash` for a single target. For i686 they state which
/// inputs are valid with 32-bit pointers, which bytes each vector load and
/// store moves, and the target with its layout.
fn target_proofs(target: &str) -> &'static [&'static str] {
    match target {
        THUMBV6M => &["Result.Aligned"],
        WASM32 => &["Result.LinearMemory"],
        MSP430 => &["Result.SmallProducts"],
        I686 => &["Result.Ptr32Domain", "Result.Transfers", "Result.I686"],
        X32 => &["Result.Ptr32Domain", "Result.Transfers", "Result.X32"],
        ILP32 => &["Result.Ptr32Domain", "Result.NeonTransfers", "Result.Ilp32"],
        _ => &[],
    }
}

/// Those that need only the functions in `SCALAR`, for every target.
const SCALAR_PROOFS: &[&str] = &["Result.ScalarSelection"];

/// Those for a big-endian target, where the crate has only its generic code.
const BIG_ENDIAN_PROOFS: &[&str] =
    &["Result.GenericPublic", "Result.GenericDispatch", "Result.NoVectors", "Result.Helpers"];

/// Those for a big-endian target with 32-bit pointers.
const BIG_ENDIAN_PTR32_PROOFS: &[&str] = &[
    "Result.GenericPublic",
    "Result.GenericDispatch",
    "Result.Ptr32Public",
    "Result.NoVectors",
    "Result.Helpers",
];

/// Those for soft-float `aarch64`, where the NEON functions are stubs.
const SOFTFLOAT_PROOFS: &[&str] = &["Result.Softfloat", "Result.GenericDispatch"];

/// The directories of `tests/xxh3/hash` that hold the modules for `target`. The
/// first one with a module provides it. The others read and write memory in
/// little-endian order, and `AnyEndian` has the ones that hold for both.
fn template_dirs(target: &str) -> &'static [&'static str] {
    match target {
        AARCH64_BE => &["AnyEndian", ""],
        S390X => &["AnyEndian", ""],
        POWERPC => &["AnyEndian", ""],
        _ => &[""],
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Stripes,
    Word,
    Scalar,
    Hash,
    FourHash,
    Short,
    NoStd(Build),
}

/// How the crate is built.
#[derive(Clone, Copy, PartialEq)]
enum Build {
    Std,
    Baseline,
    Avx2,
    Avx512f,
}

impl Build {
    fn target_feature(self) -> Option<&'static str> {
        match self {
            Self::Std | Self::Baseline => None,
            Self::Avx2 => Some("avx2"),
            Self::Avx512f => Some("avx512f"),
        }
    }

    /// The Lean module that `--hash` gives the capture.
    fn module(self) -> &'static str {
        match self {
            Self::Std => "Captured",
            Self::Baseline => "NoStdBaseline",
            Self::Avx2 => "NoStdAvx2",
            Self::Avx512f => "NoStdAvx512f",
        }
    }
}

/// The SHA-256 of the whole generated `Captured.lean`.
fn fingerprint(mode: Mode, build: Build, target: &str) -> &'static str {
    match (mode, build, target) {
        (Mode::FourHash | Mode::Short, _, _) => matrix::four_entry_fingerprint(target, build),
        (Mode::Word, _, X86_64) => {
            "5b89ab9ab46978795b8cd9dfc931a854087d152fccfaa38a3291850fce89b26f"
        }
        (Mode::Word, _, AARCH64) => {
            "cd8f924f2d059a0bf0e4271829037add58bb3cacf04f4f397be7cd23392cc982"
        }
        (Mode::Scalar, _, X86_64) => {
            "890e65f83111969082490910e0b9defb96e1663527ffb2e455826f2257c1bab7"
        }
        (Mode::Scalar, _, AARCH64) => {
            "6b6a6b3828415248bce1a68e2d41016bc8752783a717ba3098a52336e11b08a5"
        }
        (_, Build::Std, X86_64) => {
            "cc23850a83816a17907b1da12ef80dd877643363caa822758ad7880bfaf382f9"
        }
        (_, Build::Baseline, X86_64) => {
            "dd6f0bab4052c08aa923b2b20a98613622d5c567f50bdb2fbdd40bd7d15f0ed8"
        }
        (_, Build::Avx2, X86_64) => {
            "135464c005b86b5e8b16e726a74778ba59ab4683cbba1a16b22fd18e78e5cb71"
        }
        (_, Build::Avx512f, X86_64) => {
            "e49517f40afc8622e3b5dd62f152d4c576e8b95ec2b2bbe811b8bf32d2471556"
        }
        (Mode::Hash, Build::Std, AARCH64) => {
            "c7ae609d1455f9d8c80f286f1cf1528f157baadf5910ebc238a6193631f1665d"
        }
        (Mode::Hash, Build::Baseline, AARCH64) => {
            "c2db6df5d98fcebe2d2c248f0bf2d2d0d0e7fe259dc071637a52695f3ec5fb61"
        }
        (Mode::Word, _, X86_64_MUSL) => {
            "6706251df8df5ad30fd4df466a772fba536d21254b1a3808bdeb80935bce185c"
        }
        (Mode::Scalar, _, X86_64_MUSL) => {
            "65ae9f4076735f5af1b9234fc9e8f4c6c25705139776a2d4f1f31978c43a54b7"
        }
        (_, Build::Std, X86_64_MUSL) => {
            "ba92637a2968fd41582dc33fb6786f6683b0c45417ee3ad5cee4f21383e6674d"
        }
        (_, Build::Baseline, X86_64_MUSL) => {
            "131a4a0e8a853063150b885fca5925db56415c13f0d033e7a2b0e25a56b459fc"
        }
        (_, Build::Avx2, X86_64_MUSL) => {
            "da0ec49282bf05a773dd81ada5586c9c2e460f816f3c7ef999cd65dbca215999"
        }
        (_, Build::Avx512f, X86_64_MUSL) => {
            "ce616a55e2d23d279a2e970bd677f05d3cbb0cd4a0c2dc276a92866f6b45a110"
        }
        (Mode::Word, _, X86_64_MSVC) => {
            "b6ac6ba32da1cf9760868288863a243bbbe1da8671845024a8db480e37ca5d5e"
        }
        (Mode::Scalar, _, X86_64_MSVC) => {
            "9b74f3c62d89234b02ff80a94db211691a27325fd42e97a817ea3cc92aa28bb6"
        }
        (_, Build::Std, X86_64_MSVC) => {
            "7d0a86a98f7f3bd88bcc9ff0c9d2abdb357bfa74c00a1d585c71223be3e3cfc7"
        }
        (_, Build::Baseline, X86_64_MSVC) => {
            "0e5a4f2ffef70930e45b348a8099c19ff8e1bda9003879348aaef21432ade0c3"
        }
        (_, Build::Avx2, X86_64_MSVC) => {
            "5af03c838b4358238b0fb0bc014bf7bfaebf6113ca80c470f8e438293199de86"
        }
        (_, Build::Avx512f, X86_64_MSVC) => {
            "dccd1ed7c6262ef91af5bb3ab9e28f33dc0d4dfb90135c596ff63358a32e5231"
        }
        (Mode::Word, _, RISCV64) => {
            "63be941d6d01652d9bbef74da1eb929ba1106aaae7c5c5c5396c20999ac21c28"
        }
        (Mode::Scalar, _, RISCV64) => {
            "21af6e9d0acea78c05014dd97e402d44b3a6275e8ded1925e627f52b764639bd"
        }
        (Mode::Hash, Build::Std | Build::Baseline, RISCV64) => {
            "e2da39650b2ebd619a841c6ac941fe3519f1b9602b56d26e1f198f4cb2f842f0"
        }
        (Mode::Word, _, X86_64_DARWIN) => {
            "f273ac2a604daeca1886173d978d9f89947347d880ebc1e035ad75531b5f8864"
        }
        (Mode::Scalar, _, X86_64_DARWIN) => {
            "c39f159882589ffa1b93996c075402c628aa4838bf043e64acda588477a5c43c"
        }
        (_, Build::Std, X86_64_DARWIN) => {
            "133be08f03cc2fbc0ebae27d103223a4d37f9cc5580bf6b1cfd54fe99796c9c8"
        }
        (_, Build::Baseline, X86_64_DARWIN) => {
            "56347792c4c9886c3b6d1fbc19b8399a363316cda3afeec5f8b220505dab0d16"
        }
        (_, Build::Avx2, X86_64_DARWIN) => {
            "1943d2ab9cbe215ec0f4f8af9f25fb4ee48bf850a10cbd828cd634c4ca37ee28"
        }
        (_, Build::Avx512f, X86_64_DARWIN) => {
            "b0ca6a37bd4d9e571e9d3df86f34e20a41d8cd55311e89c5a1ebf765aa0d3cef"
        }
        (Mode::Hash, Build::Std, ANDROID) => {
            "ac745d34a840bbb42db02600a091ea450440fe99e2882ff8105a746bbb53a4a3"
        }
        (Mode::Hash, Build::Baseline, ANDROID) => {
            "33a1265ecf0b8c535f2e855b14a666c89a3a9ab11ab9776b9a2816162a8d9f70"
        }
        (_, _, ANDROID) => panic!("{target} needs --hash"),
        (Mode::Hash, Build::Std, APPLE_ARM64) => {
            "5ad93614396ba9d0526bd7f3d9da19db2a9bc5f3fcd2cbf8c7adadd3ee98582c"
        }
        (Mode::Hash, Build::Baseline, APPLE_ARM64) => {
            "cd57455ff176439bbccdee0d3c6bab5f710884c17852b3da0f426151cbb84842"
        }
        (_, _, APPLE_ARM64) => panic!("{target} needs --hash"),
        (Mode::Hash, Build::Std, WINDOWS_ARM64) => {
            "bc88a679962546a1086b83d8ea4cdc0b835735536aa7b5ca68712014db1199f8"
        }
        (Mode::Hash, Build::Baseline, WINDOWS_ARM64) => {
            "0d16537a5d75b0d6f22aafa4890dcbd5fed8c4b0794ebd0b30fc0f150f6733da"
        }
        (_, _, WINDOWS_ARM64) => panic!("{target} needs --hash"),
        (Mode::Hash, Build::Std | Build::Baseline, AARCH64_BE) => {
            "dfaab176556e87a22fcbdfa0c6bee98e982f8ff7a1e47a41d066f333549b56b5"
        }
        (_, _, AARCH64_BE) => panic!("{AARCH64_BE} needs --hash"),
        (Mode::Hash, Build::Baseline, AARCH64_SOFTFLOAT) => {
            "4d07084354ad8d407e732277eaac7c78be0245453bc352cb7be868c59e3ec7a0"
        }
        (_, _, AARCH64_SOFTFLOAT) => panic!("{AARCH64_SOFTFLOAT} needs --hash"),
        (Mode::Scalar, _, ARMV7) => {
            "93b4933e31873cebfb09fb0fc437eace915b40c7df379316fc139b04b11de2fb"
        }
        (Mode::Hash, Build::Std | Build::Baseline, ARMV7) => {
            "6f3941a4e23cfa50b7bd2b206d50cda7f3c1111f0b297ba208cb064a18ee1c64"
        }
        (Mode::Hash, Build::Std | Build::Baseline, S390X) => {
            "f14073c97bd496dfa1037c3be9ba89e74080be86827c6770573052432fc6c9b9"
        }
        (Mode::Hash, Build::Std | Build::Baseline, POWERPC) => {
            "85f32d5bf8dc857bb9a6d5817a662b3543afdc290b537dbf029981d88b1e91b6"
        }
        (Mode::Hash, Build::Baseline, THUMBV6M) => {
            "0361790c04497ec7210a7dd145b790aadf6ce75c8c0eaed5372b73268cc6c113"
        }
        (Mode::Hash, Build::Std | Build::Baseline, WASM32) => {
            "41dc5c8de1d8a70c80b621f50f9838f2e7ad830dd9f58531b76391eefde41b69"
        }
        (Mode::Hash, Build::Baseline, MSP430) => {
            "a8344f6c160d8068070c2c33e5bc5c70f92e4c9163260ad4ff5bab3c03010996"
        }
        (Mode::Hash, Build::Std, I686) => {
            "dcf1f8b733a8108fa8b18a019ec74154c879a5a79bbeb57f22eb573249d289d1"
        }
        (Mode::Hash, Build::Baseline, I686) => {
            "3c32d14558e54ecec0e42e22b051a9903969ded6dc66525e21dec2452165171b"
        }
        (Mode::Hash, Build::Avx2, I686) => {
            "13b7a326849a9b65ef01526e6937d632b5c188a3afdb2da8a1f871236dfb87c6"
        }
        (Mode::Hash, Build::Avx512f, I686) => {
            "af049dc23973c8bc8831d51f298d9d531178586374450515548f626413634268"
        }
        (Mode::Hash, Build::Std, X32) => {
            "22086d3b284cc59715c803831c1e9176afe19442696c4826f01f11f6ae2c834b"
        }
        (Mode::Hash, Build::Baseline, X32) => {
            "d60c888294dc17ec96172004cf0fb400bc20d14aa0242ac083d6de16cd569171"
        }
        (Mode::Hash, Build::Avx2, X32) => {
            "73c55859fc1f975f9c3c004d6ad382495c7f3714fb43fa8d9c8f6eb28d1488a6"
        }
        (Mode::Hash, Build::Avx512f, X32) => {
            "282b359856f62e11c72d23d37630a98b08527cfbcea0ac1fc83ff3d5d7d43102"
        }
        (Mode::Hash, Build::Std, ILP32) => {
            "1e3afae0aced5195935319b56f59e9b594a074bd42da2402fb433de81b5819a0"
        }
        (Mode::Hash, Build::Baseline, ILP32) => {
            "b043a7ca61ee9d3b4e2580ef41bb517abf4b63c1ada59efd87e8fdc9a5cb7eca"
        }
        _ => panic!("no such capture for {target}"),
    }
}

fn pinned(path: &Path, expected: &str) -> Vec<u8> {
    let bytes = fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    assert_eq!(format!("{:x}", Sha256::digest(&bytes)), expected, "{}", path.display());
    bytes
}

fn execute(inv: &Invocation, dir: &Path, seconds: u64) -> Result<(), String> {
    let out = run_supervised_with_prefix("anneal-xxh3-", inv, Some(dir), seconds)
        .map_err(|e| e.to_string())?;
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    if !matches!(out.termination, Termination::Exited(s) if s.success()) {
        return Err(format!("{}\n{stdout}{stderr}", out.termination.describe()));
    }
    // Lean only warns about a proof with a gap.
    if stdout.contains("declaration uses `sorry`") {
        return Err(format!("a proof is incomplete\n{stdout}"));
    }
    print!("{stdout}");
    eprint!("{stderr}");
    Ok(())
}

fn run(inv: &Invocation, dir: &Path) {
    execute(inv, dir, 300).unwrap_or_else(|e| panic!("{e}"));
}

/// Whether the crate asks the processor for AVX2 and AVX-512F on this target.
/// `--hash` then replays [`HASH_PROOFS`], which cover every answer and the
/// builds of `--no-std`.
fn detects_x86_features(target: &str) -> bool {
    matches!(target, X86_64 | X86_64_MUSL | X86_64_MSVC | X86_64_DARWIN | I686 | X32)
}

/// The constructor of `Trusted.MirAst.CaptureTarget` that a capture names.
fn constructor(target: &str) -> &'static str {
    match target {
        X86_64 => "x86_64UnknownLinuxGnu",
        AARCH64 => "aarch64UnknownLinuxGnu",
        X86_64_MUSL => "x86_64UnknownLinuxMusl",
        X86_64_MSVC => "x86_64PcWindowsMsvc",
        RISCV64 => "riscv64gcUnknownLinuxGnu",
        X86_64_DARWIN => "x86_64AppleDarwin",
        ANDROID => "aarch64LinuxAndroid",
        APPLE_ARM64 => "aarch64AppleDarwin",
        WINDOWS_ARM64 => "aarch64PcWindowsMsvc",
        AARCH64_BE => "aarch64BeUnknownLinuxGnu",
        AARCH64_SOFTFLOAT => "aarch64UnknownNoneSoftfloat",
        ARMV7 => "armv7UnknownLinuxGnueabihf",
        S390X => "s390xUnknownLinuxGnu",
        POWERPC => "powerpcUnknownLinuxGnu",
        THUMBV6M => "thumbv6mNoneEabi",
        WASM32 => "wasm32UnknownUnknown",
        MSP430 => "msp430NoneElf",
        I686 => "i686UnknownLinuxGnu",
        X32 => "x86_64UnknownLinuxGnux32",
        ILP32 => "aarch64UnknownLinuxGnuIlp32",
        _ => panic!("unexpected target {target}"),
    }
}

/// The width of a pointer on the target.
fn pointer_bits(target: &str) -> u32 {
    match target {
        ARMV7 => 32,
        POWERPC => 32,
        THUMBV6M => 32,
        WASM32 => 32,
        MSP430 => 16,
        I686 => 32,
        X32 => 32,
        ILP32 => 32,
        _ => 64,
    }
}

/// The instances that describe a target for which the default instances at the
/// end of `Trusted.MirSemantics.Boundary` are wrong. [`collect`] then compiles
/// the theory and the proofs with these instead. It compiles `trusted/lean`
/// once, from the same text for every target.
fn instances(target: &str) -> &'static [&'static str] {
    match target {
        AARCH64_BE => &["Trusted.MirSemantics.bigEndian"],
        ARMV7 => &["Trusted.MirAst.arm32Layout"],
        S390X => &["Trusted.MirSemantics.bigEndian", "Trusted.MirAst.s390xLayout"],
        POWERPC => &["Trusted.MirSemantics.bigEndian", "Trusted.MirAst.arm32Layout"],
        THUMBV6M => &["Trusted.MirAst.arm32Layout"],
        WASM32 => &["Trusted.MirAst.ilp32Layout"],
        MSP430 => &["Trusted.MirAst.msp430Layout"],
        I686 => &["Trusted.MirAst.i686Layout"],
        X32 => &["Trusted.MirAst.ilp32Layout"],
        ILP32 => &["Trusted.MirAst.ilp32Layout"],
        _ => &[],
    }
}

/// The module that declares [`instances`]. Lean tries the later of two
/// instances first, and this module comes after the one with the default.
const TARGET_LAYOUT: &str = "TargetLayout";

fn target_layout(target: &str) -> String {
    let instances: String =
        instances(target).iter().map(|i| format!("attribute [instance] {i}\n")).collect();
    format!(
        "module\nprelude\npublic import Trusted.MirSemantics.Boundary\n\
         @[expose] public section\n{instances}end\n"
    )
}

/// What 32-bit pointers change throughout the proofs: `usize` and lengths stay
/// below `2 ^ 32` and `2 ^ 31`, and `u64` has the alignment that
/// `Exec/WordAlign` reads from the layout.
const PTR32_WORDS: [(&str, &str); 6] = [
    ("18446744073709551616", "4294967296"),
    ("9223372036854775808", "2147483648"),
    ("1152921504606846976", "268435456"),
    ("2 ^ 63", "2 ^ 31"),
    ("pointerWidthBits 64", "pointerWidthBits 32"),
    ("3 ≤ al", "wordAlign ≤ al"),
];

/// The words of [`PTR32_WORDS`] and `hash/Ptr32.patch` that 16-bit pointers
/// change again.
const PTR16_WORDS: [(&str, &str); 6] = [
    ("4294967296", "65536"),
    ("2147483648", "32768"),
    ("268435456", "4096"),
    ("2 ^ 31", "2 ^ 15"),
    ("pointerWidthBits 32", "pointerWidthBits 16"),
    ("BelowV2 32", "BelowV2 16"),
];

/// Rewrite the proof `file` for pointers of `bits` bits, which is 32 or 16. The
/// patches are in `templates`, the directory of the template. This changes
/// proofs only: Lean checks the result, and the statements about a capture are
/// those of its `Result` module.
fn with_narrow_pointers(file: &str, mut text: String, bits: u32, templates: &Path) -> String {
    let words = |mut text: String| {
        for (old, new) in PTR16_WORDS.iter().filter(|_| bits == 16) {
            text = text.replace(old, new);
        }
        text
    };
    let patch = |name| fs::read_to_string(templates.join(name)).unwrap();
    for (old, new) in PTR32_WORDS {
        text = text.replace(old, &words(new.to_owned()));
    }
    text = patched(file, text, &words(patch("Ptr32.patch")));
    if bits == 16 { patched(file, text, &patch("Ptr16.patch")) } else { text }
}

/// Apply the part of `patch` for `file`. It is a unified diff, and every hunk
/// must find its old lines exactly once.
fn patched(file: &str, mut text: String, patch: &str) -> String {
    let Some((_, rest)) = patch.split_once(&format!("\n+++ b/{file}\n")) else { return text };
    let part = rest.split_once("\n--- a/").map_or(rest, |(part, _)| part);
    for hunk in part.trim_end_matches('\n').split("@@\n").skip(1) {
        let (mut old, mut new) = (String::from("\n"), String::from("\n"));
        for line in hunk.lines().filter(|l| !l.starts_with("@@ ")) {
            let (kind, line) = line.split_at_checked(1).unwrap_or((" ", ""));
            assert!(["-", "+", " "].contains(&kind), "{file}: {kind}{line}");
            if kind != "+" {
                old.extend([line, "\n"]);
            }
            if kind != "-" {
                new.extend([line, "\n"]);
            }
        }
        assert_eq!(text.matches(&old).count(), 1, "{file} has other lines than{old}");
        text = text.replace(&old, &new);
    }
    text
}

/// Add an import of `module` after the last one of `text`.
fn with_import(text: &str, module: &str) -> String {
    let lines: Vec<_> = text.lines().collect();
    let public = |line: &&str| line.starts_with("public import ");
    let last = lines.iter().rposition(|l| public(l) || l.starts_with("import ")).unwrap();
    let keyword = if public(&lines[last]) { "public import" } else { "import" };
    let (head, tail) = lines.split_at(last + 1);
    format!("{}\n{keyword} {module}\n{}\n", head.join("\n"), tail.join("\n"))
}

/// Whether a panic aborts on the target by default. Cargo changes this only for
/// a profile that asks for it.
fn panic_aborts(target: &str) -> bool {
    matches!(target, AARCH64_SOFTFLOAT | THUMBV6M | WASM32 | MSP430)
}

/// Another target whose capture must differ only in the machine it names and in
/// what follows from its panic strategy.
fn twin(mode: Mode, target: &str) -> Option<&'static str> {
    match (mode, target) {
        (Mode::Word | Mode::Scalar, X86_64) => Some(AARCH64),
        (Mode::Word | Mode::Scalar, AARCH64) => Some(X86_64),
        (_, X86_64_MUSL) => Some(X86_64),
        (_, X86_64_MSVC) => Some(X86_64),
        (Mode::Word | Mode::Scalar, RISCV64) => Some(X86_64),
        (_, X86_64_DARWIN) => Some(X86_64),
        (Mode::Hash | Mode::FourHash | Mode::Short, ANDROID | APPLE_ARM64 | WINDOWS_ARM64) => {
            Some(AARCH64)
        }
        (_, S390X) => Some(AARCH64_BE),
        (_, THUMBV6M) => Some(ARMV7),
        (_, WASM32) => Some(ARMV7),
        _ => None,
    }
}

/// Check that the capture for the other target is the same file except for
/// the target it names and the [`instances`] that they declare. If these are
/// the same, the captured functions have the same results on both, by
/// `execution_ignores_target` in
/// `theory/Anneal/MirSymExec/V2/Canaries/X86.lean`.
///
/// Where a panic aborts, a capture also names that strategy, and its calls say
/// that they do not unwind. A run that returns from every call is the same.
fn check_only_target_differs(mode: Mode, build: Build, target: &str, other: &str, captured: &str) {
    let mut captured = captured.to_owned();
    let declared = |target| -> String {
        instances(target).iter().map(|i| format!("attribute [instance] {i}\n")).collect()
    };
    for (own, others) in [
        (declared(target), declared(other)),
        (constructor(target).to_owned(), constructor(other).to_owned()),
    ] {
        if own != others {
            assert_eq!(captured.matches(&own).count(), 1, "{own}");
            captured = captured.replace(&own, &others);
        }
    }
    if panic_aborts(target) && !panic_aborts(other) {
        assert!(!captured.contains("UnwindAction.continue_"));
        captured = captured
            .replace("PanicStrategy.abort", "PanicStrategy.unwind")
            .replace("UnwindAction.unreachable", "UnwindAction.continue_");
    }
    assert_eq!(format!("{:x}", Sha256::digest(captured)), fingerprint(mode, build, other));
}

/// The module for a capture of `--hash` or `--scalar`. The proofs are about
/// `Captured`. That is the build with the std feature, except for a target that
/// has only the one without it.
fn proof_module(build: Build, target: &str) -> &'static str {
    match target {
        AARCH64_SOFTFLOAT => "Captured",
        THUMBV6M => "Captured",
        MSP430 => "Captured",
        _ => build.module(),
    }
}

/// A Lean module which checks that the captures of `--hash` or `--scalar` are
/// for `target`, and that a module which imports them and the proofs speaks
/// about the machine of that target: its byte order and its data layout. The
/// results that this replay states are about those captures.
fn target_check(builds: &[Build], target: &str) -> String {
    let modules = || builds.iter().map(|&build| proof_module(build, target));
    // The module that declares the layout which the proofs see.
    let own = !instances(target).is_empty();
    let layout = if own { TARGET_LAYOUT } else { "Trusted.MirSemantics.Boundary" };
    let imports: String =
        modules().chain([layout]).map(|module| format!("import {module}\n")).collect();
    let bits = pointer_bits(target);
    let checks: String = modules()
        .map(|module| {
            let target = constructor(target);
            format!(
                "example : {module}.program.target = .{target} ∧ \
                 {module}.program.pointerWidthBits = {bits} := ⟨rfl, rfl⟩\n\
                 example : (inferInstance : Trusted.MirSemantics.ByteOrder) = \
                 Trusted.MirSemantics.targetByteOrder {module}.program.target := rfl\n\
                 example : (inferInstance : Trusted.MirAst.TargetLayoutProfile) = \
                 {module}.program.target.layoutProfile := rfl\n"
            )
        })
        .collect();
    imports + &checks
}

const SEEDED_LIB: &str = "097f81b368a72f5d4f4b30692daa3a3ac7c999b33122f72a8fe9344561735607";
const SEEDED_SOURCE: &str = "ce766f2ab57e3dd50b830a7da2863fa20140d3ee1dd230eca5868c43537af55b";

fn configure(mut inv: Invocation, build: Build, target: &str) -> Invocation {
    if build == Build::Std {
        inv = inv.arg("--cfg").arg("feature=\"std\"");
    }
    if let Some(feature) = build.target_feature() {
        inv = inv.arg("--target-feature").arg(feature);
    }
    if panic_aborts(target) {
        inv = inv.arg("--panic").arg("abort");
    }
    inv
}

/// Capture the pinned source and write the result as a module of `dir`.
fn capture(session: &LeanTraceSession, dir: &Path, mode: Mode, build: Build, target: &str) {
    let out = dir.join(format!("capture-{}", build.module()));
    let mut inv = build_capture_invocation_with_env(
        &session.capture_bin,
        &dir.join("lib.rs"),
        "xxh3",
        target,
        &out,
        &session.rust_sysroot,
        &session.dylib_search_path,
        &session.child_path,
        &[],
        Some(dir),
        |k| env::var_os(k),
    )
    .arg("--source-file")
    .arg(dir.join("xxh3.rs"));
    inv = configure(inv, build, target);
    let selected = match mode {
        Mode::Word => vec!["mul128_and_xor"],
        Mode::Scalar => SCALAR.to_vec(),
        Mode::Hash if target == AARCH64_SOFTFLOAT => [&SCALAR[..], &PUBLIC].concat(),
        Mode::Stripes | Mode::Hash | Mode::FourHash | Mode::Short | Mode::NoStd(_) => vec![],
    };
    for name in &selected {
        inv = inv.arg("--select").arg(format!("xxh3::{name}"));
    }
    if mode == Mode::Hash && target == AARCH64_SOFTFLOAT {
        for name in PUBLIC_NEON {
            inv = inv.arg("--assume-stub").arg(format!("xxh3::{name}"));
        }
    }
    if selected.is_empty() {
        inv = inv.arg("--scope").arg("crate");
    }
    let limit = if matches!(mode, Mode::FourHash | Mode::Short) { "128" } else { "54" };
    run(&inv.arg("--shard-min-bodies").arg(limit), dir);

    let record = fs::read(out.join("capture.json")).unwrap();
    let record: serde_json::Value = serde_json::from_slice(&record).unwrap();
    for part in ["configuration", "program"] {
        assert_eq!(record[part]["target_feature"].as_str(), build.target_feature(), "{part}");
    }
    let lean = pinned(&out.join("Captured.lean"), fingerprint(mode, build, target));
    let mut lean = String::from_utf8(lean).unwrap();
    if let Some(other) = twin(mode, target) {
        check_only_target_differs(mode, build, target, other, &lean);
    }
    let mut module = "Captured";
    if matches!(mode, Mode::Hash | Mode::FourHash | Mode::Short) {
        // Several captures share one Lean session. Each has its own namespace.
        module = proof_module(build, target);
        lean = lean.replace("Captured", module);
    }
    fs::write(dir.join(format!("{module}.lean")), lean).unwrap();
}

/// A Lean module that a proof needs, with its source under `base`.
struct Module {
    name: String,
    base: PathBuf,
    imports: Vec<String>,
}

/// Collect the modules that `name` needs and that `dir` has no object file for,
/// imports first. A proof is copied from its template ([`template_dirs`]) to
/// `dir`, where captured modules already are. Other modules come from the
/// repository. Imports found in none of these belong to Lean. For a target with
/// [`instances`] the theory is copied too, and it and the proofs import
/// [`TARGET_LAYOUT`].
fn collect(root: &Path, dir: &Path, name: &str, target: &str, modules: &mut Vec<Module>) {
    assert!(!name.contains(['/', '\\']) && !name.starts_with('.'), "invalid module {name}");
    let rel = name.replace('.', "/");
    if modules.iter().any(|m| m.name == name) || dir.join(format!("{rel}.olean")).is_file() {
        return;
    }
    let file = format!("{rel}.lean");
    let templates = template_dirs(target)
        .iter()
        .map(|t| root.join("tests/itree_diff/tests/xxh3/hash").join(t))
        .find(|t| t.join(format!("{file}.in")).is_file());
    if let Some(templates) = &templates {
        let copy = dir.join(&file);
        fs::create_dir_all(copy.parent().unwrap()).unwrap();
        fs::copy(templates.join(format!("{file}.in")), copy).unwrap();
    }
    let base = if name.starts_with("Trusted.") {
        root.join("trusted/lean")
    } else if name.starts_with("Anneal.") {
        root.join("theory")
    } else {
        dir.to_owned()
    };
    let source = base.join(&file);
    if !source.is_file() {
        assert!(base == dir, "no module {name}");
        return;
    }
    let mut text = fs::read_to_string(&source).unwrap();
    let mut base = base;
    if !instances(target).is_empty() && (templates.is_some() || name.starts_with("Anneal.")) {
        if let Some(templates) = &templates
            && pointer_bits(target) < 64
        {
            let bits = pointer_bits(target);
            text = with_narrow_pointers(&format!("{file}.in"), text, bits, templates);
        }
        text = with_import(&text, TARGET_LAYOUT);
        base = dir.to_owned();
        fs::create_dir_all(dir.join(&file).parent().unwrap()).unwrap();
        fs::write(dir.join(&file), &text).unwrap();
    }
    let imports: Vec<_> = text
        .lines()
        .filter_map(|l| l.strip_prefix("public ").unwrap_or(l).strip_prefix("import "))
        .map(str::to_owned)
        .collect();
    for import in &imports {
        collect(root, dir, import, target, modules);
    }
    modules.push(Module { name: name.to_owned(), base, imports });
}

/// Select the same proof roots for replay and for the layout tests.
fn proof_modules(root: &Path, dir: &Path, mode: Mode, target: &str) -> Vec<Module> {
    let results = match mode {
        Mode::Hash if detects_x86_features(target) => HASH_PROOFS,
        Mode::Hash if target == RISCV64 => GENERIC_PROOFS,
        Mode::Hash if target == ANDROID => ANDROID_PROOFS,
        Mode::Hash if target == APPLE_ARM64 => APPLE_ARM64_PROOFS,
        Mode::Hash if target == WINDOWS_ARM64 => WINDOWS_ARM64_PROOFS,
        Mode::Hash if target == AARCH64_BE => BIG_ENDIAN_PROOFS,
        Mode::Hash if target == S390X => BIG_ENDIAN_PROOFS,
        Mode::Hash if target == POWERPC => BIG_ENDIAN_PTR32_PROOFS,
        Mode::Hash if target == AARCH64_SOFTFLOAT => SOFTFLOAT_PROOFS,
        Mode::Hash if target == ILP32 => NEON_PROOFS,
        Mode::Hash if pointer_bits(target) < 64 => PTR32_PROOFS,
        Mode::Hash => NEON_PROOFS,
        Mode::Scalar => SCALAR_PROOFS,
        Mode::Short if detects_x86_features(target) => &["Result.ShortX86"],
        Mode::Short => &["Result.ShortBaseline"],
        Mode::FourHash if detects_x86_features(target) => &["Result.FourX86"],
        Mode::FourHash if has_scalar_backend_only(target) => &["Result.FourGeneric"],
        Mode::FourHash => &["Result.FourArm"],
        _ => &[],
    };
    let mut modules = Vec::new();
    let own: &[&str] = match mode {
        Mode::Hash => target_proofs(target),
        Mode::FourHash if target == X86_64 => &["Result.X86Twins"],
        Mode::FourHash if target == AARCH64 => &["Result.ArmTwins"],
        _ => &[],
    };
    for name in results.iter().chain(own) {
        collect(root, dir, name, target, &mut modules);
        assert!(modules.iter().any(|m| m.name == *name), "no module {name}");
    }
    modules
}

fn lean_compiler<'a>(
    lean_bin: &'a Path,
    path: &'a str,
    dir: &'a Path,
) -> impl Fn(&Path, &str, &[&str], u64) -> Result<(), String> + 'a {
    move |base: &Path, name: &str, options: &[&str], seconds: u64| {
        eprintln!("Checking {name}");
        let rel = name.replace('.', "/");
        let obj = dir.join(format!("{rel}.olean"));
        fs::create_dir_all(obj.parent().unwrap()).map_err(|e| e.to_string())?;
        let mut args: Vec<_> = options.iter().map(Into::into).collect();
        args.extend([
            "-R".into(),
            base.as_os_str().to_owned(),
            "-o".into(),
            obj.into_os_string(),
            base.join(format!("{rel}.lean")).into_os_string(),
        ]);
        let get = |k: &str| env::var_os(k);
        let inv = build_lean_invocation_with_env(lean_bin, path, &args, Some(dir), get);
        execute(&inv, dir, seconds)
    }
}

/// Compile modules on up to three threads, each after its imports.
fn compile_all(modules: &[Module], compile: impl Fn(&Module) -> Result<(), String> + Sync) {
    struct State<'a> {
        waiting: Vec<&'a Module>,
        unfinished: HashSet<&'a str>,
        failure: Option<String>,
    }
    let state = Mutex::new(State {
        waiting: modules.iter().collect(),
        unfinished: modules.iter().map(|m| m.name.as_str()).collect(),
        failure: None,
    });
    let changed = Condvar::new();
    thread::scope(|scope| {
        for _ in 0..thread::available_parallelism().map_or(1, NonZero::get).min(3) {
            scope.spawn(|| {
                let mut s = state.lock().unwrap();
                while s.failure.is_none() && !s.waiting.is_empty() {
                    let ready = s
                        .waiting
                        .iter()
                        .position(|m| m.imports.iter().all(|i| !s.unfinished.contains(i.as_str())));
                    let Some(ready) = ready else {
                        s = changed.wait(s).unwrap();
                        continue;
                    };
                    let module = s.waiting.remove(ready);
                    drop(s);
                    let result = compile(module);
                    s = state.lock().unwrap();
                    s.unfinished.remove(module.name.as_str());
                    if let Err(e) = result {
                        s.failure = Some(format!("{}: {e}", module.name));
                    }
                    changed.notify_all();
                }
            });
        }
    });
    if let Some(e) = state.into_inner().unwrap().failure {
        panic!("{e}");
    }
}

fn arguments() -> (PathBuf, Mode, &'static str) {
    let mut args = env::args_os().skip(1);
    let checkout = args.next().expect("supply the pinned xxh3 checkout");
    let (mut mode, mut target) = (Mode::Stripes, X86_64);
    while let Some(flag) = args.next() {
        let new = match flag.to_str() {
            Some("--word") => Mode::Word,
            Some("--scalar") => Mode::Scalar,
            Some("--hash") => Mode::Hash,
            Some("--short") => Mode::Short,
            Some("--no-std") => {
                Mode::NoStd(match args.next().as_deref().and_then(|b| b.to_str()) {
                    Some("baseline") => Build::Baseline,
                    Some("avx2") => Build::Avx2,
                    Some("avx512f") => Build::Avx512f,
                    _ => panic!("expected baseline, avx2 or avx512f after --no-std"),
                })
            }
            Some("--target=x86_64-unknown-linux-gnu") => {
                target = X86_64;
                continue;
            }
            Some("--target=aarch64-unknown-linux-gnu") => {
                target = AARCH64;
                continue;
            }
            Some("--target=x86_64-unknown-linux-musl") => {
                target = X86_64_MUSL;
                continue;
            }
            Some("--target=x86_64-pc-windows-msvc") => {
                target = X86_64_MSVC;
                continue;
            }
            Some("--target=riscv64gc-unknown-linux-gnu") => {
                target = RISCV64;
                continue;
            }
            Some("--target=x86_64-apple-darwin") => {
                target = X86_64_DARWIN;
                continue;
            }
            Some("--target=aarch64-linux-android") => {
                target = ANDROID;
                continue;
            }
            Some("--target=aarch64-apple-darwin") => {
                target = APPLE_ARM64;
                continue;
            }
            Some("--target=aarch64-pc-windows-msvc") => {
                target = WINDOWS_ARM64;
                continue;
            }
            Some("--target=aarch64_be-unknown-linux-gnu") => {
                target = AARCH64_BE;
                continue;
            }
            Some("--target=aarch64-unknown-none-softfloat") => {
                target = AARCH64_SOFTFLOAT;
                continue;
            }
            Some("--target=armv7-unknown-linux-gnueabihf") => {
                target = ARMV7;
                continue;
            }
            Some("--target=s390x-unknown-linux-gnu") => {
                target = S390X;
                continue;
            }
            Some("--target=powerpc-unknown-linux-gnu") => {
                target = POWERPC;
                continue;
            }
            Some("--target=thumbv6m-none-eabi") => {
                target = THUMBV6M;
                continue;
            }
            Some("--target=wasm32-unknown-unknown") => {
                target = WASM32;
                continue;
            }
            Some("--target=msp430-none-elf") => {
                target = MSP430;
                continue;
            }
            Some("--target=i686-unknown-linux-gnu") => {
                target = I686;
                continue;
            }
            Some("--target=x86_64-unknown-linux-gnux32") => {
                target = X32;
                continue;
            }
            Some("--target=aarch64-unknown-linux-gnu_ilp32") => {
                target = ILP32;
                continue;
            }
            _ => panic!("unexpected argument {flag:?}"),
        };
        assert!(mode == Mode::Stripes, "{flag:?} conflicts with an earlier argument");
        mode = new;
    }
    (checkout.into(), mode, target)
}

#[path = "xxh3/matrix.rs"]
mod matrix;

fn has_scalar_backend_only(target: &str) -> bool {
    matches!(
        target,
        RISCV64
            | AARCH64_BE
            | AARCH64_SOFTFLOAT
            | ARMV7
            | S390X
            | POWERPC
            | THUMBV6M
            | WASM32
            | MSP430
    )
}

fn main() {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if let [checkout, flag, output] = args.as_slice()
        && flag == "--matrix"
    {
        return matrix::capture_all(Path::new(checkout), Path::new(output));
    }
    let (checkout, mode, target) = arguments();
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    let mode =
        if mode == Mode::Hash && matrix::four_entries(&checkout) { Mode::FourHash } else { mode };
    matrix::stage(&checkout, &dir, target, matches!(mode, Mode::FourHash | Mode::Short));
    let root = workspace_anneal_root().unwrap();
    let cache = resolve_default_cache_root(&root);
    let session = LeanTraceSession::prepare(&root, &cache).unwrap();
    let builds = match mode {
        Mode::NoStd(build) => vec![build],
        Mode::Hash | Mode::FourHash | Mode::Short => matrix::builds(target).to_vec(),
        _ => vec![Build::Std],
    };
    for &build in &builds {
        capture(&session, &dir, mode, build, target);
    }
    if matches!(mode, Mode::Hash | Mode::FourHash | Mode::Short) && !builds.contains(&Build::Std) {
        // The one build is `Captured`. Proofs that compare it with the build
        // without std need it under that name too.
        let module = builds[0].module();
        let lean = fs::read_to_string(dir.join("Captured.lean")).unwrap();
        fs::write(dir.join(format!("{module}.lean")), lean.replace("Captured", module)).unwrap();
    }
    let own_layout = !instances(target).is_empty();
    if own_layout {
        fs::write(dir.join(format!("{TARGET_LAYOUT}.lean")), target_layout(target)).unwrap();
    }

    // Lean resolves a whole top-level namespace from its first matching
    // directory. Put the trace session's base and our additional modules
    // under one root, without writing into the shared cache. The theory in the
    // cache is compiled for the default data layout.
    for rel in expected_base_olean_rel_paths() {
        if own_layout && rel.starts_with("Anneal") {
            continue;
        }
        let base = session.olean_paths.iter().find(|p| p.join(&rel).is_file()).unwrap();
        let obj = dir.join(&rel);
        fs::create_dir_all(obj.parent().unwrap()).unwrap();
        for ext in ["olean", "olean.server", "olean.private", "ir", "ir.sig"] {
            let part = base.join(&rel).with_extension(ext);
            if ext == "olean" || part.exists() {
                fs::copy(part, obj.with_extension(ext)).unwrap();
            }
        }
    }
    let path = session.lean_path_with(Some(&dir)).unwrap();
    let lean = lean_compiler(&session.lean_bin, &path, &dir);
    let modules = proof_modules(&root, &dir, mode, target);
    if !modules.is_empty() {
        // The per-width SIMD proofs unroll entire block accumulators.
        // Run these modules one at a time to bound peak memory. Lean
        // uses the last of several memory limits.
        let large = Mutex::new(());
        compile_all(&modules, |m| {
            if mode == Mode::FourHash
                && ["Neon.Block", "Simd.Avx", "Hash.Avx", "Hash.Neon"]
                    .iter()
                    .any(|prefix| m.name.starts_with(prefix))
            {
                let _guard = large.lock().unwrap();
                lean(&m.base, &m.name, &["-M8704"], 3600)
            } else {
                lean(&m.base, &m.name, &["-M6144"], 900)
            }
        });
        // Name the target that the proofs read from the captures.
        fs::write(dir.join("Target.lean"), target_check(&builds, target)).unwrap();
        lean(&dir, "Target", &[], 300).unwrap_or_else(|e| panic!("{e}"));
        if matches!(mode, Mode::FourHash | Mode::Short) && target == AARCH64_SOFTFLOAT {
            fs::copy(
                root.join("tests/itree_diff/tests/xxh3/Softfloat.lean.in"),
                dir.join("Softfloat.lean"),
            )
            .unwrap();
            lean(&dir, "Softfloat", &[], 300).unwrap_or_else(|e| panic!("{e}"));
        }
        return;
    }

    let compile = |base: &Path, name: &str| {
        lean(base, name, &[], 300).unwrap_or_else(|e| panic!("{e}"));
    };
    compile(&dir, "Captured");
    // Extra imports beyond the standard trace session, in dependency order.
    let stripe_imports = [
        "Trusted.Framework",
        "Trusted.Framework.Link",
        "Anneal.SafeTwin.V2",
        "Anneal.MirWp.Equivalence",
        "Anneal.MirWp.V2Memory.Unaligned",
        "Anneal.MirWp.CallSafety",
        "Anneal.MirWp.ProofErgonomics",
        "Anneal.MirWp.V2ReturnMem",
        "Anneal.MirWp.V2Memory.UnalignedTransfer",
        "Anneal.XXH3",
        "Anneal.BitVec",
        "Anneal.BitVecArith",
        "Anneal.XXH3.Backend",
        "Anneal.XXH3.Secret",
        "Anneal.XXH3.Large",
        "Anneal.ListChunks",
        "Anneal.Core.BitValidity",
        "Anneal.Core.BitVecMirBridge",
        "Anneal.Simd.Layout",
        "Anneal.Simd.X86",
        "Anneal.Simd.X86Exact",
        "Anneal.XXH3.Register",
        "Anneal.XXH3.AVX2",
        "Anneal.XXH3.AVX512",
    ];
    let dispatch_imports = ["Anneal.MirWp.ProofErgonomics", "Anneal.MirWp.V2ReturnMem"];
    let word_imports = [
        "Anneal.BitVec",
        "Anneal.BitVecArith",
        "Anneal.ListChunks",
        "Anneal.Core.BitValidity",
        "Anneal.Core.BitVecMirBridge",
        "Anneal.Word",
        "Anneal.MirWp.V2ReturnMem",
        "Anneal.LoopInvV2",
        "Anneal.SccSharding.BinChunkTree",
        "Anneal.MirSymExec.V2.BinTreeLocals",
        "Anneal.MirSymExec.V2.MemLawsBytes",
        "Anneal.MirSymExec.V2.MemLawsCodec",
        "Anneal.MirSymExec.V2.MemLaws",
        "Anneal.MirSymExec.V2.Values",
        "Anneal.MirSymExec.V2.Exec.AstHelpers",
        "Anneal.MirSymExec.V2.Exec.OpsAndCoreCalls",
        "Anneal.MirSymExec.V2.Exec.Eval",
        "Anneal.MirSymExec.V2.Exec.CopyHazard",
        "Anneal.MirSymExec.V2.Exec.Step",
        "Anneal.MirSymExec.V2.Exec",
        "Anneal.MirSymExec.V2.SoundnessOperand",
        "Anneal.MirSymExec.V2.SoundnessHelpers",
        "Anneal.MirSymExec.V2.SoundnessCopyHazard",
        "Anneal.MirSymExec.V2.SoundnessStmt",
        "Anneal.MirSymExec.V2.Soundness.TermSteps",
        "Anneal.MirSymExec.V2.Soundness.CoreCalls",
        "Anneal.MirSymExec.V2.Soundness.Tree",
        "Anneal.MirSymExec.V2.Soundness.Adequacy",
        "Anneal.MirSymExec.V2.Soundness",
        "Anneal.MirSymExec.V2.AutoCuts",
        "Anneal.MirSymExec.V2.Program.Tree",
        "Anneal.MirSymExec.V2.Program.Stack",
        "Anneal.MirSymExec.V2.Program.Statements",
        "Anneal.MirSymExec.V2.Program.Arithmetic",
        "Anneal.MirSymExec.V2.Program.Arguments",
        "Anneal.MirSymExec.V2.Program.Borrow",
        "Anneal.MirSymExec.V2.Program.Option",
        "Anneal.MirSymExec.V2.Program.Control",
        "Anneal.MirSymExec.V2.Program.Core",
        "Anneal.MirSymExec.V2.Program.Steps",
        "Anneal.MirSymExec.V2.Program.Reclaim",
        "Anneal.MirSymExec.V2.Program.Link",
        "Anneal.MirSymExec.V2.Program.Contract",
        "Anneal.MirSymExec.V2.Program.Tags",
        "Anneal.MirSymExec.V2.Program.Checked",
        "Anneal.MirSymExec.V2.Program.Function",
        "Anneal.MirSymExec.V2.Program.Conversion",
        "Anneal.MirSymExec.V2.Program.Result",
        "Anneal.MirSymExec.V2.Program.Read",
        "Anneal.MirSymExec.V2",
        "Anneal.WordProof",
    ];
    let imports: &[&str] = match mode {
        Mode::NoStd(_) => &dispatch_imports,
        Mode::Word => &word_imports,
        _ => &stripe_imports,
    };
    for &name in imports {
        let source = if name.starts_with("Trusted.") { "trusted/lean" } else { "theory" };
        compile(&root.join(source), name);
    }
    let stripe_proofs = [
        "ArrayLoads",
        "StripeInputs",
        "WideMemory",
        "WideEntry",
        "WideOps",
        "StripeTransfer",
        "StripeCall",
        "WideKernels",
        "StripeBranch",
        "ScrambleBase",
        "StripeWindow",
        "ScrambleChunks",
        "ScrambleSetup",
        "ScrambleZip",
        "ScramblePoll",
        "ScrambleBody",
        "Scramble",
        "StripeIterator",
        "StripeAcc",
        "StripeCoverage",
        "StripeKernels",
        "ScalarWords",
        "ScalarLoop",
        "ScalarProof",
        "StripeEquivalent",
    ];
    let templates = root.join("tests/itree_diff/tests/xxh3");
    let proofs: &[&str] = match mode {
        Mode::NoStd(_) => &["Dispatch"],
        Mode::Word => &["Mul128"],
        _ => &stripe_proofs,
    };
    for &name in proofs {
        fs::copy(templates.join(format!("{name}.lean.in")), dir.join(format!("{name}.lean")))
            .unwrap();
        compile(&dir, name);
    }
    if let Mode::NoStd(build) = mode {
        // Name the feature that Dispatch read from the capture.
        let recorded = build.target_feature().unwrap_or("baseline");
        fs::write(
            dir.join("Recorded.lean"),
            format!(
                "import Dispatch\nexample : Captured.program.targetFeature = .{recorded} := rfl\n"
            ),
        )
        .unwrap();
        compile(&dir, "Recorded");
    }
}

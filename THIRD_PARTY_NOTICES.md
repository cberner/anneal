<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Third-Party Notices

This repository contains third-party software components and static assets
under their original open source licenses, as well as lockfiles referencing
unvendored build and toolchain dependencies fetched at build time.

## Vendored In-Tree Components

### `vendor/lean-miri/` (`lean-miri`)

- **Upstream repository:** `https://github.com/proofs-rs/lean-miri.git`
- **Pinned upstream commit:** `dfb4ee6dc73190eb2e9f228e69327d1da77af9bd`
- **Original author / contributors:** Yuichi Nishiwaki and the `lean-miri`
  contributors
- **License:** Dual-licensed under Apache License, Version 2.0
  ([`vendor/lean-miri/LICENSE-APACHE`](vendor/lean-miri/LICENSE-APACHE)) or MIT
  License ([`vendor/lean-miri/LICENSE-MIT`](vendor/lean-miri/LICENSE-MIT)), at
  your option
- **Modifications and pin integrity:** 0 local patches (verbatim upstream
  snapshot; `patched_files` is empty) are recorded alongside SHA-256 digests in
  [`vendor/lean-miri/UPSTREAM_PIN.json`](vendor/lean-miri/UPSTREAM_PIN.json).
  `anneal-audit` cryptographically verifies the contents of `vendor/lean-miri/`
  against `UPSTREAM_PIN.json`, so upstream license files and source layout
  inside `vendor/lean-miri/` are preserved verbatim.
- **Provenance lock:**
  [`vendor/lean-miri/upstream/source-lock.json`](vendor/lean-miri/upstream/source-lock.json)
  (documented in
  [`docs/trust/lean-miri-provenance.md`](docs/trust/lean-miri-provenance.md))
  records metadata and hashes for upstream reference revisions of
  `https://github.com/rust-lang/miri`
  (`7fa591d7d4dd9af8154becbc8332f8096f8323b1`),
  `https://github.com/rust-lang/rust`
  (`8144389c895da997dbdecaa635e41d6a50be6ffd`),
  `https://github.com/rust-lang/rustc_apfloat` (`0.2.3+llvm-462a31f5a5ab`,
  `eeaacad81247af65d4043cb3e32d023a652d7951`), and
  `https://github.com/RustCrypto/block-ciphers` `aes` (`0.9.3`,
  `c1534361e7549e29a16c3505f45a04c92d26b62a`). Those upstream Rust/Miri/crate
  source trees are **not** vendored into this repository; only the provenance
  lockfiles and Lean 4 formalization under `vendor/lean-miri/` are included.

### `vendor/minirust/` (`minirust`)

- **Upstream repository:** `https://github.com/minirust/minirust`
- **Pinned upstream commit:** `d821c6e3a3d358fa8a556774dc12b4aa5d0d65ed`
  (`2026-07-27`)
- **Original author / contributors:** Ralf Jung and the MiniRust contributors
- **License:** Dual-licensed under Apache License, Version 2.0
  ([`vendor/minirust/LICENSE-APACHE`](vendor/minirust/LICENSE-APACHE)) or MIT
  License ([`vendor/minirust/LICENSE-MIT`](vendor/minirust/LICENSE-MIT)), at
  your option
- **Integrity verification:** Exact file manifest and SHA-256 digests are
  recorded in
  [`vendor/minirust/UPSTREAM_PIN.json`](vendor/minirust/UPSTREAM_PIN.json)
  and enforced in CI by [`ci/check_minirust_pin.py`](ci/check_minirust_pin.py).

## Bundled Third-Party Static Assets

### `site/static/fonts/baskervville/` (`Baskervville`)

- **Upstream repository:** `https://github.com/anrt-type/ANRT-Baskervville`
- **Copyright / authors:** Copyright 2018 The Baskervville Project Authors
  (ANRT)
- **License:** SIL Open Font License, Version 1.1
  ([`site/static/fonts/baskervville/OFL.txt`](site/static/fonts/baskervville/OFL.txt))
- **Bundled files:** `Baskervville.ttf`, `Baskervville-Italic.ttf`, and
  verbatim `OFL.txt` distributed alongside the font binaries per OFL 1.1
  condition 2.

## Derived Test Fixtures

### `tools/anneal-mir-eval/tests/fixtures/xxh3_*_packed.json` (`xxh3`)

- **Upstream repository:** `https://github.com/cberner/xxh3`
- **Upstream commit:** `9a1ebc79489fdd846c5bf73cee808c26bb9219ed`
- **Copyright / authors:** Copyright (c) 2022 Christopher Berner
- **License:** Dual-licensed under Apache License, Version 2.0 or MIT License,
  at your option
- **Contents:** The MIR of the crate's function bodies as
  `anneal-rustc-capture` wrote it, packed without loss into a smaller JSON
  form: `xxh3_profile_v2_packed.json` for x86_64 with the `std` feature,
  `xxh3_no_std_avx2_packed.json` for an AVX2 build without it,
  `xxh3_aarch64_packed.json` for aarch64, `xxh3_riscv64gc_packed.json` for
  riscv64, and `xxh3_aarch64_be_packed.json` for big-endian aarch64.
  `xxh3_aarch64_be_neon_packed.json` is for big-endian aarch64 too, but of a
  modified crate whose NEON functions are not limited to little-endian targets.
  `xxh3_aarch64_softfloat_packed.json` is for soft-float aarch64 without the
  `std` feature, `xxh3_armv7_packed.json` for armv7, `xxh3_powerpc_packed.json`
  for powerpc, `xxh3_msp430_packed.json` for msp430, `xxh3_i686_packed.json` for
  i686, `xxh3_x32_packed.json` for x32, and `xxh3_ilp32_packed.json` for aarch64
  with 32-bit pointers. These files include no upstream source.
- **Copied functions:**
  `tests/cargo-anneal/tests/fixtures/profile_v2_array_access/lib.rs` contains
  copies of the eight x86-64 vector load and store helpers, and
  `tests/cargo-anneal/tests/fixtures/profile_v2_neon_array_access/lib.rs` of the
  three AArch64 ones, without their `cfg` attributes.

### `tests/cargo-anneal/tests/fixtures/profile_v2_branch_layout/` (redb)

- Upstream repository `https://github.com/cberner/redb`
- Upstream commit `9203dbccaaf0021baab2898820f32888c4120197`
- Copyright (c) 2021 Christopher Berner
- Dual-licensed under the Apache License, Version 2.0 or the MIT License
- `pages.rs` adapts the leaf, entry and branch accessors from
  `src/tree_store/btree_base.rs` and the page trait, number constructor and
  decoder from `src/tree_store/page_store/base.rs`. The fixture exposes
  the readers, retains the page number constructor checks and omits
  unrelated dependencies and reader debug checks.
- `edits.rs` adapts the `LeafMutator` constructor, space checks, insertion,
  replacement and offset updates, `LeafAccessor` length method and
  `LeafPageMut::replace_value` from `src/tree_store/btree_base.rs`. Its
  buffer adapter uses the page and writable buffer interfaces from
  `src/tree_store/page_store/{base,cached_file}.rs`.
- `removals.rs` adapts the `LeafMutator` deletion and compaction
  methods and `RemovedLeafRanges` from `src/tree_store/btree_base.rs`.
- `builders.rs` adapts `LeafBuilder`, `BranchBuilder`, the size and split
  tests from `src/tree_store/btree_base.rs`, the no-std `panicking`
  helper from `src/lib.rs`, and the `PageMut` and lifetime types from
  `src/tree_store/page_store/base.rs`.
- `routes.rs` and `plans.rs` adapt the mutation paths, deletion planner and
  builder interfaces from `src/tree_store/btree_mutator.rs` and
  `src/tree_store/btree_base.rs`. The fixtures use handles for page storage
  and guards, borrowed inputs and indexed loops. The builder input
  methods use counters and indexed calls for the vectors of borrowed
  pairs, keys and children.
- `leaf_builder.rs` adapts the release constructor, append, drop and
  offset methods of `RawLeafBuilder` from `src/tree_store/btree_base.rs`
  and the no-std `panicking` helper from `src/lib.rs`.
- `branch_builder.rs` adapts the release `RawBranchBuilder` writers and
  `BranchMutator` from `src/tree_store/btree_base.rs`, the page number
  encoder from `src/tree_store/page_store/base.rs` and the no-std
  `panicking` helper from `src/lib.rs`.

### `tests/cargo-anneal/tests/aipcc_e2e/loops.rs` (`raptorq`)

- **Upstream repository:** `https://github.com/cberner/raptorq`
- **Upstream commit:** `f5fa585754806e369b0311a23e93a5a98eb97a66`
- **Copyright / authors:** Christopher Berner
- **License:** Apache License, Version 2.0
- **Copied functions:** `gf256_mul_11b` from `src/octets_gfni.rs`, made public
  and without its `cfg` attribute.

### `raptorq` code in `tests/cargo-anneal/tests/fixtures`

- **File:** `profile_v2_octet_tables/lib.rs`
- **Upstream repository:** `https://github.com/cberner/raptorq`
- **Upstream commit:** `5bb2cd4e8d59cb9a1ff625e1f8a6846b5b9f9856`
- **Copyright / authors:** Christopher Berner
- **License:** Apache License, Version 2.0
- **Copied functions:** `Octet::byte`, `Octet::fma`, and `Mul` for `&Octet` from
  `src/octet.rs`, with the constants `OCT_EXP`, `OCT_LOG`, and `OCTET_MUL` and
  the `const fn`s that compute the last one, and `mulassign_scalar_fallback` and
  `fused_addassign_mul_scalar_fallback` from `src/octets.rs`. The struct `Octet`
  lacks its `derive` and `cfg_attr` attributes. The last two functions are made
  public, and `fused_addassign_mul_scalar_fallback` is declared `unsafe`.

### `tests/cargo-anneal/tests/fixtures/profile_v3_simd_kernel/lib.rs` (`raptorq`)

- **Upstream repository:** `https://github.com/cberner/raptorq`
- **Upstream commit:** `5bb2cd4e8d59cb9a1ff625e1f8a6846b5b9f9856`
- **Copyright / authors:** Christopher Berner, Anders Martinsson
- **License:** Apache License, Version 2.0
- **Copied code:** `mulassign_scalar_gfni` from `src/octets_gfni.rs`, with the
  constants and functions that it uses, and `Octet` with its method `byte` from
  `src/octet.rs`. The copy has no `cfg` attributes and no derived traits, and
  `mulassign_scalar_gfni` is public in it.

### `tests/cargo-anneal/tests/fixtures/profile_v3_symbol_slab/lib.rs` (`raptorq`)

- **Upstream repository:** `https://github.com/cberner/raptorq`
- **Upstream commit:** `5bb2cd4e8d59cb9a1ff625e1f8a6846b5b9f9856`
- **Copyright / authors:** Christopher Berner, Nathan Owens
- **License:** Apache License, Version 2.0
- **Copied functions:** `SymbolSlab::get_pair_mut` from `src/symbol_slab.rs`, as
  an `unsafe fn` on a slab with public fields and a `Vec<u8>` instead of an
  `AlignedBytes`, and without the lookup of reordered symbols.

### redb B-tree tests in `tests/cargo-anneal/tests/fixtures`

Christopher Berner and the redb contributors publish
[redb at c64caaa](https://github.com/cberner/redb/tree/c64caaa41b960e0daa5bb3e06e91f88387c39dda)
under the MIT or Apache License, Version 2.0. Copyright (c) 2021 Christopher
Berner. See [the Apache license](LICENSE-APACHE).

The `profile_v2_delete_plan` fixture adapts the leaf deletion plan and its
result types from `src/tree_store/btree_mutator.rs`, the sizing helpers
from `src/tree_store/btree_base.rs`, and fixed widths from `src/types.rs`.
The fixture supplies the allocator's page size and the summary of retained
entries as inputs. The other redb fixtures adapt small selected helpers
from these sources to run offline.

## Unvendored Package & Toolchain Dependencies

Build, verification, and toolchain dependencies are resolved and fetched when
building and are not committed to this repository. Authoritative pins live in:

- `Cargo.toml` and `Cargo.lock` (Rust crate dependencies)
- `flake.nix` and `flake.lock` (Nixpkgs and sandbox tooling)
- `ci/pins/rust-toolchains.toml` (Rust stable and nightly toolchain pins)
- `trusted/lean/lean-toolchain` and `trusted/lean/foundation-lock.json`
  (Lean 4 host distributions and `Init.*` foundation)
- `.github/actions/install-zola/action.yml` (pinned Zola static site
  generator)

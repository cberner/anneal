-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2
public import Anneal.MirSymExec.V2.Canaries.Common
public import Anneal.MirSymExec.V2.Canaries.CoreControlFlow
public import Anneal.MirSymExec.V2.Canaries.CodecAndArith
public import Anneal.MirSymExec.V2.Canaries.MemoryAndStructs
public import Anneal.MirSymExec.V2.Canaries.SwitchAndEnum
public import Anneal.MirSymExec.V2.Canaries.PointersAndSlices
public import Anneal.MirSymExec.V2.Canaries.LoopsAndCuts
public import Anneal.MirSymExec.V2.Canaries.SliceToArray

/-!
# Canaries for `Anneal.MirSymExec.V2`

Stability barrel re-exporting the eight `Anneal.MirSymExec.V2.Canaries.*`
modules so downstream consumers importing `Anneal.MirSymExec.V2.Canaries`
preserve every `Anneal.MirSymExec.V2.Canaries.*` declaration verbatim:

1. `Anneal.MirSymExec.V2.Canaries.Common` — shared `Body`/`Program` builders,
   common `MirTy` abbreviations, and unsigned scalar `Val` helpers.
2. `Anneal.MirSymExec.V2.Canaries.CoreControlFlow` — tuple construction,
   reference reborrow/`useRetag`, boolean `switchInt`/`assert`, `cutBlocks`,
   and basic fail-closed negative canaries (Canaries 1–5).
3. `Anneal.MirSymExec.V2.Canaries.CodecAndArith` — wire-codec LE/BE byte
   encode/decode, bit-packing, checked add + partial-tuple moves, and
   unsupported-op negative canaries (Canaries 6–9, 17), a lossless
   `u128::from` widening multiply (Canary 18), and a `try_into().unwrap()`
   narrowing (Canary 19).
4. `Anneal.MirSymExec.V2.Canaries.MemoryAndStructs` — `SymMemV2` store +
   load-after-store, `StructVal`/`.zeroSized`/`.move` reject, and struct
   aggregate construction (Canaries 10, 11, 16).
5. `Anneal.MirSymExec.V2.Canaries.SwitchAndEnum` — integer `SwitchInt`,
   `.discriminant`, `.sliceLen`, and `.sysrootCall` (Canary 12).
6. `Anneal.MirSymExec.V2.Canaries.PointersAndSlices` — pointer arithmetic,
   casts, `.fakeAddressOf`, slice-element derefs, and promoted-indirect /
   aliasing negative controls (Canary 13).
7. `Anneal.MirSymExec.V2.Canaries.LoopsAndCuts` — 64-local `BinTreeLocals`,
   `auto_cut_blocks`, modular countdown loop proof, mid-block `cutSites`, and
   `.zeroSized` constant evaluation (Canaries 14–15).
8. `Anneal.MirSymExec.V2.Canaries.SliceToArray` — xxh3's `get_u64`, which
   indexes a `&[u8]` by a `Range<usize>` built from `size_of::<u64>()`,
   converts the subslice to `[u8; 8]` with `try_into().unwrap()`, and decodes
   it with `u64::from_le_bytes` (Canary 20).
-/

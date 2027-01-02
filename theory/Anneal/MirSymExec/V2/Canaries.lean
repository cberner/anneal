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
public import Anneal.MirSymExec.V2.Canaries.IntegerConversions
public import Anneal.MirSymExec.V2.Canaries.MemoryAndStructs
public import Anneal.MirSymExec.V2.Canaries.SwitchAndEnum
public import Anneal.MirSymExec.V2.Canaries.PointersAndSlices
public import Anneal.MirSymExec.V2.Canaries.GetU64
public import Anneal.MirSymExec.V2.Canaries.LoopsAndCuts
public import Anneal.MirSymExec.V2.Canaries.X86
public import Anneal.MirSymExec.V2.Canaries.ByteOrder
public import Anneal.MirSymExec.V2.Canaries.TargetLayout
public import Anneal.MirSymExec.V2.Canaries.NarrowTargets
public import Anneal.MirSymExec.V2.Canaries.Program

/-!
# Canaries for `Anneal.MirSymExec.V2`

Stability barrel re-exporting the `Anneal.MirSymExec.V2.Canaries.*`
modules so downstream consumers importing `Anneal.MirSymExec.V2.Canaries`
preserve every `Anneal.MirSymExec.V2.Canaries.*` declaration verbatim:

1. `Anneal.MirSymExec.V2.Canaries.Common` — shared `Body`/`Program` builders
   and common `MirTy` abbreviations.
2. `Anneal.MirSymExec.V2.Canaries.CoreControlFlow` — tuple construction,
   reference reborrow/`useRetag`, boolean `switchInt`/`assert`, `cutBlocks`,
   and basic fail-closed negative canaries (Canaries 1–5).
3. `Anneal.MirSymExec.V2.Canaries.CodecAndArith` — wire-codec LE/BE byte
   encode/decode, bit-packing, checked add + partial-tuple moves, and
   unsupported-op negative canaries (Canaries 6–9, 17).
   `Anneal.MirSymExec.V2.Canaries.GetU64` verifies a little-endian word
   read from a slice, with and without overflow checks.
4. `Anneal.MirSymExec.V2.Canaries.MemoryAndStructs` — `SymMemV2` store +
   load-after-store, `StructVal`/`.zeroSized`/`.move` reject, and struct
   aggregate construction (Canaries 10, 11, 16).
5. `Anneal.MirSymExec.V2.Canaries.SwitchAndEnum` — integer `SwitchInt`,
   `.discriminant`, `.sliceLen`, and `.sysrootCall` (Canary 12), and
   `.optionIsSome` and `.optionTake` on a payload enum (Canary 12b).
6. `Anneal.MirSymExec.V2.Canaries.PointersAndSlices` — pointer arithmetic,
   casts, `.fakeAddressOf`, slice-element derefs, and promoted-indirect /
   aliasing negative controls (Canary 13).
7. `Anneal.MirSymExec.V2.Canaries.LoopsAndCuts` — 64-local `BinTreeLocals`,
   `auto_cut_blocks`, modular countdown loop proof, mid-block `cutSites`, and
   `.zeroSized` constant evaluation (Canaries 14–15).
8. `Anneal.MirSymExec.V2.Canaries.IntegerConversions` — xxh3 widenings,
   checked narrowing, and `Result::unwrap`.
9. `Anneal.MirSymExec.V2.Canaries.X86` — x86 CPU requirements on calls,
   build features, the target of a program, and runtime feature detection,
   checked against the executable semantics.
10. `Anneal.MirSymExec.V2.Canaries.ByteOrder` — claims about a program for a
   big-endian target, on its own machine and on the default one.
11. `Anneal.MirSymExec.V2.Canaries.TargetLayout` — claims about a 32-bit
    program at another data layout than that of its target.
12. `Anneal.MirSymExec.V2.Canaries.NarrowTargets` — the numbers in the data
    layouts of further 32-bit targets.
-/

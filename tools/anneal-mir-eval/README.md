<!--
Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms.
-->

# `anneal-mir-eval`

Pure, `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]` concrete evaluator and
pre-proof counterexample stepper for captured Anneal MIR JSON manifests
(`anneal-rustc-capture` schema version 5, Profile v1 and Profile v2).

## Purpose

`anneal-mir-eval` lives outside `trusted/` and adds zero bytes to
Anneal's soundness trusted computing base (`TCB`). Its role is developer and
CI ergonomics:

1. **Fast pre-proof counterexample discovery**: Exercise captured MIR functions
   on boundary and deterministic pseudorandom inputs before running full Lean
   theorem proving.
2. **Concrete execution trace inspection**: Inspect step-by-step control flow,
   arithmetic/overflow/shift/division UB faults, intra-crate and pinned
   `core::num` calls, and Profile v2 pointer, reference, slice, iterator and
   vector operations without spawning a solver or Lean process.
3. **1:1 `Trusted.MirSemantics` alignment and witness classification**:
   - Profile v1 matches `Trusted.MirSemantics.{State,Step,Boundary}` including
     multi-frame intra-crate `Call` (refusing `unsafe fn` callees), pinned
     `SysrootCall`, and unchecked arithmetic.
   - Profile v2 matches
     `Trusted.MirSemantics.{Layout,Memory,Bytes,Step,CoreContracts}`:
     - *Calls*: intra-crate `Call` with one frame per callee, pinned
       `SysrootCall`, references passed to and returned from callees, and
       unwinding through every caller. An escaping stack reference is
       `Undefined`.
     - *Panics*: a failing safe `Assert` (`BoundsCheck`, `DivByZero`,
       `RemByZero`, `Overflow(Div|Rem)`, plus `Overflow(Add|Sub|Mul|Shl|Shr)`
       and `OverflowNeg` when `overflow_checks` is enabled), a panicking core
       call, and `CoreCallOp::PanicAbort` match `evalUnwindPanicV2`. They end
       in `Unwound` under `-Cpanic=unwind` and in `Outcome::Aborted` under
       `-Cpanic=abort`. A crate-local `#[panic_handler]` makes them
       `Unsupported`, as are the `MisalignedPtrDeref` and `NullPtrDeref`
       asserts.
     - *Data*: `CallerMemory`, references, thin and wide raw pointers, `&str`,
       arrays, structs, unions, payload enums, `Option<T>`, `Range*`, `NonZero`,
       floats, integer vectors, function pointers, trait objects, `UnsafeCell`,
       and read-only data constants. Initialized non-UTF-8 bytes behind a
       `&str` fail closed with `Unsupported`. Reading the payload of an
       inactive variant is `Undefined`. A boxed error, a panic location, and
       an opaque struct can only be passed on.
     - *Heap*: `Vec` and `Box`, also in recursive types, `String`, and
       `Cow<[u8]>`. Each owns the allocation of its buffer, which `Drop` frees
       and a return hands to the caller.
     - *Places*: chained `Deref`, `Index`, `ConstantIndex`, `Subslice` and
       `Field` projections (reads, writes, `Ref`, `AddressOf`, and copy-hazard
       spans), partial moves, and allocation-checked zero-sized memory reads
       and writes. `Downcast` projections are read and borrowed, and the only
       field of a variant is moved out. As in Lean, these are `Unsupported`: a
       write through a `Downcast`, a `&mut` through which a store could change
       the variant, and a `&raw mut` into a variant of anything but an
       `Option`.
     - *Core calls*: every `CoreCallOp` that a capture for sequential Profile
       v2 can have. Vector operations are computed lane by lane and never by an
       instruction of the host.
       `is_x86_feature_detected!` answers from `EvalConfig` (`--x86-feature` on
       the command line). A call of a body with target features must be guarded
       by the matching detector or come from a body or a build that has them,
       or the run is `Unsupported`. So is a run that reaches the NEON detector,
       which a capture has only in dead code, a run of x86 parts in a program
       for another architecture or of NEON parts in one whose target has no
       NEON, and every run of a program for a target that capture does not
       admit.
   - All constructs of the capture schema parse, so `list` works on any
     capture. `tests/profile_v2_core_ops/schema_walk.rs` reads the lists of
     local types and core operations from the sources of `anneal-rustc-capture`
     and runs each entry on a target for each data layout and byte order that
     capture admits. It fails on an entry without a run and says what to add. It
     also lists the operations that no run can reach, with the reason. Of the
     other constructs, such as rvalues and terminators, it only checks that the
     evaluator has each. Outside of the repository, set
     `ANNEAL_MIR_EVAL_NO_SCHEMA=1` to go without the walk.
   - A run is `Unsupported` where Lean has no rule for sequential Profile v2:
     `Cell` operations and conversions between references and raw pointers
     (Profile v3); ordered atomic accesses, fences and futexes (the concurrent
     model); calls that only a capture for Tree Borrows contains, such as
     `windows` and `Option::map`; float arithmetic; `next_multiple_of` and
     `div_ceil` with zero, and an overflowing `next_multiple_of` or
     `next_power_of_two`; and code that the capture itself marks as unsupported,
     such as a panic whose message shows anything but integers, `bool`s, and
     `char`s.
   - In one place the evaluator is narrower than Lean, and also answers
     `Unsupported`: it does not access an under-aligned field of a packed
     struct.
   - Every `Undefined` counterexample is explicitly classified as either
     `replayable_miri_ub` (concrete Rust/Miri UB) or `model_only_unreplayed`
     (documented conservative `Trusted.MirSemantics` over-approximation or
     synthetic artifact) so replay gates never bypass or misreport unreplayed
     witness classes.
4. **Portable core library**: Zero OS/filesystem dependencies in the library
   crate (`cargo check --lib --target wasm32-unknown-unknown`).

## CLI Usage

By default, CLI subcommands auto-select Profile v1 or Profile v2 from
`program.mir_profile_version` (overrideable with `--strict-v1` or
`--profile-v2`) and skip `unsafe fn` bodies during `probe` unless
`--include-unsafe` is passed (because `probe` explores unconstrained boundary
and random inputs without caller safety preconditions).

```bash
# List bodies in a captured manifest
cargo run --manifest-path tools/anneal-mir-eval/Cargo.toml -- \
  list path/to/capture.json

# Evaluate a specific body with concrete arguments (or --query <query.json>)
cargo run --manifest-path tools/anneal-mir-eval/Cargo.toml -- \
  eval path/to/capture.json --body 0 --arg "[10,20,30,40]" --arg 2 \
  [--endian big|little] [--strict-v1 | --profile-v2] \
  [--panic abort|unwind] [--overflow-checks] \
  [--x86-feature avx2|avx512f]... [--trace]

# Probe bodies for concrete undefined behavior counterexamples
cargo run --manifest-path tools/anneal-mir-eval/Cargo.toml -- \
  probe path/to/capture.json --all --cases 256 \
  [--endian big|little] [--strict-v1 | --profile-v2] \
  [--panic abort|unwind] [--overflow-checks] \
  [--x86-feature avx2|avx512f]... \
  [--find-panic] [--include-unsafe] [--json]

# Shorthand for panic-counterexample synthesis (`probe --find-panic`)
cargo run --manifest-path tools/anneal-mir-eval/Cargo.toml -- \
  --find-panic path/to/capture.json [--body <idx|identity> | --all] \
  [--panic abort|unwind] [--overflow-checks] [--json]
```

`--x86-feature` sets the answer of one runtime feature detector and may be
repeated. Without it both detectors answer no, so a dispatching function takes
its portable path. The two answers are independent. The CPU that runs the
evaluator never matters. The trace that `eval --json` prints lists the features
in `x86_features`.

All `probe` runs (with or without `--find-panic`) use length-stratified
byte-slice sampling (mostly `0..=128` bytes, with protocol-boundary weights at
`0, 1, 19, 20, 24, 40, 60`, and one freshly drawn length in twenty at
`129..=1264` bytes; boundary candidates at lengths `19, 20, 24, 40, 60, 64`, and
`0..72` bounds for `RangeTo`/`RangeFrom`). A function with several parameters
takes most of its arguments from the boundary candidates, so few of its cases
have more than 128 bytes. Raise `--cases` to run the code for long inputs more
often. Arrays, structs, enums, vectors and heap types are sampled field by
field. A trait object gets a vtable of the capture, and a function pointer a
function whose address the captured program takes. A parameter with more than
4096 values, counting every element and field at all depths, is an unsupported
parameter shape.

`--fuel` (default 100000) limits the steps of each `probe` case with up to 128
bytes of caller memory. A case with more bytes gets proportionally more steps,
up to ten times the limit, so that a loop over a long slice does not run out.

Passing `--find-panic` (either on `probe` or via the top-level shorthand)
additionally minimizes any discovered `.aborted` witness and emits a Rust
`#[test]` reproducer snippet. With `--json`, `--find-panic` serializes
`Vec<FindPanicReport>` (each entry carrying `report: ProbeReport` and optional
`panic_counterexample` (`PanicCounterexample`) with `body_id`, `identity`,
`counterexample`, and `reproducer_rust`).

`--arg` takes integers, `bool`, `char`, field-less enums, `Ordering`, ranges
(`2..5`), and lists such as `[1,2,3]` for arrays and for references to integer
slices and arrays, which it places in fresh caller memory.

For `Option<T>` parameters, structs, vectors, raw pointers, or explicit caller
memory (where `--arg` is unsupported), pass `--query <query.json>` (control the
step budget on the CLI via `--fuel <n>`). The file
deserializes `Query` (`args`: tagged `Val` array; optional `caller_mem`:
`CallerMemory` with `allocations` whose `bytes` entries are
`{ "kind": "init", "byte": <u8>, "prov": <u64|null> }` or
`{ "kind": "uninit" }`; thin pointers use `"kind": "ptr"`, and `Option<T>`
values use `"kind": "option_val"` with `"value": null` for `None` or the tagged
payload `Val` for `Some`):

```json
{
  "args": [
    {
      "kind": "slice_ptr",
      "value": {
        "ptr": { "alloc_id": 2, "offset_bytes": 0, "width": "isize" },
        "len": 3
      }
    },
    {
      "kind": "scalar",
      "value": { "width": "isize", "signed": false, "bits": "1" }
    },
    {
      "kind": "option_val",
      "value": null
    },
    {
      "kind": "option_val",
      "value": {
        "kind": "ptr",
        "value": { "alloc_id": 2, "offset_bytes": 0, "width": "isize" }
      }
    }
  ],
  "caller_mem": {
    "allocations": [
      {
        "alloc_id": 2,
        "align_log2": 0,
        "mutability": "shared",
        "bytes": [
          { "kind": "init", "byte": 1, "prov": null },
          { "kind": "init", "byte": 2, "prov": null },
          { "kind": "init", "byte": 3, "prov": null }
        ],
        "live": true
      }
    ]
  }
}
```

Non-returning `eval` and `probe` lines add `@ <site>` (`bbN:stmtM`,
`bbN:term`, or `entry`); `probe` also prints `caller_allocs=` and
`ub_class=`, and `--json` adds `fault_location` (`step`, `def_id`,
`block_idx`, `stmt_idx`, `is_terminator`, optional `is_sysroot`/
`body_identity`/`kind`) via `trace_location` / `from_trace_in_program`.

Exit codes for `eval` and `probe`:

- `0`: For `eval`, execution returned or unwound without UB (`Returned` or
  `Unwound`). For `probe`, no modeled Undefined Behavior, `Unsupported` fault,
  `OutOfFuel` timeout, or unprobed parameter shape occurred (inspect `cases=`,
  `ok=`, `ub=`, `replayable=`, `model_only_unreplayed=`, and `skipped_unsafe`
  entries).
- `1`: CLI usage, file I/O, or JSON/argument parse error.
- `2`: Modeled Rust Undefined Behavior (`FaultKind::Undefined`) encountered.
- `3`: `eval` or `probe` hit `FaultKind::Unsupported`, `Outcome::OutOfFuel`, or
  an unsupported parameter shape.
- `4`: `eval` hit `Outcome::Aborted` (from `CoreCallOp::PanicAbort`, a failing
  safe `Terminator::Assert`, or a panicking core call such as `Option::unwrap`
  on `None`, under `-Cpanic=abort` without a crate-local `#[panic_handler]`), or
  `probe --find-panic` / `--find-panic` discovered a panic counterexample
  (precedence in `--find-panic` mode: `2` UB > `4` panic counterexample > `3`
  incomplete > `0`). Plain `probe` (without `--find-panic`) counts aborts
  (`aborted=`) without changing its exit code.

## Captured XXH3 Regression Tests

`tests/xxh3_profile_v2.rs` runs captures of the
[`xxh3`](https://github.com/cberner/xxh3) crate for x86-64 and aarch64:
`hash64_with_seed` and `hash128_with_seed` against known answers for short and
long inputs under each detector setting and with NEON, the vector loads and
stores, and the static check of target features. The programs are stored packed
in `tests/fixtures/xxh3_*_packed.json`. The header of the test says how to
regenerate them.

## Miri Witness-Replay Gate

`tests/witness_replay.rs` enforces the anti-bypass invariants of
`gate_witness_replay` (rejecting exit `0`, compiler errors, ordinary panics,
and promotion of `model_only_unreplayed` or unclassified witnesses) and runs
live Miri witness replay on a fixed set of five representative UB scenarios:
verbatim `zerocopy/proofs/08_byte_slice_split_at_unchecked`, `unchecked_add`
overflow, out-of-bounds `ptr.add`, null `raw_ptr_deref`, and misaligned `u32`
dereference (plus a `dead_ptr.add(0)` contrast classified as
`model_only_unreplayed`). Other `ReplayableMiriUb` classes (such as division by
zero, signed division overflow, dead-local access, and escaping stack
references) are covered by unit semantics tests rather than live Miri replay.

- **Default stable CI (`ci/scripts/run_anneal_mir_eval_check.sh`)**: runs all
  probe witness extractions and anti-bypass gate unit tests on every run, and
  automatically executes live Miri replay whenever one of the auto-detected
  candidate toolchains (`nightly-2026-05-31`, `nightly-2026-09-30`, or unpinned
  `nightly`) is already installed in `rustup toolchain list` with the `miri`
  component in `rustup component list --installed` and an offline-ready Miri
  sysroot. Other installed Miri nightlies are not auto-detected; select them
  explicitly via `ANNEAL_MIRI_TOOLCHAIN=<toolchain>`.
- **`ANNEAL_REQUIRE_MIRI_REPLAY=1`**: turns missing Miri into a hard test
  failure instead of skipping the live Miri subprocess check.
- **`ANNEAL_MIRI_TOOLCHAIN=<toolchain>`**: pins the exact `cargo +<toolchain>
  miri` toolchain to run (including dated nightlies outside the default
  auto-detection list, failing closed if that toolchain is uninstalled or
  unusable instead of falling back to another nightly).

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_ast
module
prelude
public import Init.NotationExtra
public import Init.Data.ByteArray.Bootstrap
public import Init.Data.List.Basic
public import Trusted.MirAst.Types
public import Trusted.MirAst.Statements
public import Trusted.MirAst.X86
public import Trusted.MirAst.Terminators

@[expose] public section

namespace Trusted.MirAst

/-!
# MIR Basic Blocks, Bodies, and Programs (`Trusted.MirAst.Body`)

Control-flow blocks, function bodies, verification scope, and program containers
for captured `Runtime(PostCleanup)` MIR.
-/

/-- Function calling-convention ABI tag, corresponding to the admitted
`rustc_abi::ExternAbi` variants in `compiler/rustc_abi/src/extern_abi.rs`
(lines 20-32 of `rust-lang/rust` commit
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

```rust
pub enum ExternAbi {
    /* universal */
    /// presumed C ABI for the platform
    C {
        unwind: bool,
    },
    /// ABI of the "system" interface, e.g. the Win32 API, always "aliasing"
    System {
        unwind: bool,
    },

    /// that's us!
    Rust,
    ...
}
```

- `.rust`: `ExternAbi::Rust` (`extern "Rust"`).
- `.c unwind`: `ExternAbi::C { unwind }` (`extern "C"` when `unwind = false`,
  `extern "C-unwind"` when `unwind = true`).
- `.system unwind`: `ExternAbi::System { unwind }` (`extern "system"` when
  `unwind = false`, `extern "system-unwind"` when `unwind = true`), admitted
  only on targets where it matches `.c`.

Recorded on `Body.abi` (for `bodyMatchesMirSignature`, `bodyCallAdmittedV2`,
`bodyCallAdmittedTb`, and foreign-entry consumers) and mirrored by `CallAbi` on
`TerminatorKind.callIndirect` for call-site vs callee ABI compatibility
checking in `evalCallIndirectV2` / `evalCallIndirectTb`. -/
inductive AbiKind where
  | rust
  | c (unwind : Bool)
  | system (unwind : Bool)

/-- Structural equality on `AbiKind` without `Decidable` synthesis. -/
noncomputable def AbiKind.beq : AbiKind → AbiKind → Bool
  | .rust, .rust => true
  | .c u1, .c u2 => u1 == u2
  | .system u1, .system u2 => u1 == u2
  | _, _ => false

/-- Convert a call-site `CallAbi` tag (`TerminatorKind.callIndirect`) to
`AbiKind`. -/
noncomputable def CallAbi.toAbiKind : CallAbi → AbiKind
  | .rust => .rust
  | .c u => .c u
  | .system u => .system u

/-- A MIR basic block (`rustc_middle::mir::BasicBlockData` in
`compiler/rustc_middle/src/mir/mod.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub struct BasicBlockData<'tcx> {
>     pub statements: Vec<Statement<'tcx>>,
>     pub after_last_stmt_debuginfos: StmtDebugInfos<'tcx>,
>     pub terminator: Option<Terminator<'tcx>>,
>     pub is_cleanup: bool,
> }"

Sequential `statements` followed by a `terminator` and the `cleanup`
(`is_cleanup`) unwind-pad marker. -/
structure BasicBlock where
  statements : List StatementKind
  terminator : TerminatorKind
  cleanup : Bool := false

/-- Per-range freeze interval relative to a reborrowed pointee base `[0, size)`
for precise `UnsafeCell` / `&dyn Tr` layout maps (`vendor/lean-miri`
`Miri/TreeBorrows/RetagPipeline.lean:185-197`, commit
`c92d1d9754c9dd585b6b9d6949ae67e5e4665d6a`). All three fields are required
explicitly with no defaults. -/
structure MiriFreezeSpan where
  offset : Nat
  size : Nat
  frozen : Bool

/-- Pointee type facts governing Tree Borrows retagging (`vendor/lean-miri`
`Miri/TreeBorrows/RetagPolicy.lean:28-38`, `RetagPipeline.lean:146-153`, commit
`c92d1d9754c9dd585b6b9d6949ae67e5e4665d6a`). Defaults represent the strictest
ordinary `Freeze + Unpin` sized pointee (`isFreeze := true`, `isUnpin := true`,
`isUnsafeUnpin := true`, `freezeSpans := []`, `isDynTrait := false`), so an
omitted entry never weakens Tree Borrows aliasing checks.

`hasCell` says that every value of the type has an `UnsafeCell` with at least
one byte. `isFreeze` and `freezeSpans` do not show that: an `Option<Cell<u8>>`
can be `None`, and then the reference can lead to a constant in read-only
memory. A claim leaves out callers with `hasCell` memory that is read-only
(`Trusted.MirSemantics.placeSafeTb`), so the default `false` covers more callers
than `true`. -/
structure MiriTypeFacts where
  isFreeze : Bool := true
  isUnpin : Bool := true
  isUnsafeUnpin : Bool := true
  freezeSpans : List MiriFreezeSpan := []
  isDynTrait : Bool := false
  hasCell : Bool := false

/-- Per-body type facts and policy configuration for Profile v3 Tree Borrows
execution (`MirProfileV3Tb`). Carried directly on `Body.tbMeta` so every
captured body binds its `!Freeze` / `UnsafeCell` local and struct-field freeze
maps inside `Trusted.MirAst.Program` rather than an external side table.
Except for `cellVecs`, defaults match the strictest ordinary `Freeze + Unpin`
configuration (`localFacts := []`, `pointeeSizes := []`,
`structFieldFacts := []`, `implicitWrites := true`, `retagSafeUse := true`),
failing closed on any `UnsafeCell`/`Cell` core operation unless explicit
unfrozen facts are supplied.

`cellVecs` says whether a local of the body leads to a `Vec` whose elements have
an `UnsafeCell`, or to one that is itself in an `UnsafeCell`. The other fields
and the types of the locals do not show that. The default of `cellVecs` does not
fail closed: with `false`, a run that starts in the body may use raw pointers
(`Trusted.MirSemantics.tbCallerSafe`). So capture must write `true` for every
body with such a `Vec`, unless another owner in the body rules out raw pointers
anyway (`Trusted.MirSemantics.tyHasBoxTb`). With the strict default, it would
have to write `false` for every other body. -/
structure TbTypeMeta where
  localFacts : List (LocalId × MiriTypeFacts) := []
  pointeeSizes : List (LocalId × Nat) := []
  structFieldFacts : List ((Nat × Nat) × MiriTypeFacts) := []
  implicitWrites : Bool := true
  retagSafeUse : Bool := true
  cellVecs : Bool := false

/-- A MIR function body (`rustc_middle::mir::Body` in
`compiler/rustc_middle/src/mir/mod.rs`, `rust-lang/rust`
`8144389c895da997dbdecaa635e41d6a50be6ffd`):

> "pub struct Body<'tcx> {
>     pub basic_blocks: BasicBlocks<'tcx>,
>     pub phase: MirPhase,
>     pub pass_count: usize,
>     pub source: MirSource<'tcx>,
>     pub source_scopes: IndexVec<SourceScope, SourceScopeData<'tcx>>,
>     pub coroutine: Option<Box<CoroutineInfo<'tcx>>>,
>     pub local_decls: IndexVec<Local, LocalDecl<'tcx>>,
>     pub user_type_annotations: ty::CanonicalUserTypeAnnotations<'tcx>,
>     pub arg_count: usize,
>     pub spread_arg: Option<Local>,
>     ...
> }"

Local slot layout (`compiler/rustc_middle/src/mir/mod.rs`):
- Local `0` (`_0`) is the return place (`locals[0]`).
- Locals `1 .. argumentCount` are the function parameters
  (`locals[1..=argumentCount]`).
- Locals `> argumentCount` are temporaries and user-declared locals.
- For an executable body `isUnsafe` records declared unsafety. Ordinarily
  this is whether the function signature has
  `rustc_hir::Safety::Unsafe` (`compiler/rustc_hir/src/hir.rs`, `rust-lang/rust`
  `8144389c895da997dbdecaa635e41d6a50be6ffd`):

  > "pub enum Safety {
  >     ...
  >     #[default]
  >     Unsafe,
  >     Safe,
  > }"

  For safe target-feature declarations the signature is unsafe but
  `safe_target_features` records "Whether the function was declared safe,
  but has target features". The producer clears `isUnsafe` in this case
  and records the hardware requirement in `targetFeature`.
  https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L82-L87

  Only bodies with `isUnsafe = true` may assume a caller-supplied safety
  precondition in `Trusted.MirSemantics.BodyVerified`.
- `identity` records a producer-supplied definition identity string (such as
  `TyCtxt::def_path_str` in `compiler/rustc_middle/src/ty/print/pretty.rs`,
  line 2193, `rust-lang/rust` `8144389c895da997dbdecaa635e41d6a50be6ffd`, which
  is intended for user output rather than guaranteed unique) used to index
  `Trusted.MirSemantics.Specs.safety`. Single-body unit test fixtures that do
  not use `BodyVerified` / `ProgramVerified` may leave the default
  `identity := ""`; `BodyStaticAdmitted` rejects empty `identity` strings and
  `ProgramVerified` enforces pairwise-distinct identities across all bodies in
  `Program.bodies` (failing closed on any collision) so two functions can never
  silently alias in `Specs.safety`.
- `isExternal` records whether the body is an external stub (such as an item
  stubbed via `#[anneal::assume_stub(reason = "...")]` or `--assume-stub`)
  carrying only its signature (`locals` = `[retTy, paramTys...]`,
  `basicBlocks = []`) rather than a captured executable MIR body. Single-body
  unit test fixtures default `isExternal := false`; MIR producers (such as
  `anneal-rustc-capture`) MUST emit `isExternal` explicitly on every body.
  Profile v1 (`BodyStaticAdmitted`), `BodyStaticAdmittedV2`, and `initStateV2`
  fail closed on any `isExternal = true` body so an external stub can never be
  executed or verified as a `VerifiedEntry`, while `MirProfileV2` admits
  well-formed external stubs exclusively as `AssumedStub` entries requiring
  both `DisclosedGap.assumedExternalCallee` and
  `DisclosedGap.unverifiedDownstream "uninspected_stub_body"` in
  `VerificationEnvelope.gaps`. Because stubbed implementations are excluded
  from MIR capture and are not inspected for `unsafe` code or inline assembly,
  stubbed code may introduce unmodeled effects without any call edge from
  verified code (such as load-time `.init_array` constructors or linker-level
  `.globl` symbol definitions).
- `abi` records the function's calling convention (`AbiKind`). Single-body unit
  test fixtures default `abi := .rust`; MIR producers (such as
  `anneal-rustc-capture`) MUST emit `abi` explicitly on every body. `Body.abi`
  is checked by `Trusted.Framework.bodyMatchesMirSignature`, gated on admitted
  non-unwinding ABIs by `bodyCallAdmittedV2` / `bodyCallAdmittedTb`, and
  compared against the call-site ABI by `evalCallIndirectV2` /
  `evalCallIndirectTb` (faulting `.undefined` on Rust vs `C`/`system` ABI
  mismatch).
- `tbMeta` records per-body Tree Borrows type metadata (`TbTypeMeta`: local and
  struct-field `!Freeze` / `UnsafeCell` freeze maps, optional unsized pointee
  sizes, and retagging flags) consumed by Profile v3 Tree Borrows
  (`MirProfileV3Tb`) across `ValidEntryArgsTb`, `ValidMirReturnValTb`,
  `initStateTbWith`, `evalStepTbWith`, call/return transitions, and
  `stepAccessesV3Tb`. Single-body fixtures default
  `tbMeta := { localFacts := [] }` (treating all omitted locals as strictest
  `Freeze + Unpin`, failing closed on `UnsafeCell`/`Cell` core operations);
  MIR producers under Profile v3 (`anneal-rustc-capture`) MUST emit `tbMeta`
  explicitly whenever a body carries non-default `!Freeze` / `UnsafeCell` local
  or struct-field facts.
-/
structure Body where
  argumentCount : Nat
  locals : List MirTy
  basicBlocks : List BasicBlock
  isUnsafe : Bool := false
  /-- Hardware required on entry, independent of a user safety contract. -/
  targetFeature : X86Requirement := .baseline
  identity : String := ""
  isExternal : Bool := false
  abi : AbiKind := .rust
  vtables : List VTableDesc := []
  tbMeta : TbTypeMeta := { localFacts := [] }

namespace Utf8CompatV435
/-- `List.utf8Encode` byte-list equality for Lean versions where
`List.utf8Encode l` is `(l.flatMap String.utf8EncodeChar).toByteArray`. -/
theorem encodeToList (m : List Char) :
    (List.toByteArray (m.flatMap String.utf8EncodeChar)).data.toList =
      m.flatMap String.utf8EncodeChar :=
  @List.toList_data_toByteArray (m.flatMap String.utf8EncodeChar)
end Utf8CompatV435

namespace Utf8CompatV437
/-- `List.utf8Encode` byte-list equality for Lean versions where
`List.utf8Encode l` is definitionally `⟨⟨l.flatMap String.utf8EncodeChar⟩⟩`. -/
theorem encodeToList (m : List Char) :
    (ByteArray.mk (Array.mk (m.flatMap String.utf8EncodeChar))).data.toList =
      m.flatMap String.utf8EncodeChar :=
  rfl
end Utf8CompatV437

open Utf8CompatV435 Utf8CompatV437 in
/-- Version-portable proof that `(List.utf8Encode m).data.toList` equals
`m.flatMap String.utf8EncodeChar` across Lean toolchains without expanding
`foundation-lock.json` or introducing tactics into `trusted/lean/`. -/
theorem utf8Encode_data_toList (m : List Char) :
    (List.utf8Encode m).data.toList = m.flatMap String.utf8EncodeChar :=
  (fun _ _ h => h) (@Utf8CompatV435.encodeToList) (@Utf8CompatV437.encodeToList)
    (encodeToList m)

/-- Structural extensionality for `Array UInt8` from underlying byte lists. -/
theorem arrayUInt8Ext :
    ∀ {x y : Array UInt8}, x.toList = y.toList → x = y
  | ⟨_⟩, ⟨_⟩, rfl => rfl

/-- Auxiliary lemma relating `List.reverseAux` with an arbitrary accumulator to
appending onto `List.reverseAux xs []`. -/
theorem reverseAuxEqAppend :
    ∀ (xs acc : List UInt8),
      List.reverseAux xs acc = List.reverseAux xs [] ++ acc
  | [], _ => rfl
  | x :: xs, acc =>
    Eq.trans (reverseAuxEqAppend xs (x :: acc))
      (Eq.trans
        (Eq.symm (List.append_assoc (List.reverseAux xs []) [x] acc))
        (congrArg (fun l => l ++ acc) (Eq.symm (reverseAuxEqAppend xs [x]))))

/-- Distributivity of `List.reverseAux` over list append. -/
theorem reverseAuxAppend :
    ∀ (xs ys acc : List UInt8),
      List.reverseAux (xs ++ ys) acc =
        List.reverseAux ys (List.reverseAux xs acc)
  | [], _, _ => rfl
  | x :: xs, ys, acc => reverseAuxAppend xs ys (x :: acc)

/-- Equivalence of computable `List.appendTR` (from `Init.Data.List.Basic`)
and `List.append` on `List UInt8`. -/
theorem appendTREqAppend :
    ∀ (xs ys : List UInt8), List.appendTR xs ys = xs ++ ys
  | [], _ => rfl
  | x :: xs, ys =>
    Eq.trans
      (congrArg (fun l => List.reverseAux l ys) (reverseAuxEqAppend xs [x]))
      (Eq.trans
        (reverseAuxAppend (List.reverseAux xs []) [x] ys)
        (congrArg (List.cons x) (appendTREqAppend xs ys)))

/-- Non-recursive computable list concatenation matching `List.append` on the
head element (`O(1)` WHNF head reduction for `stringIsEmpty` on balanced
`stringAppend` trees) and delegating the tail to `List.appendTR` (from locked
`Init.Data.List.Basic`). -/
def appendBytesLazy (xs ys : List UInt8) : List UInt8 :=
  match xs with
  | [] => ys
  | x :: xs' => x :: List.appendTR xs' ys

/-- Equivalence of `appendBytesLazy` and `List.append` on `List UInt8`. -/
theorem appendBytesLazyEqAppend :
    ∀ (xs ys : List UInt8), appendBytesLazy xs ys = xs ++ ys
  | [], _ => rfl
  | x :: xs', ys => congrArg (List.cons x) (appendTREqAppend xs' ys)

/-- Total, kernel-reducible UTF-8 string concatenation used by
`anneal-rustc-capture` to balance long function identities into `<= 16`-char
`String.ofList` leaves so Lean kernel reduction stays `O(log L)` instead of
hitting `maxRecDepth` inside `List.utf8Encode`.

Uses computable `appendBytesLazy` (built on locked `Init.Data.List.Basic`'s
`List.appendTR`) and intentionally omits `noncomputable` (with zero recursion
and zero `._unsafe_rec` helpers) so captured `Captured.body_*` constants remain
plain computable `def`s on Lean toolchains where `ByteArray.append` /
`List.append` are marked `noncomputable` in bootstrap modules. -/
def stringAppend (a b : String) : String :=
  ⟨⟨⟨appendBytesLazy a.toByteArray.data.toList b.toByteArray.data.toList⟩⟩,
    match a.isValidUTF8, b.isValidUTF8 with
    | ByteArray.IsValidUTF8.intro m1 hm1, ByteArray.IsValidUTF8.intro m2 hm2 =>
      ⟨m1 ++ m2,
        ByteArray.ext
          (arrayUInt8Ext
            (Eq.trans
              (appendBytesLazyEqAppend a.toByteArray.data.toList b.toByteArray.data.toList)
              (Eq.trans
                (congrArg (fun x => x ++ b.toByteArray.data.toList)
                  (Eq.trans (congrArg (fun ba => ba.data.toList) hm1)
                    (utf8Encode_data_toList m1)))
                (Eq.trans
                  (congrArg (fun y => m1.flatMap String.utf8EncodeChar ++ y)
                    (Eq.trans (congrArg (fun ba => ba.data.toList) hm2)
                      (utf8Encode_data_toList m2)))
                  (Eq.trans
                    (Eq.symm (@List.flatMap_append _ _ m1 m2 String.utf8EncodeChar))
                    (Eq.symm (utf8Encode_data_toList (m1 ++ m2))))))))⟩⟩

/-- Capture scope of a `Program`, distinguishing whole-crate verification
(`.crate`, covering every executable body in the compiled crate via
`Trusted.MirSemantics.CrateTheorem`) from selected proof-unit verification
(`.unit`, covering a designated root item and its captured dependencies via
`Trusted.MirSemantics.UnitTheorem`).

Whether a `.crate` capture actually includes every executable body and
reachable callee in the compiled crate is an external obligation of the
capture producer (such as a future `anneal-rustc-capture` emitter), not
checked by the Lean semantics alone.

There are two sanctioned exceptions, and the receipt must list what each
leaves unverified:

- `anneal-rustc-capture --exclude-trait` may omit the local impls of
  `core::fmt::Debug`, `core::fmt::Display`, and `core::error::Error` (and
  items nested in them) from a `.crate` capture. The omitted items must
  contain no `unsafe` functions, user-written `unsafe` blocks, or inline
  assembly, and the producer must show that no included body, constant, or
  promoted body can reach an omitted item. To show this, it may assume that
  the included bodies are verified, as `CrateTheorem` requires. A MIR block
  may therefore refer to an omitted item if the program enters it only where
  the captured body enters an empty `BasicBlock` that ends in
  `TerminatorKind.unsupported`. A run that enters that block faults with
  `.fault .unsupported`. A verified body has no such run, unless a caller
  breaks the safety precondition of an `unsafe` function, or an external stub
  breaks the contract that the claim assumes of it
  (`Trusted.Framework.AssumedStub`). This argument needs a claim about every
  other run. It is not open to a program with trait objects, whose claim
  covers only the vtables in `Body.vtables`, nor to one that is verified by a
  `Trusted.Concurrency.ConcurrentClientClaim`, which covers only the threads
  of a harness. The other claims leave out a run whose caller has exposed
  allocations (FIXME(#221)). It differs from one within the claim only in the
  provenance of the pointers that it casts from integers. No step goes on in
  another way because of that, unless it faults without the provenance.
- A function with type or const parameters has an executable body only for
  each set of arguments. A `.crate` capture includes every such instance whose
  arguments the crate itself determines, even if only a downstream crate runs
  it, but not those that a downstream crate creates with arguments of its own.
  The producer must report each function with a body in the crate's source that
  a downstream crate may instantiate, and each that has no instance at all.

Such a capture covers every executable body except those omitted impls and
downstream instances. -/
inductive VerificationScope where
  | unit
  | crate

/-- Panic handling strategy configured at MIR capture time, matching
`rustc_target::spec::PanicStrategy` in `compiler/rustc_target/src/spec/mod.rs`
(`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "pub enum PanicStrategy {
>     Unwind = \"unwind\",
>     Abort = \"abort\",
>     ImmediateAbort = \"immediate-abort\",
> }"

Capture admits `Unwind` and `Abort` (mapped to `.unwind` and `.abort`):
passing `--panic abort` rejects `ImmediateAbort`, while `--panic unwind`
on an `ImmediateAbort` target captures as `.unwind`. -/
inductive PanicStrategy where
  | unwind
  | abort

/-- The Rust compilation target of a capture. Each constructor names one
`rustc` target triple. `anneal-rustc-capture` admits exactly these triples and
checks the compiler session against the one it records, so code behind
`#[cfg(target_arch = "...")]` belongs to the named target only.

**Data layout.** `CaptureTarget.layoutProfile` gives the layout of each target.
`x86_64` and `aarch64` share one. Their target specifications
(`compiler/rustc_target/src/spec/targets/x86_64_unknown_linux_gnu.rs` and
`compiler/rustc_target/src/spec/targets/aarch64_unknown_linux_gnu.rs`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) both say
"pointer_width: 64," and give these data layouts:

> "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"
> (`x86_64`)
>
> "e-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"
> (`aarch64`)

`rustc` reads them with `TargetDataLayout::parse_from_llvm_datalayout_string`
(`compiler/rustc_abi/src/lib.rs`, same commit):

> "["e"] => dl.endian = Endian::Little,"
>
> "Parse an alignment sequence, possibly in the form
> `<align>[:<preferred_alignment>]`, ignoring the secondary alignment
> specifications."
>
> "_ => {} // Ignore everything else."

So the `aarch64` entries `i8:8:32` and `i16:16:32` give the natural alignments
1 and 2, their second numbers are ignored, and so are `n32:64`, `S128`, and
`Fn32`. Neither string has an aggregate (`a`), 32-bit integer, vector (`v`), or
default pointer (`p:`) entry, so both targets take those from
`TargetDataLayout::default`. Byte order, pointer width, integer, pointer,
aggregate, and vector alignment therefore agree, and one profile (`lp64Layout`)
serves both. Capture still reads every modeled alignment from the session
(`checked_target_alignments` in `trusted/rustc-capture/src/capture/driver.rs`).

`x86_64_unknown_linux_musl.rs` in the same directory has the pointer width and
the data layout of the `x86_64` GNU target, and its CPU:
"base.cpu = "x86-64".into();". What differs is the C library, how it is linked,
and which sanitizers a build can request. "base.crt_static_default = true;"
links the library statically, for which `rustc` also sets
`cfg(target_feature = "crt-static")`.

`x86_64_pc_windows_msvc.rs` has "pointer_width: 64," and this data layout:

> "e-m:w-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

It differs from the first string only in `m:w`, the name mangling of object
files, which the parser ignores like `m:e`. So the layout is that of the
`x86_64` GNU target.

`riscv64gc_unknown_linux_gnu.rs` has "pointer_width: 64," and this data layout:

> "e-m:e-p:64:64-i64:64-i128:128-n32:64-S128"

`p:64:64` gives pointers the size and alignment that the other targets take from
`TargetDataLayout::default`: "pointer_size: Size::from_bits(64)," and
"pointer_align: align(64),". What `rustc` reads of the rest is what it reads of
the first string, without the entries for other address spaces. So the layout is
that of the `x86_64` GNU target. `c_char` is unsigned, as on `aarch64`, and with
"max_atomic_width: Some(64)," there is no `AtomicU128`.

`x86_64_apple_darwin.rs` too has "pointer_width: 64," and differs from the first
string only in the name mangling, `m:o`:

> "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

`wasm32_unknown_unknown.rs` says "pointer_width: 32," and gives the data layout

> "e-m:e-p:32:32-p10:8:8-p20:8:8-i64:64-i128:128-n32:64-S128-ni:1:10:20"

So a pointer is a 32-bit offset into the linear memory of the module, and `u64`
and `u128` have natural alignment (`ilp32Layout`). The address spaces 1, 10 and
20 are for tables and reference types. No type that capture admits is in them.

`msp430_none_elf.rs` says "pointer_width: 16," and gives the data layout

> "e-m:e-p:16:16-i32:16-i64:16-f32:16-f64:16-a:8-n8:16-S16"

So `usize` has 16 bits, and no scalar type has an alignment above 2 bytes
(`msp430Layout`).

The architecture does not decide the width of a pointer.
`x86_64_unknown_linux_gnux32.rs`, the x32 ABI, says "arch: Arch::X86_64," like
the `x86_64` GNU target and has its CPU, but "pointer_width: 32,". Its data
layout is that target's with an entry for pointers, `p:32:32`, so `ilp32Layout`
describes it:

> "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"

Foreign ABIs return floats in SSE registers there, as on `x86_64`, so capture
admits them.

`aarch64_unknown_linux_gnu_ilp32.rs` says "arch: Arch::AArch64," and
"pointer_width: 32,". Its data layout is that of the `aarch64` GNU target with
the entry `p:32:32`, so `ilp32Layout` describes it too:

> "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32"

**ABI.** Calls between captured bodies pass MIR values, so no register or stack
convention is modeled. `Body.abi` records only the source-level `ExternAbi`.
Types of `core::ffi` do differ: `c_char` is signed on `wasm32` and the `x86`,
Apple and Windows targets and unsigned on the others, `c_int` has 16 bits on
`msp430`, and `c_long` has 32 bits on Windows and where pointers have at most 32
bits. Capture reads them from the session's `core`. It admits `extern "system"`
only on Linux.

One convention can change a value. On `i686` a function with a foreign ABI
returns a float in an x87 register, which changes the bits of a signaling NaN
(`compiler/rustc_target/src/callconv/x86.rs`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "Avoid returning floats in x87 registers on x86 as loading and storing from
> x87 registers will quiet signalling NaNs."

`rustc` avoids them for the Rust ABI alone, so capture refuses every other ABI
there (`check_foreign_abi` in `trusted/rustc-capture/src/extract/mod.rs`). The
target requires SSE2 ("base.rustc_abi = Some(RustcAbi::X86Sse2);"), whose
registers keep every bit of a float.

**Atomics.** The specifications set "base.max_atomic_width = Some(64);"
(`x86_64` Linux) and "max_atomic_width: Some(128)," (`aarch64` and macOS) or
"base.max_atomic_width = Some(128);" (Windows), so `AtomicU128` does not exist
on `x86_64` Linux. Only the concurrent machine models atomics, and it
admits only `x86_64-unknown-linux-gnu`, for the reasons given at
`Trusted.Concurrency.concurrentTargetAdmittedV2`. Capture refuses `--concurrent`
for every other target. Without that flag it admits an atomic only behind a raw
pointer, as bytes with the size and the alignment that `rustc` computes
(`trusted/rustc-capture/src/extract/atomic.rs`). So an `AtomicU64` keeps the
alignment 8 on `i686`, where a `u64` has the alignment 4.

**Target features.** `X86Requirement` and `CoreCallOp.x86Detect` describe `x86`
hardware, with pointers of 32 or 64 bits.
`Trusted.MirSemantics.targetMachineAdmittedV2` rejects both on `aarch64`, and
the NEON operations of `CoreCallOp` on every `x86` target. The hard-float
ABI of the `aarch64` targets requires NEON
(`compiler/rustc_target/src/target_features.rs:1229-1231`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "// Everything else is assumed to use a hardfloat ABI. neon and fp-armv8 must
> be enabled."
> "FeatureConstraints { required: &[\"neon\"], incompatible: &[] }"

So a function with `#[target_feature(enable = "neon")]` asks for nothing that
the target lacks, and the program records no requirement for it. Capture checks
that the session has `neon` and refuses every other `aarch64` feature. The
`armv7` target does not enable NEON ("+v7,+vfp3d16,+thumb2,-neon"), and capture
refuses every feature, detector, and intrinsic there. `thumbv6m` has no vector
unit, and the same holds for it and for `msp430`. It also holds for `wasm32`,
whose `simd128` instructions are not modeled.

Nor does an `x86_64` program record the features that its target has on every
processor, such as SSE2. The Windows target has more of them than the GNU one:
"base.features = "+cmpxchg16b,+sse3,+lahfsahf".into();". So has the macOS one,
where "all x86_64/x86 CPUs must be running at least penryn"
(`compiler/rustc_target/src/spec/base/apple/mod.rs`). Capture requires the
session to have exactly the features of the target
(`CaptureTarget::x86_baseline` in `trusted/rustc-capture/src/ir/serialize.rs`)
and those that the program records.

A `riscv64` program names no feature and calls neither an `x86` nor a NEON
operation. Capture refuses there every body of a function with
`#[target_feature]`, every CPU feature detector and every intrinsic of the
architecture.

**`aarch64-linux-android`.** What is said above about `aarch64` holds for this
target too. Its specification
(`compiler/rustc_target/src/spec/targets/aarch64_linux_android.rs`, same commit)
has the pointer width, the data layout string and the atomic width of
`aarch64-unknown-linux-gnu`, so every type has the same layout. It sets no
`rustc_abi`, so the hard-float ABI applies, and it names the feature that this
ABI requires:

> "// the neon (ASIMD) and FP must exist on all android aarch64 targets.
> features: \"+v8a,+neon\".into(),"

**`aarch64-apple-darwin`.** What is said above about `aarch64` holds for this
target too, except that `core::ffi::c_char` is signed. Its specification
(`compiler/rustc_target/src/spec/targets/aarch64_apple_darwin.rs`, same commit)
says "pointer_width: 64," and "max_atomic_width: Some(128)," and gives this data
layout:

> "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"

The parser ignores `m:o` as it does `m:e`. The string has no `i8` or `i16`
entry, so their alignments are those of `TargetDataLayout::default`, which are
the natural ones too:

> "i8_align: align(8),
> i16_align: align(16),"

Every type therefore has the same layout. The specification sets no `rustc_abi`,
so the hard-float ABI applies and requires NEON. The processor that it assumes,
"cpu: \"apple-m1\".into(),", has more features. Capture refuses a function that
asks for one of them, as on the other `aarch64` targets.

**`aarch64-pc-windows-msvc`.** What is said above about `aarch64` holds for this
target too, except that `core::ffi::c_char` is signed. Its specification
(`compiler/rustc_target/src/spec/targets/aarch64_pc_windows_msvc.rs`, same
commit) says "pointer_width: 64," and "base.max_atomic_width = Some(128);" and
gives this data layout:

> "e-m:w-p270:32:32-p271:32:32-p272:64:64-p:64:64-i32:32-i64:64-i128:128-n32:64-S128-Fn32"

The parser ignores `m:w` too. The entries `p:64:64` and `i32:32` repeat values
of `TargetDataLayout::default`, which also gives those of `i8` and `i16`:

> "i8_align: align(8),
> i16_align: align(16),
> i32_align: align(32),"
>
> "pointer_size: Size::from_bits(64),
> pointer_align: align(64),"

Every type therefore has the same layout. The specification sets no `rustc_abi`,
so the hard-float ABI applies. The specification enables the feature that this
ABI requires: "base.features = \"+v8a,+neon\".into();"

**`aarch64_be-unknown-linux-gnu`.** This is `aarch64-unknown-linux-gnu` in the
other byte order
(`compiler/rustc_target/src/spec/targets/aarch64_be_unknown_linux_gnu.rs`, same
commit):

> "pointer_width: 64,"
> "data_layout: \"E-m:e-p270:32:32-p271:32:32-p272:64:64-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32\".into(),"
> "arch: Arch::AArch64,"
> "features: \"+v8a,+outline-atomics\".into(),"
> "max_atomic_width: Some(128),"
> "endian: Endian::Big,"

Its data layout is the string of `aarch64` with "E" as the first component, so
every size and alignment is the same and only the order of the bytes in memory
differs (`Trusted.MirSemantics.targetByteOrder`). It has the hard-float ABI and
NEON too, so everything above about the ABI, the atomics and the features of
`aarch64` applies to it.

**`aarch64-unknown-none-softfloat`.** This bare-metal target has the data layout
of `aarch64-unknown-linux-gnu`, but neither an operating system nor `std`
(`compiler/rustc_target/src/spec/targets/aarch64_unknown_none_softfloat.rs`,
same commit):

> "cfg_abi: CfgAbi::SoftFloat,"
> "rustc_abi: Some(RustcAbi::Softfloat),"
> "features: \"+v8a,+strict-align,-neon\".into(),"
> "max_atomic_width: Some(128),"
> "std: Some(false),"

Its soft-float ABI excludes NEON
(`compiler/rustc_target/src/target_features.rs:1220-1225`, same commit):

> "The only way to ensure a consistent softfloat ABI
> on aarch64 is to never enable `fp-armv8`, so we enforce that.
> In Rust we tie `neon` and `fp-armv8` together, therefore `neon` is the
> feature we have to mark as incompatible."
> "FeatureConstraints { required: &[], incompatible: &[\"neon\"] }"

No `cfg(target_feature)` is set by default, and capture admits no other feature.
A program for this target therefore has no NEON operation
(`Trusted.MirSemantics.targetMachineAdmittedV2`). A function with
`#[target_feature(enable = "neon")]` still compiles, with the lint
`aarch64_softfloat_neon`: "enabling the `neon` target feature on the current
target is unsound due to ABI issues". Capture refuses to translate its body. It
can only be an external stub (`Body.isExternal`), and no execution that calls
one has a result.

**`s390x-unknown-linux-gnu`.** This big-endian target has 64-bit pointers and a
layout of its own (`s390xLayout`). Its specification
(`compiler/rustc_target/src/spec/targets/s390x_unknown_linux_gnu.rs`, same
commit) says:

> "base.endian = Endian::Big;"
> "// z10 is the oldest CPU supported by LLVM"
> "base.cpu = \"z10\".into();"
> "base.max_atomic_width = Some(128);"

It enables no target feature. A program has neither an x86 part nor a NEON
operation, and capture refuses every feature, detector, and intrinsic.

**`powerpc-unknown-linux-gnu`.** This target is big-endian and has 32-bit
pointers. Its specification
(`compiler/rustc_target/src/spec/targets/powerpc_unknown_linux_gnu.rs`, same
commit) says:

> "base.max_atomic_width = Some(32);"
> "pointer_width: 32,"
> "data_layout: \"E-m:e-p:32:32-Fn32-i64:64-n32\".into(),"
> "endian: Endian::Big,"
> "features: \"+secure-plt\".into(),"

`u64` is 8-byte aligned (`i64:64`). There is no `i128` entry, so `u128` is too,
and no aggregate entry, so aggregates have alignment 1. These are the values of
32-bit Arm, and `arm32Layout` serves both. `secure-plt` concerns only the calls
that the linker resolves. The target has neither x86 instructions nor NEON.

**Strict alignment.** `thumbv6m_none_eabi.rs` sets
"features: "+strict-align,+atomics-32".into(),", because "The ARMv6-M
architecture doesn't support unaligned loads/stores". The semantics needs no
rule for this. On every target it refuses a typed access at an address that is
not aligned for the type (`Trusted.MirSemantics.isAligned`), and an unaligned
read in Rust is a read of bytes. -/
inductive CaptureTarget where
  | x86_64UnknownLinuxGnu
  | aarch64UnknownLinuxGnu
  | x86_64UnknownLinuxMusl
  | x86_64PcWindowsMsvc
  | riscv64gcUnknownLinuxGnu
  | x86_64AppleDarwin
  | aarch64LinuxAndroid
  | aarch64AppleDarwin
  | aarch64PcWindowsMsvc
  | aarch64BeUnknownLinuxGnu
  | aarch64UnknownNoneSoftfloat
  | armv7UnknownLinuxGnueabihf
  | s390xUnknownLinuxGnu
  | powerpcUnknownLinuxGnu
  | thumbv6mNoneEabi
  | wasm32UnknownUnknown
  | msp430NoneElf
  | i686UnknownLinuxGnu
  | x86_64UnknownLinuxGnux32
  | aarch64UnknownLinuxGnuIlp32

/-- The data layout of 32-bit Arm targets and of `powerpc`. The specification of
`armv7-unknown-linux-gnueabihf`
(`compiler/rustc_target/src/spec/targets/armv7_unknown_linux_gnueabihf.rs`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) says
"pointer_width: 32," and gives the data layout

> "e-m:e-p:32:32-Fi8-i64:64-v128:64:128-a:0:32-n32-S64"

`u64` is 8-byte aligned (`i64:64`). The string has no `i128` entry, and
`TargetDataLayout::parse_from_llvm_datalayout_string` then takes the alignment
of the largest smaller integer (`compiler/rustc_abi/src/lib.rs`, same commit):

> "// Default alignment for i128 is decided by taking the alignment of
> // largest-sized i{64..=128}."

So `u128` is 8-byte aligned too. `a:0:32` gives aggregates alignment 1, because
`Align::from_bytes` reads 0 as 1:

> "// Treat an alignment of 0 bytes like 1-byte alignment."

The other integers have the natural alignment of `TargetDataLayout::default`.

`thumbv6m_none_eabi.rs` in the same directory has the same pointer width and the
same data layout. -/
@[reducible] def arm32Layout : TargetLayoutProfile where
  ptrWidth := .p32
  aligns := {
    i8AlignLog2 := 0
    i16AlignLog2 := 1
    i32AlignLog2 := 2
    i64AlignLog2 := 3
    i128AlignLog2 := 3
    ptrAlignLog2 := 2
    aggregateAlignLog2 := 0 }
  vecLayout := { capWordIdx := 0, ptrWordIdx := 1, lenWordIdx := 2 }
  maxAlignLog2 := 29

/-- The data layout of `s390x-unknown-linux-gnu`. Its specification
(`compiler/rustc_target/src/spec/targets/s390x_unknown_linux_gnu.rs`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) says
"pointer_width: 64," and gives the data layout

> "E-S64-m:e-i1:8:16-i8:8:16-i64:64-f128:64-v128:64-a:8:16-n32:64"

There is no `i128` entry, so `u128` has the alignment of `u64`, 8 bytes, as for
`arm32Layout`. The first number after `i8` and `a` is the ABI alignment in bits,
so `u8` and aggregates have alignment 1. Pointers and the other integers are
aligned as in `lp64Layout`. The specification also says "base.min_global_align =
Some(Align::from_bits(16).unwrap());", so a constant can be aligned to 2 bytes
where its type needs less. -/
@[reducible] def s390xLayout : TargetLayoutProfile where
  ptrWidth := .p64
  aligns := {
    i8AlignLog2 := 0
    i16AlignLog2 := 1
    i32AlignLog2 := 2
    i64AlignLog2 := 3
    i128AlignLog2 := 3
    ptrAlignLog2 := 3
    aggregateAlignLog2 := 0 }
  vecLayout := { capWordIdx := 0, ptrWordIdx := 1, lenWordIdx := 2 }
  maxAlignLog2 := 29

/-- The layout of 32-bit little-endian targets whose integers have natural
alignment (`p:32:32`, `i64:64-i128:128`). -/
@[reducible] def ilp32Layout : TargetLayoutProfile where
  ptrWidth := .p32
  aligns := {
    i8AlignLog2 := 0
    i16AlignLog2 := 1
    i32AlignLog2 := 2
    i64AlignLog2 := 3
    i128AlignLog2 := 4
    ptrAlignLog2 := 2
    aggregateAlignLog2 := 0 }
  vecLayout := { capWordIdx := 0, ptrWordIdx := 1, lenWordIdx := 2 }
  maxAlignLog2 := 29

/-- The layout of `msp430-none-elf` (`p:16:16-i32:16-i64:16`). The string has no
entry for `i128`, and `parse_from_llvm_datalayout_string` then takes the
alignment of `i64`: "Default alignment for i128 is decided by taking the
alignment of largest-sized i{64..=128}." `i16` keeps the default of 2 bytes. No
type is aligned to more than `2^14` bytes, because `parse_alignment`
(`compiler/rustc_attr_parsing/src/attributes/repr.rs`) refuses an "alignment
larger than `isize::MAX` bytes". -/
@[reducible] def msp430Layout : TargetLayoutProfile where
  ptrWidth := .p16
  aligns := {
    i8AlignLog2 := 0
    i16AlignLog2 := 1
    i32AlignLog2 := 1
    i64AlignLog2 := 1
    i128AlignLog2 := 1
    ptrAlignLog2 := 1
    aggregateAlignLog2 := 0 }
  vecLayout := { capWordIdx := 0, ptrWordIdx := 1, lenWordIdx := 2 }
  maxAlignLog2 := 14

/-- The data layout of `i686-unknown-linux-gnu`. Its specification
(`compiler/rustc_target/src/spec/targets/i686_unknown_linux_gnu.rs`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) says
"pointer_width: 32," and gives the data layout

> "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"

The string has no `i64` entry, so `u64` keeps the alignment of
`TargetDataLayout::default` (`compiler/rustc_abi/src/lib.rs`, same commit),
which is 4 bytes:

> "i64_align: align(32),"

`f64:32:64` gives `f64` that alignment too, `i128:128` gives `u128` its natural
one, and `p:32:32` gives pointers theirs. The smaller integers keep their
default alignment, which is natural, and so do aggregates, for which it is 1
byte. -/
@[reducible] def i686Layout : TargetLayoutProfile where
  ptrWidth := .p32
  aligns := {
    i8AlignLog2 := 0
    i16AlignLog2 := 1
    i32AlignLog2 := 2
    i64AlignLog2 := 2
    i128AlignLog2 := 4
    ptrAlignLog2 := 2
    aggregateAlignLog2 := 0 }
  vecLayout := { capWordIdx := 0, ptrWordIdx := 1, lenWordIdx := 2 }
  maxAlignLog2 := 29

/-- The data layout of a target. `Trusted.MirSemantics.CrateTheoremV2` runs a
program with the layout of `Program.target`, and
`Trusted.MirSemantics.initStateV2` checks `Program.pointerWidthBits` against
it. Capture compares the same values with the compiler session
(`checked_target_alignments` in `trusted/rustc-capture/src/capture/driver.rs`).
-/
@[reducible] noncomputable def CaptureTarget.layoutProfile :
    CaptureTarget → TargetLayoutProfile
  | .x86_64UnknownLinuxGnu => lp64Layout
  | .aarch64UnknownLinuxGnu => lp64Layout
  | .x86_64UnknownLinuxMusl => lp64Layout
  | .x86_64PcWindowsMsvc => lp64Layout
  | .riscv64gcUnknownLinuxGnu => lp64Layout
  | .x86_64AppleDarwin => lp64Layout
  | .aarch64LinuxAndroid => lp64Layout
  | .aarch64AppleDarwin => lp64Layout
  | .aarch64PcWindowsMsvc => lp64Layout
  | .aarch64BeUnknownLinuxGnu => lp64Layout
  | .aarch64UnknownNoneSoftfloat => lp64Layout
  | .armv7UnknownLinuxGnueabihf => arm32Layout
  | .s390xUnknownLinuxGnu => s390xLayout
  | .powerpcUnknownLinuxGnu => arm32Layout
  | .thumbv6mNoneEabi => arm32Layout
  | .wasm32UnknownUnknown => ilp32Layout
  | .msp430NoneElf => msp430Layout
  | .i686UnknownLinuxGnu => i686Layout
  | .x86_64UnknownLinuxGnux32 => ilp32Layout
  | .aarch64UnknownLinuxGnuIlp32 => ilp32Layout

/-- A complete MIR program unit: function bodies indexed by `DefId`, an entry
function `entryDefId`, the captured target's pointer width `pointerWidthBits`,
the MIR semantic profile version `mirProfileVersion`, the capture scope
`scope`, whether the program was compiled with runtime overflow checks
`overflowChecks`, the x86 feature of that compilation `targetFeature`, and the
compilation target `target`.

1. **Target pointer width (`pointerWidthBits`):**
   `pointerWidthBits` records the target layout that `rustc` used when it
   lowered the program. `rustc` sizes `isize` and `usize` by the target data
   layout's pointer width (`compiler/rustc_middle/src/ty/layout.rs` and
   `compiler/rustc_abi/src/lib.rs`, `rust-lang/rust`
   `8144389c895da997dbdecaa635e41d6a50be6ffd`):

   > "ty::IntTy::Isize => cx.data_layout().ptr_sized_integer(),"
   > (`IntegerExt::from_int_ty`)
   >
   > "match self.pointer_offset().bits() { 16 => I16, 32 => I32, 64 => I64, ..."
   > (`TargetDataLayout::ptr_sized_integer`)

   `IntWidth.byteSize` takes the size of `isize`/`usize` from the target's
   `TargetLayoutProfile`. `Trusted.MirSemantics.initStateV2` rejects any program
   whose `pointerWidthBits` is not the pointer width of the profile that it runs
   with, and `Trusted.MirSemantics.initState` and
   `Trusted.Correspondence.initRefState` any whose `pointerWidthBits` is not
   `64`, with `FaultKind.unsupported` (`.blocked`).

2. **MIR semantic profile version (`mirProfileVersion`):**
   `mirProfileVersion` pins the contract version of the post-cleanup runtime MIR
   semantic profile shared between `anneal-rustc-capture` (`rust-lang/rust`
   `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), `Trusted.MirSemantics`, and
   `Trusted.Correspondence` (`vendor/lean-miri` upstream `rustc` reference
   `8144389c895da997dbdecaa635e41d6a50be6ffd`). Both `initState` and
   `initRefState` fail closed with `FaultKind.unsupported` (`.blocked`)
   whenever `p.mirProfileVersion ≠ 1`.

3. **Runtime overflow checks (`overflowChecks`):**
   `overflowChecks` records whether `rustc` lowered the program with
   `-Coverflow-checks=yes`, which guards each checked `+`, `-`, `*`, `<<`,
   `>>`, and unary `-` with an `Assert` terminator. `evalStepV2` reads it: a
   failed optional overflow check is a panic (as the other failed safe checks
   are) only when `overflowChecks = true`, because codegen elides
   such checks when overflow checks are off. It also lets a specification
   state which compilation it describes.

4. **Build target feature (`targetFeature`):**
   `targetFeature` records the x86 features that `-Ctarget-feature` enabled for
   every function that the capturing session compiled, or `.baseline` for the
   target's default. The session has already evaluated the crate's own
   `cfg!(target_feature = "...")` from it, so the results are constants in the
   captured bodies. A constant from another crate, which was built earlier,
   keeps the value of that build, whose features the field does not record.
   Only `Trusted.MirSemantics.targetCallsAdmittedV2` reads the field, to
   decide which callees any body may enter. The semantics models no
   processor. Neither this field nor a theorem about the program states that a
   machine has the feature. The verification receipt states that assumption.

5. **Compilation target (`target`):**
   `target` names the Rust target triple (`CaptureTarget`) that `rustc`
   compiled for. Captures of one crate for two targets can otherwise be equal
   terms, so every claim about a `Program` states through this field which
   build it is about.

**Producer obligations:** `Program.pointerWidthBits`,
`Program.mirProfileVersion`, and `Program.scope` carry no defaults so every
`Program` literal (both hand-written canaries and serialized captures) must
state the target layout, profile contract, and intended verification scope
explicitly rather than silently inheriting accepted or `.unit` values.
The remaining Lean field defaults across `Trusted.MirAst` exist solely for
concise hand-written canary literals. Defaults equal to empty, unprojected,
or non-cleanup values (`BasicBlock.cleanup := false`, `Place.projection := []`,
`Body.vtables := []`, `Body.tbMeta := { localFacts := [] }`, and
`Program.vtables := []`) fail closed on any missing vtable descriptor (`[]`
rejects all `dyn Trait` operations unless coherent non-empty vtable descriptors
are explicitly supplied) and default omitted Tree Borrows locals to strictest
`Freeze + Unpin` (`MiriTypeFacts` / `TbTypeMeta` defaults reject interior
mutation through shared references and `UnsafeCell`/`Cell` core ops unless
explicit unfrozen facts are supplied),
`Program.entryDefId := 0` selects body `0` as the entry point,
`Program.targetFeature := .baseline` licenses no x86 callee by itself, and
`Program.overflowChecks := false` and
`Program.target := .x86_64UnknownLinuxGnu` match the default capture
configuration. The `target` default does not fail closed: a producer that
omitted the field would label any capture `x86_64`, so the capture driver
writes it in every program.
The remaining defaults fail closed: `Body.isUnsafe := false` withholds
caller safety preconditions, `Body.identity := ""` is rejected by
`BodyStaticAdmitted`, `Body.isExternal := false` prevents accidental stub
waivers on non-external bodies, and `Program.hasLocalPanicHandler := true`
keeps every panic, such as a failing safe assertion, `.fault .unsupported`,
whatever `Program.panicStrategy` is. Any serializer or MIR
producer (such as `anneal-rustc-capture`) MUST explicitly populate all of these
fields—`pointerWidthBits` (from the compiled target's data layout),
`mirProfileVersion` (from the capture profile contract), `scope`, `entryDefId`,
`overflowChecks` (from the compiler session), `panicStrategy`,
`hasLocalPanicHandler`, `target` (checked against the compiler session),
`targetFeature` and `Body.targetFeature` (when above baseline),
`Body.isUnsafe`, `Body.identity`, `Body.isExternal`,
`Body.abi`, `Body.tbMeta` (under Profile v3 when any local or struct field is
`!Freeze`), `BasicBlock.cleanup` (from `BasicBlockData::is_cleanup`), and
`Place.projection` (from `Place::projection`). Likewise, when `scope = .crate`,
completeness of `bodies` (ensuring every executable body and reachable callee
in the crate is included, apart from the exceptions described on
`VerificationScope`) is an external producer obligation, not checked by
`Trusted.MirSemantics` alone. -/
structure Program where
  bodies : List Body
  entryDefId : DefId := 0
  pointerWidthBits : Nat
  mirProfileVersion : Nat
  scope : VerificationScope
  overflowChecks : Bool := false
  panicStrategy : PanicStrategy := .unwind
  hasLocalPanicHandler : Bool := true
  vtables : List VTableDesc := []
  /-- Hardware that the session's build assumes, on top of each body's own. -/
  targetFeature : X86Requirement := .baseline
  target : CaptureTarget := .x86_64UnknownLinuxGnu

end Trusted.MirAst

end

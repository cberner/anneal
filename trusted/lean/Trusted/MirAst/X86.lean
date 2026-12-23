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
public import Init.Data.List.Basic

@[expose] public section

namespace Trusted.MirAst

/-!
# x86 CPU Features (`Trusted.MirAst.X86`)

The features that an x86 function can require of its caller and that a program
can detect, with the features that each of them implies.
-/

/-- An x86 CPU feature. A constructor is the name of the feature in `rustc` or
`std_detect` with `.` and `-` replaced by `_`, as in the detector functions of
`std_detect` (`sse4_1: "sse4.1"`).

The constructors before `avx512er` are the features of the pinned table
`X86_FEATURES` that a function can enable, in the order of the table. The table
marks its four other entries (`retpoline-*` and `soft-float`) as `Forbidden`:
"This feature can not be set via `-Ctarget-feature` or `#[target_feature]`".
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/target_features.rs#L34-L37
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/target_features.rs#L406-L537

The last four have a detector, but the compiler does not know them: `std_detect`
declares them "without cfg check: true". Of the others, `fma4`, `lahfsahf`,
`prfchw`, and `x87` have no detector.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/arch/x86.rs#L125-L282 -/
inductive X86Feature where
  | adx | aes | amx_avx512 | amx_bf16 | amx_complex | amx_fp8 | amx_fp16
  | amx_int8 | amx_movrs | amx_tf32 | amx_tile | apxf | avx | avx2 | avx10_1
  | avx10_2 | avx512bf16 | avx512bitalg | avx512bw | avx512cd | avx512dq
  | avx512f | avx512fp16 | avx512ifma | avx512vbmi | avx512vbmi2 | avx512vl
  | avx512vnni | avx512vp2intersect | avx512vpopcntdq | avxifma | avxneconvert
  | avxvnni | avxvnniint8 | avxvnniint16 | bmi1 | bmi2 | clflushopt
  | cmpxchg16b | ermsb | f16c | fma | fma4 | fxsr | gfni | kl | lahfsahf
  | lzcnt | movbe | movrs | pclmulqdq | popcnt | prfchw | rdrand | rdseed | rtm
  | sha | sha512 | sm3 | sm4 | sse | sse2 | sse3 | sse4_1 | sse4_2 | sse4a
  | ssse3 | tbm | vaes | vpclmulqdq | widekl | x87 | xop | xsave | xsavec
  | xsaveopt | xsaves
  | avx512er | avx512pf | mmx | tsc

/-- Equality of features, by constructor index. -/
noncomputable def X86Feature.beq (a b : X86Feature) : Bool :=
  Nat.beq a.ctorIdx b.ctorIdx

/-- The features that `f` implies directly, the `ImpliedFeatures` of its row in
the pinned table. For example, the table has
`("avx512f", Stable, &["avx2", "fma", "f16c"])` and
`("avx512bw", Stable, &["avx512f"])`. "If feature A "implies" feature B, then:
when A gets enabled (via `-Ctarget-feature` or `#[target_feature]`), we also
enable B". For every function that it captures, capture compares the closure
under this table with the one that the compiler computed
(`mir_shared::x86_requirement`).
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/target_features.rs#L144-L149
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/target_features.rs#L406-L537 -/
noncomputable def X86Feature.implied : X86Feature → List X86Feature
  | .aes | .gfni | .kl | .pclmulqdq | .sha => [.sse2]
  | .amx_avx512 | .amx_bf16 | .amx_complex | .amx_fp8 | .amx_fp16 | .amx_int8
  | .amx_movrs | .amx_tf32 => [.amx_tile]
  | .avx => [.sse4_2]
  | .avx2 | .f16c | .fma | .sm3 => [.avx]
  | .avx10_1 =>
    [.avx512bf16, .avx512bitalg, .avx512bw, .avx512cd, .avx512dq, .avx512f,
      .avx512fp16, .avx512ifma, .avx512vbmi, .avx512vbmi2, .avx512vl,
      .avx512vnni, .avx512vpopcntdq]
  | .avx10_2 => [.avx10_1, .avxvnni, .avxvnniint8, .avxvnniint16]
  | .avx512bf16 | .avx512bitalg | .avx512fp16 | .avx512vbmi | .avx512vbmi2 =>
    [.avx512bw]
  | .avx512bw | .avx512cd | .avx512dq | .avx512ifma | .avx512vl | .avx512vnni
  | .avx512vp2intersect | .avx512vpopcntdq => [.avx512f]
  | .avx512f => [.avx2, .fma, .f16c]
  | .avxifma | .avxneconvert | .avxvnni | .avxvnniint8 | .avxvnniint16
  | .sha512 | .sm4 => [.avx2]
  | .fma4 => [.avx, .sse4a]
  | .sse2 => [.sse]
  | .sse3 => [.sse2]
  | .sse4_1 => [.ssse3]
  | .sse4_2 => [.sse4_1]
  | .sse4a | .ssse3 => [.sse3]
  | .vaes => [.avx2, .aes]
  | .vpclmulqdq => [.avx, .pclmulqdq]
  | .widekl => [.kl]
  | .xop => [.fma4, .avx, .sse4a]
  | .xsavec | .xsaveopt | .xsaves => [.xsave]
  | .adx | .amx_tile | .apxf | .bmi1 | .bmi2 | .clflushopt | .cmpxchg16b
  | .ermsb | .fxsr | .lahfsahf | .lzcnt | .movbe | .movrs | .popcnt | .prfchw
  | .rdrand | .rdseed | .rtm | .sse | .tbm | .x87 | .xsave
  | .avx512er | .avx512pf | .mmx | .tsc => []

/-- The CPU features that a function or the build of a program requires beyond
the baseline of the target. The list is read as a set and stands for its
features together with everything that they imply (`x86Closure`). -/
abbrev X86Requirement := List X86Feature

/-- No feature beyond the baseline. A captured module uses the names of this set
and of the next two, which most code needs. -/
abbrev X86Requirement.baseline : X86Requirement := []

/-- AVX2 and what it implies. -/
abbrev X86Requirement.avx2 : X86Requirement := [.avx2]

/-- AVX-512F and what it implies. -/
abbrev X86Requirement.avx512f : X86Requirement := [.avx512f]

/-- Whether `fs` contains `f`. -/
noncomputable def x86Has (fs : List X86Feature) (f : X86Feature) : Bool :=
  fs.any (X86Feature.beq f)

/-- Add `f` and what it implies in at most `n` steps to `seen`. A feature that
is already in `seen` came with what it implies. -/
noncomputable def x86AddClosure : Nat → List X86Feature → X86Feature →
    List X86Feature
  | 0, seen, f => f :: seen
  | n + 1, seen, f =>
    if x86Has seen f then seen
    else f.implied.foldl (x86AddClosure n) (f :: seen)

/-- `fs` and everything that it implies: "Implied target features have their own
implied target features, so we traverse the map until there are no more features
to add." The longest chain in the table leads from `avx10_2` to `sse` in 12
steps.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/target_features.rs#L1117-L1134 -/
noncomputable def x86Closure (fs : List X86Feature) : List X86Feature :=
  fs.flatMap (x86AddClosure 12 [])

end Trusted.MirAst

end

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.State

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

/-!
# x86 Feature Coverage and Dispatch (`Trusted.MirSemantics.X86Dispatch`)

Which CPU features a body has when it calls a function that requires some. Rust
leaves the check to the author of an `unsafe` block. Here a call is admitted
only if each required feature is one that every such CPU has, that the build or
the body itself requires, or that a detector reported on every path to the call.
-/

/-- The features that every CPU of an x86 target has besides those that these
imply. The target specifications say `base.cpu = "x86-64".into();` or, for
`i686`, `base.cpu = "pentium4".into();`. The one for Windows adds
"+cmpxchg16b,+sse3,+lahfsahf", and the one for macOS has the CPU `penryn`.
Capture checks that each session enables exactly the features that the compiler
reports for that CPU (`CaptureTarget::x86_baseline`) and those of the recorded
build (`capture::driver::check_target_feature_sets`). No other CPU has an x86
feature.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_unknown_linux_gnu.rs#L7
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/i686_unknown_linux_gnu.rs#L20
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/targets/x86_64_pc_windows_msvc.rs#L5-L6
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/base/apple/mod.rs#L63-L67 -/
noncomputable def x86Baseline : CaptureTarget → X86Requirement
  | .x86_64UnknownLinuxGnu | .x86_64UnknownLinuxMusl | .i686UnknownLinuxGnu
  | .x86_64UnknownLinuxGnux32 => [.fxsr, .sse2, .x87]
  | .x86_64PcWindowsMsvc => [.cmpxchg16b, .fxsr, .lahfsahf, .sse3, .x87]
  | .x86_64AppleDarwin => [.cmpxchg16b, .fxsr, .lahfsahf, .sse4_1, .x87]
  | .aarch64UnknownLinuxGnu | .riscv64gcUnknownLinuxGnu | .aarch64LinuxAndroid
  | .aarch64AppleDarwin | .aarch64PcWindowsMsvc | .aarch64BeUnknownLinuxGnu
  | .aarch64UnknownNoneSoftfloat | .armv7UnknownLinuxGnueabihf
  | .s390xUnknownLinuxGnu | .powerpcUnknownLinuxGnu | .thumbv6mNoneEabi
  | .wasm32UnknownUnknown | .msp430NoneElf | .aarch64UnknownLinuxGnuIlp32 => []

/-- The features that every run of `body` can rely on: those of the target, of
the build and of the function itself. -/
noncomputable def x86Available (p : Program) (body : Body) : X86Requirement :=
  x86Baseline p.target ++ p.targetFeature ++ body.targetFeature

/-- Whether every CPU that has `available` has the single feature `f`. -/
noncomputable def x86Implies (available : X86Requirement) (f : X86Feature) :
    Bool :=
  x86Has (x86Closure available) f

/-- Whether every CPU that has `available` has all that `required` stands for.
What the named features imply needs no check of its own, because the closure of
`available` contains it if it contains them. -/
noncomputable def coversX86 (available required : X86Requirement) : Bool :=
  required.all (x86Implies available)

-- RUSTC-WORKAROUND(#127): six detectors do not check all that they imply.
/-- The implied features of `f` that a positive answer of its detector does not
establish. `std_detect` reads the features of AVX only "if os_avx_support", that
is, if the operating system saves the vector registers. It does not make this
check, or any other that covers AVX, for four features that imply AVX:

> "let f16c = enable(proc_info_ecx, 29, Feature::f16c);"
> "enable(extended_features_ecx, 9, Feature::vaes);"
> "enable(extended_features_ecx, 10, Feature::vpclmulqdq);"
> "enable(extended_proc_info_ecx, 11, Feature::xop);"

`fma4`, which `xop` implies, has no detector at all. `widekl` implies `kl`, but
each has its own bit of CPUID leaf 19H:

> "enable(ebx, 0, Feature::kl);"
> "enable(ebx, 2, Feature::widekl);"

According to the Intel SDM (Vol. 2A, CPUID), bit 0 means that "the AES Key
Locker instructions are fully enabled" and bit 2 that "the AES wide Key Locker
instructions are supported". A CPU whose operating system does not use Key
Locker can set the second without the first. For `avx10_2` the condition is
"avx10_version >= 2 && avxvnni && avxvnniint8 && avxvnniint16", but the last two
variables hold the answers for `avxifma` and `avxvnniint8`. A program that needs
these features must ask for them separately.

For every other feature, `std_detect` makes the same checks of the operating
system as for the features that it implies. A wrong answer then needs a CPU that
has a feature without one that it implies. That there is none is an assumption,
which receipts disclose.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/os/x86.rs#L109-L164
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/os/x86.rs#L231-L308 -/
noncomputable def x86Unchecked : X86Feature → List X86Feature
  | .f16c | .vpclmulqdq => [.avx]
  | .vaes => [.avx2]
  | .xop => [.avx, .fma4]
  | .avx10_2 => [.avxvnniint16]
  | .widekl => [.kl]
  | _ => []

/-- Whether the answer `true` of the detector for `d` establishes `f`. A call
relies on this only for a `d` that its callee needs (`x86CallCovered`). -/
noncomputable def x86Reports (d f : X86Feature) : Bool :=
  X86Feature.beq d f ||
    x86Has (x86Closure (d.implied.filter (fun g => !x86Has (x86Unchecked d) g))) f

/-- The locals that `body` borrows. A write through a pointer could change
them. -/
noncomputable def borrowedLocals (body : Body) : List LocalId :=
  body.basicBlocks.flatMap (fun bb => bb.statements.flatMap (fun stmt =>
    match stmt with
    | .assign _ (.ref _ p) | .assign _ (.addressOf _ p)
    | .assign _ (.fakeAddressOf p) => [p.localId]
    | _ => []))

/-- The locals of `S` that are not borrowed. Of the locals that hold `false`,
only these still do after a write through a pointer. -/
noncomputable def notBorrowed (borrowed S : List LocalId) : List LocalId :=
  S.filter (fun l => !natListContains l borrowed)

/-- Whether `op` reads `false`, if the locals `S` hold `false`. -/
noncomputable def readsFalse (S : List LocalId) : Operand → Bool
  | .constant ⟨.bool, .scalar bits⟩ => Nat.beq bits.toNat 0
  | .copy ⟨l, []⟩ | .move ⟨l, []⟩ => natListContains l S
  | _ => false

/-- Update the locals `S` that hold `false` for a write to local `l`. -/
noncomputable def writeFalse (l : LocalId) (isFalse : Bool)
    (S : List LocalId) : List LocalId :=
  let rest := S.filter (fun k => !Nat.beq k l)
  if isFalse then l :: rest else rest

/-- Update the locals `S` that hold `false` for a write of an unknown value to
`p`. If `p` is not a whole local, the write can go through a pointer. -/
noncomputable def writeUnknown (borrowed : List LocalId) (p : Place)
    (S : List LocalId) : List LocalId :=
  let rest := writeFalse p.localId false S
  if p.projection.isEmpty then rest else notBorrowed borrowed rest

/-- The locals that hold `false` after `stmt`. Storage markers leave a local
without a value, so nothing can read `true` from it afterwards either. -/
noncomputable def falseAfter (borrowed : List LocalId) (S : List LocalId) :
    StatementKind → List LocalId
  | .assign ⟨l, []⟩ (.use op) => writeFalse l (readsFalse S op) S
  | .assign p _ | .setDiscriminant p _ => writeUnknown borrowed p S
  | .intrinsicCopyNonoverlapping _ _ _ _ => notBorrowed borrowed S
  | .storageLive _ | .storageDead _ | .nop | .placeMention _
  | .intrinsicAssume _ | .unsupported => S

/-- The edge to the block where a call returns. -/
noncomputable def returnEdge (b : Option BasicBlockId) (S : List LocalId) :
    List (BasicBlockId × List LocalId) :=
  match b with
  | some b => [(b, S)]
  | none => []

/-- The edge to the block that cleans up when a callee unwinds. -/
noncomputable def unwindEdge (u : UnwindAction) (S : List LocalId) :
    List (BasicBlockId × List LocalId) :=
  match u with
  | .cleanup b => [(b, S)]
  | .continue_ | .unreachable | .terminate => []

/-- The blocks that `term` can enter, each with the locals that hold `false`
there, if the detectors for `ds` answer `false`. A switch on `false` takes the
branch for `0`. `.unsupported` always faults. -/
noncomputable def edgesWithout (ds : List X86Feature)
    (borrowed S : List LocalId) :
    TerminatorKind → List (BasicBlockId × List LocalId)
  | .goto b => [(b, S)]
  | .switchInt discr ⟨[(k, no)], yes⟩ =>
    if Nat.beq k.toNat 0 && readsFalse S discr then [(no, S)]
    else [(no, S), (yes, S)]
  | .switchInt _ ts => (ts.otherwise, S) :: ts.branches.map (fun e => (e.2, S))
  | .assert _ _ _ b u => (b, S) :: unwindEdge u S
  | .drop _ b u =>
    let S := notBorrowed borrowed S
    (b, S) :: unwindEdge u S
  | .coreCall (.x86Detect d _) _ p b u =>
    returnEdge b (if p.projection.isEmpty && x86Has ds d then
      writeFalse p.localId true S else writeUnknown borrowed p S) ++
      unwindEdge u (writeUnknown borrowed p S)
  | .call _ _ p b u | .coreCall _ _ p b u | .sysrootCall _ _ p b u
  | .callNe _ _ p b u | .osSync _ _ p b u | .callVia _ _ _ p b u
  | .callIndirect _ _ _ p b u | .vtableCall _ _ _ p b u =>
    let S := notBorrowed borrowed (writeFalse p.localId false S)
    returnEdge b S ++ unwindEdge u S
  | .return_ | .unreachable | .unwindResume | .unsupported => []

/-- The latest entry for block `b`. -/
noncomputable def falseAt (b : BasicBlockId) :
    List (BasicBlockId × List LocalId) → Option (List LocalId)
  | [] => none
  | (c, S) :: rest => if Nat.beq b c then some S else falseAt b rest

/-- Follow every path of `body` from the entries `todo` if the detectors for
`ds` answer `false`. The latest entry of a block in `seen` holds the locals that
are `false` on all paths found so far. A path that arrives with fewer of them
visits the block again with what they have in common. `none` if `n` steps do not
suffice. -/
noncomputable def reachWithout (ds : List X86Feature) (body : Body)
    (borrowed : List LocalId) : Nat → List (BasicBlockId × List LocalId) →
    List (BasicBlockId × List LocalId) →
    Option (List (BasicBlockId × List LocalId))
  | _, [], seen => some seen
  | 0, _ :: _, _ => none
  | n + 1, (b, S) :: todo, seen =>
    let visit := fun S =>
      match getElem? body.basicBlocks b with
      | some bb =>
        reachWithout ds body borrowed n
          (edgesWithout ds borrowed
            (bb.statements.foldl (falseAfter borrowed) S) bb.terminator ++ todo)
          ((b, S) :: seen)
      | none => none
    match falseAt b seen with
    | none => visit S
    | some T =>
      if T.all (fun l => natListContains l S) then
        reachWithout ds body borrowed n todo seen
      else visit (T.filter (fun l => natListContains l S))

/-- Enough steps for `reachWithout`. Each visit of a block adds its edges, and
each visit after the first one knows fewer locals than the one before. -/
noncomputable def reachSteps (body : Body) : Nat :=
  body.basicBlocks.foldl (fun n bb =>
    n + (edgesWithout [] [] [] bb.terminator).length) 1 *
    (body.locals.length + 1)

/-- Whether one of the detectors for `ds` has answered `true` in every run of
`body` that has come to block `b`: if all of them answer `false`, no path leads
there. The paths are those of the control-flow graph from the entry of the
function. Except for switches on such an answer, each edge of the graph counts,
whether or not a run can take it. "On its first call, this functions queries the
CPU for the available features and stores them in a global `AtomicUsize`
variable", so an earlier answer stays valid. Fails closed if the search does not
finish.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std_detect/src/detect/arch/x86.rs#L12-L16 -/
noncomputable def x86Reported (body : Body) (b : BasicBlockId)
    (ds : List X86Feature) : Bool :=
  match reachWithout ds body (borrowedLocals body) (reachSteps body)
      [(0, [])] [] with
  | some seen => (falseAt b seen).isNone
  | none => false

/-- Whether a call from block `b` of `body` may enter a function that needs
`required`. Each feature that this stands for must be one that every CPU with
`available` has or one that a detector has reported. The implied features count
too, because `x86Unchecked` detectors do not report all of them.

Only the detectors for features that the callee needs count. This is the use
that the standard library documents for a function that enables `avx2`:

> "if is_x86_feature_detected!("avx2") {
>     return unsafe { foo_avx2() };
> }"

A report of `avx512f` does not permit that call, because `std_detect` does not
check AVX2 for it.
https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/stdarch/crates/core_arch/src/core_arch_docs.md#L118-L120 -/
noncomputable def x86CallCovered (available required : X86Requirement)
    (body : Body) (b : BasicBlockId) : Bool :=
  let needed := x86Closure required
  needed.all (fun f => x86Implies available f ||
    x86Reported body b (needed.filter (fun d => x86Reports d f)))

end Trusted.MirSemantics

end

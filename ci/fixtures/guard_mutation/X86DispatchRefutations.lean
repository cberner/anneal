-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.X86Dispatch
import X86DispatchSanity

/-!
# Leaf Guard Refutations for `Trusted.MirSemantics.X86Dispatch`

Each theorem refuses a call that could reach a CPU without the feature that its
callee needs. The fixture does not depend on `Boundary.lean`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-- Guard `x86_dispatch_covers`: AVX2 does not imply AVX-512F. -/
theorem refute_x86_dispatch_covers : coversX86 [.avx2] [.avx512f] = false :=
  rfl

/-- Guard `x86_dispatch_baseline`: some x86-64 CPUs have no SSE3. -/
theorem refute_x86_dispatch_baseline :
    x86LinuxTargets.any (fun t => x86Can t [.sse3]) = false := rfl

/-- Guard `x86_dispatch_baseline_windows`: some CPUs that run Windows have no
SSSE3. -/
theorem refute_x86_dispatch_baseline_windows :
    x86Can .x86_64PcWindowsMsvc [.ssse3] = false := rfl

/-- Guard `x86_dispatch_baseline_macos`: some CPUs that run macOS have no
SSE4.2. -/
theorem refute_x86_dispatch_baseline_macos :
    x86Can .x86_64AppleDarwin [.sse4_2] = false := rfl

/-- Guard `x86_dispatch_baseline_other`: a CPU of another architecture has no
x86 feature. -/
theorem refute_x86_dispatch_baseline_other :
    [CaptureTarget.aarch64UnknownLinuxGnu, .riscv64gcUnknownLinuxGnu,
        .aarch64LinuxAndroid, .aarch64AppleDarwin, .aarch64PcWindowsMsvc,
        .aarch64BeUnknownLinuxGnu, .aarch64UnknownNoneSoftfloat,
        .armv7UnknownLinuxGnueabihf, .s390xUnknownLinuxGnu,
        .powerpcUnknownLinuxGnu, .thumbv6mNoneEabi, .wasm32UnknownUnknown,
        .msp430NoneElf, .aarch64UnknownLinuxGnuIlp32].any
      (fun t => x86Can t [.sse]) = false := rfl

/-- Guard `x86_dispatch_available_target`: a program has what the CPUs of its
own target have, not what those of another one have. -/
theorem refute_x86_dispatch_available_target :
    x86Can .x86_64UnknownLinuxGnu [.sse3] = false ∧
      x86Can .aarch64UnknownLinuxGnu [.sse2] = false := ⟨rfl, rfl⟩

/-- Guard `x86_dispatch_call_closure`: F16C implies AVX, which its detector does
not check. -/
theorem refute_x86_dispatch_call_closure :
    x86CallCovered [] [.f16c] (x86Guard .f16c) 2 = false := rfl

/-- Guard `x86_dispatch_call_detectors`: a call that needs AVX2 cannot rely on
the detector for AVX-512F. -/
theorem refute_x86_dispatch_call_detectors :
    x86CallCovered [] [.avx2] (x86Guard .avx512f) 2 = false := rfl

/-- Guard `x86_dispatch_call_reports`: the detector for AVX2 does not report
BMI1. -/
theorem refute_x86_dispatch_call_reports :
    x86CallCovered [] [.avx2, .bmi1] (x86Guard .avx2) 2 = false := rfl

/-- Guard `x86_dispatch_unchecked_f16c`: two detectors do not check AVX. -/
theorem refute_x86_dispatch_unchecked_f16c :
    x86Reports .f16c .avx = false ∧ x86Reports .vpclmulqdq .avx = false :=
  ⟨rfl, rfl⟩

/-- Guard `x86_dispatch_unchecked_vaes`: the detector does not check AVX2. -/
theorem refute_x86_dispatch_unchecked_vaes :
    x86Reports .vaes .avx2 = false := rfl

/-- Guard `x86_dispatch_unchecked_xop`: the detector checks neither. -/
theorem refute_x86_dispatch_unchecked_xop :
    x86Reports .xop .avx = false ∧ x86Reports .xop .fma4 = false := ⟨rfl, rfl⟩

/-- Guard `x86_dispatch_unchecked_avx10_2`: the detector does not check it. -/
theorem refute_x86_dispatch_unchecked_avx10_2 :
    x86Reports .avx10_2 .avxvnniint16 = false := rfl

/-- Guard `x86_dispatch_unchecked_widekl`: the detector does not check it. -/
theorem refute_x86_dispatch_unchecked_widekl :
    x86Reports .widekl .kl = false := rfl

/-- Guard `x86_dispatch_report`: the SSSE3 detector does not report AVX2. -/
theorem refute_x86_dispatch_report :
    x86Reported (x86Guard .ssse3) 2 [.avx2] = false := rfl

/-- Guard `x86_dispatch_report_projection`: the answer goes to a field of the
local, which says nothing about the local itself. -/
theorem refute_x86_dispatch_report_projection :
    x86Reported (x86Blocks [x86Ask .avx2 1 ⟨2, [.field 0 .bool]⟩, x86Test 3 2,
      x86Enter 3, x86Leave]) 2 [.avx2] = false := rfl

/-- Store `true` through the pointer in local 1. -/
def x86Store : StatementKind :=
  .assign ⟨1, [.deref]⟩ (.use (.constant ⟨.bool, .scalar 1⟩))

/-- Guard `x86_dispatch_borrowed`: a write through a pointer to the answer
replaces it. -/
theorem refute_x86_dispatch_borrowed :
    x86Reported (x86Blocks [x86Ask .avx2 1,
      x86Test 3 2 [.assign ⟨1, []⟩ (.ref .mut ⟨2, []⟩), x86Store], x86Enter 3,
      x86Leave]) 2 [.avx2] = false := rfl

/-- Guard `x86_dispatch_borrowed_raw`: so does one through a raw pointer. -/
theorem refute_x86_dispatch_borrowed_raw :
    x86Reported (x86Blocks [x86Ask .avx2 1,
      x86Test 3 2 [.assign ⟨1, []⟩ (.addressOf .mut ⟨2, []⟩), x86Store],
      x86Enter 3, x86Leave]) 2 [.avx2] = false ∧
    x86Reported (x86Blocks [x86Ask .avx2 1,
      x86Test 3 2 [.assign ⟨1, []⟩ (.fakeAddressOf ⟨2, []⟩), x86Store],
      x86Enter 3, x86Leave]) 2 [.avx2] = false := ⟨rfl, rfl⟩

/-- Block 1 borrows the answer, ends with `term`, and goes to the switch in
block 2. -/
def x86Lend (term : TerminatorKind) (stmts : List StatementKind := []) :
    Body :=
  x86Blocks [x86Ask .avx2 1,
    { statements := .assign ⟨1, []⟩ (.ref .mut ⟨2, []⟩) :: stmts
      terminator := term },
    x86Test 4 3, x86Enter 4, x86Leave]

/-- Guard `x86_dispatch_place_write`: a write to a place that is not a local can
go through a pointer to the answer. -/
theorem refute_x86_dispatch_place_write :
    x86Reported (x86Lend (.goto 2) [x86Store]) 3 [.avx2] = false := rfl

/-- Guard `x86_dispatch_copy_write`: `copy_nonoverlapping` writes through a
pointer. -/
theorem refute_x86_dispatch_copy_write :
    x86Reported (x86Lend (.goto 2)
      [.intrinsicCopyNonoverlapping .bool (.copy ⟨1, []⟩) (.copy ⟨1, []⟩)
        (.constant ⟨.int .isize false, .scalar 1⟩)]) 3 [.avx2] = false := rfl

/-- Guard `x86_dispatch_call_pointer`: another function can write through a
pointer that it got. -/
theorem refute_x86_dispatch_call_pointer :
    x86Reported (x86Lend (.call 0 [.copy ⟨1, []⟩] ⟨0, []⟩ (some 2)
      .continue_)) 3 [.avx2] = false := rfl

/-- Guard `x86_dispatch_drop_pointer`: so can a destructor. -/
theorem refute_x86_dispatch_drop_pointer :
    x86Reported (x86Lend (.drop ⟨0, []⟩ 2 .continue_)) 3 [.avx2] = false :=
  rfl

/-- Guard `x86_dispatch_overwritten`: the answer has been replaced by `true`. -/
theorem refute_x86_dispatch_overwritten :
    x86Reported (x86Blocks [x86Ask .avx2 1, x86Test 3 2 [x86Set 1],
      x86Enter 3, x86Leave]) 2 [.avx2] = false := rfl

/-- Guard `x86_dispatch_constant`: the switch is on a constant `true`. -/
theorem refute_x86_dispatch_constant :
    x86Reported (x86Blocks [x86Test 2 1 [x86Set 1], x86Enter 2, x86Leave]) 1
      [.avx2] = false := rfl

/-- Guard `x86_dispatch_other_writes`: the answer has been replaced by a value
that is not known. -/
theorem refute_x86_dispatch_other_writes :
    x86Reported (x86Blocks [x86Ask .avx2 1,
      x86Test 3 2 [.assign ⟨2, []⟩ (.unaryOp .not (.copy ⟨1, []⟩))],
      x86Enter 3, x86Leave]) 2 [.avx2] = false := rfl

/-- Guard `x86_dispatch_switch_value`: a switch that compares the answer with 1
goes to the call if it is `false`. -/
theorem refute_x86_dispatch_switch_value :
    x86Reported (x86Blocks [x86Ask .avx2 1,
      { statements := []
        terminator := .switchInt (.move ⟨2, []⟩) ⟨[(1, 3)], 2⟩ },
      x86Enter 3, x86Leave]) 2 [.avx2] = false := rfl

/-- Guard `x86_dispatch_switch_targets`: a switch with more than one value can
go to the block of each. Here that for 0 makes the call. -/
theorem refute_x86_dispatch_switch_targets :
    x86Reported (x86Blocks [
      { statements := []
        terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, 1), (1, 2)], 2⟩ },
      x86Enter 2, x86Leave]) 1 [.avx2] = false := rfl

/-- Guard `x86_dispatch_unwind`: the detector unwinds to the call. -/
theorem refute_x86_dispatch_unwind :
    x86Reported (x86Blocks [x86Ask .avx2 1 ⟨2, []⟩ (.cleanup 2), x86Test 3 2,
      x86Enter 3, x86Leave]) 2 [.avx2] = false := rfl

/-- Guard `x86_dispatch_checked_unwind`: an assertion unwinds to the call. -/
theorem refute_x86_dispatch_checked_unwind :
    x86Reported (x86Blocks [
      { statements := []
        terminator :=
          .assert (.copy ⟨1, []⟩) true .boundsCheck 2 (.cleanup 1) },
      x86Enter 2, x86Leave]) 1 [.avx2] = false := rfl

/-- Guard `x86_dispatch_drop_unwind`: a destructor unwinds to the call. -/
theorem refute_x86_dispatch_drop_unwind :
    x86Reported (x86Blocks [
      { statements := [], terminator := .drop ⟨1, []⟩ 2 (.cleanup 1) },
      x86Enter 2, x86Leave]) 1 [.avx2] = false := rfl

/-- Guard `x86_dispatch_call_unwind`: another call unwinds to the call. -/
theorem refute_x86_dispatch_call_unwind :
    x86Reported (x86Blocks [
      { statements := []
        terminator := .call 0 [] ⟨0, []⟩ (some 2) (.cleanup 1) },
      x86Enter 2, x86Leave]) 1 [.avx2] = false := rfl

/-- Guard `x86_dispatch_call_writes`: another call has replaced the answer. -/
theorem refute_x86_dispatch_call_writes :
    x86Reported (x86Blocks [x86Ask .avx2 1, x86Enter 2 2, x86Test 4 3,
      x86Enter 4, x86Leave]) 3 [.avx2] = false := rfl

/-- The switch in block 3 is reached with `false` first and then with `true`. -/
def x86Merge : Body :=
  x86Blocks [
    { statements := []
      terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, 1)], 2⟩ },
    x86Goto 3 [x86Set 0], x86Goto 3 [x86Set 1], x86Test 5 4, x86Enter 5,
    x86Leave]

/-- Guard `x86_dispatch_revisit`: the second way to the switch counts too. -/
theorem refute_x86_dispatch_revisit :
    x86Reported x86Merge 4 [.avx2] = false := rfl

/-- Guard `x86_dispatch_meet`: on the second visit the flag is not known. -/
theorem refute_x86_dispatch_meet :
    x86Reported x86Merge 4 [.avx2] = false := rfl

/-- Block 1 can go to a block that does not exist. -/
def x86Missing : Body :=
  x86Blocks [x86Ask .avx2 1, x86Test 9 2, x86Enter 3, x86Leave]

/-- Guard `x86_dispatch_missing_block`: the search does not skip the block. -/
theorem refute_x86_dispatch_missing_block :
    x86Reported x86Missing 2 [.avx2] = false := rfl

/-- Guard `x86_dispatch_unfinished`: a search without a result does not vouch
for the call. -/
theorem refute_x86_dispatch_unfinished :
    x86Reported x86Missing 2 [.avx2] = false := rfl

/-- Guard `x86_dispatch_fuel`: a search that is cut short has no result. -/
theorem refute_x86_dispatch_fuel :
    reachWithout [.avx2] (x86Guard .avx2) [] 2 [(0, [])] [] = none := rfl

/-- Guard `x86_dispatch_reached`: nothing guards the call. -/
theorem refute_x86_dispatch_reached :
    x86Reported (x86Blocks [x86Enter 1, x86Leave]) 0 [.avx2] = false := rfl

end GuardMutation

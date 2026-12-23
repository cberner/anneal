-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Trusted.MirSemantics.Boundary

/-!
# Canaries for the numbers in the layouts of 32-bit targets

`TargetLayout` shows that a claim needs the layout of its target. The theorems
here state the numbers in the layouts of further targets. Capture compares its
own copy of them with `rustc`, so a wrong number in Lean would show up here.
-/

@[expose] public section

namespace Anneal.MirSymExec.V2.Canaries.NarrowTargets
open Trusted.MirAst Trusted.MirSemantics

/-- The size in bytes and the alignment as a power of two, on `target`, of `u8`,
`u16`, `u32`, `u64`, `u128`, `usize`, and a reference to a slice. -/
noncomputable def sizes (target : CaptureTarget) : List (Option LayoutData) :=
  [.int .i8 false, .int .i16 false, .int .i32 false, .int .i64 false,
    .int .i128 false, .int .isize false,
    .ref .shared (.slice (.int .i8 false))].map
      (@layoutOfTyV2 target.layoutProfile)

/-- On `i686` a `u64` has the alignment of a `u32`, half its natural one. A
`u128` keeps its natural one. -/
theorem i686_sizes :
    sizes .i686UnknownLinuxGnu =
      [some ⟨1, 0⟩, some ⟨2, 1⟩, some ⟨4, 2⟩, some ⟨8, 2⟩, some ⟨16, 4⟩,
        some ⟨4, 2⟩, some ⟨8, 2⟩] :=
  rfl

/-- On x32 every integer has its natural alignment. -/
theorem x32_sizes :
    sizes .x86_64UnknownLinuxGnux32 =
      [some ⟨1, 0⟩, some ⟨2, 1⟩, some ⟨4, 2⟩, some ⟨8, 3⟩, some ⟨16, 4⟩,
        some ⟨4, 2⟩, some ⟨8, 2⟩] :=
  rfl

/-- The same holds on `aarch64` with the ILP32 ABI. -/
theorem ilp32_sizes :
    sizes .aarch64UnknownLinuxGnuIlp32 =
      [some ⟨1, 0⟩, some ⟨2, 1⟩, some ⟨4, 2⟩, some ⟨8, 3⟩, some ⟨16, 4⟩,
        some ⟨4, 2⟩, some ⟨8, 2⟩] :=
  rfl

end Anneal.MirSymExec.V2.Canaries.NarrowTargets

end

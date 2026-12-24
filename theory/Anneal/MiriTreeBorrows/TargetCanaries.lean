-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.NotationExtra
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Boundary

/-!
# The targets of Profile v3

Profile v3 admits a program for every target with the 64-bit data layout, of
either byte order, and for no other one (`admitted_targets`).
-/

@[expose] public section

namespace Anneal.MiriTreeBorrows.TargetCanaries
open Trusted.MirAst Trusted.MirSemantics

def program (body : Body) (target : CaptureTarget := .x86_64UnknownLinuxGnu) :
    Program where
  bodies := [body]
  pointerWidthBits := 64
  mirProfileVersion := 3
  scope := .crate
  hasLocalPanicHandler := false
  target := target

/-- `fn load(r: &u64) -> u64 { *r }` -/
def load : Body where
  argumentCount := 1
  locals := [.int .i64 false, .ref .shared (.int .i64 false)]
  basicBlocks := [
    { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref]⟩))]
      terminator := .return_ }]
  identity := "rust-path-v1::load"

/-- Whether a target has the 64-bit layout. `s390x` has 64-bit pointers, but
aligns `u128` to 8 bytes. -/
def lp64 : CaptureTarget → Bool
  | .armv7UnknownLinuxGnueabihf | .s390xUnknownLinuxGnu
  | .powerpcUnknownLinuxGnu | .thumbv6mNoneEabi | .wasm32UnknownUnknown
  | .msp430NoneElf | .i686UnknownLinuxGnu | .x86_64UnknownLinuxGnux32
  | .aarch64UnknownLinuxGnuIlp32 => false
  | _ => true

/-- A claim runs a program in the byte order of its target and with the 64-bit
layout. That machine admits the program only for a target with this layout,
whichever pointer width the program states. -/
theorem admitted_targets (t : CaptureTarget) :
    ([64, 32, 16].any fun bits =>
      @BodyStaticAdmittedTb (targetByteOrder t) lp64Layout
        { program load t with pointerWidthBits := bits } load) = lp64 t := by
  cases t <;> rfl

end Anneal.MiriTreeBorrows.TargetCanaries

end

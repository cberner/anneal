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
# Tree Borrows on the machines of different targets

Profile v3 admits a program for every target with the 64-bit data layout, of
either byte order, and for no other one (`admitted_targets`). The theorems about
memory give it byte by byte, so that they show which order a rule uses.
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

def bytes (bs : List UInt8) : List AllocByte := bs.map (.init · none)

/-- A caller that owns allocation 1 with these bytes. -/
def caller (alignLog2 : Nat) (bs : List UInt8) : CallerMemory :=
  ⟨[⟨1, alignLog2, .mut, bytes bs, true⟩]⟩

/-- The query with a reference to allocation 1. -/
def refTo (cm : CallerMemory) : Query := ⟨[.ptr ⟨some 1, 0, .isize⟩], cm⟩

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

/-- Whether the caller of a function with the argument `c: &mut char` can go on
after a run that used raw pointers and left the bytes `x` in `*c`. -/
noncomputable def leavesChar (order : ByteOrder) (x : List UInt8) : Bool :=
  let q := refTo (caller 2 x)
  tbCallerSafe [] {
    frames := [], nextFrameId := 2, nextTag := 3
    tbState := miriInitAllocTree { frames := [], allocTrees := [] } 1 1 4
    memTags := [], allocRootTags := [(1, 1)], callerMem := q.callerMem
    mem := entryMemoryWithCaller q.callerMem
    run := {
      argTys := [.ref .mut .char], args := q.args
      argTags := [.ptrTag (some 1)], mayBreakRefs := true }
  } none q.callerMem

/-- Whether four bytes are a `char` depends on the byte order. -/
theorem end_check_little_endian :
    leavesChar littleEndian [0x41, 0, 0, 0] = true ∧
      leavesChar littleEndian [0, 0, 0, 0x41] = false := ⟨rfl, rfl⟩

theorem end_check_big_endian :
    leavesChar bigEndian [0, 0, 0, 0x41] = true ∧
      leavesChar bigEndian [0x41, 0, 0, 0] = false := ⟨rfl, rfl⟩

end Anneal.MiriTreeBorrows.TargetCanaries

end

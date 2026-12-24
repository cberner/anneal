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
either byte order, and for no other one (`admitted_targets`). The runs here give
the memory byte by byte, so that they show which order a rule uses.
-/

@[expose] public section

namespace Anneal.MiriTreeBorrows.TargetCanaries
open Trusted.MirAst Trusted.MirSemantics

noncomputable def runFor [ByteOrder] (p : Program) :
    Nat → StateTb → StepResult StateTb TerminalOut
  | 0, s => .step s
  | n + 1, s =>
    match evalStepTbWith p { bodyMeta := [] } 0 s with
    | .step t => runFor p n t
    | r => r

/-- At most `n` steps of the program on the machine `order`. -/
noncomputable def run (order : ByteOrder) (p : Program) (q : Query) (n : Nat) :
    StepResult StateTb TerminalOut :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error k => .fault k
  | .ok s => runFor p n s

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

def usizeTy : MirTy := .int .isize false

/-- `fn next(r: &mut Range<usize>) -> Option<usize> { r.next() }` -/
def next : Body where
  argumentCount := 1
  locals := [.option usizeTy, .ref .mut (.range usizeTy)]
  basicBlocks := [
    { statements := []
      terminator := .coreCall .rangeNext [.move ⟨1, []⟩] ⟨0, []⟩ (some 1)
        .continue_ },
    { statements := [], terminator := .return_ }]
  identity := "rust-path-v1::next"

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
        { program next t with pointerWidthBits := bits } next) = lp64 t := by
  cases t <;> rfl

/-- `0x0102..0x0103` yields `0x0102`, and what is left is `0x0103..0x0103`. -/
theorem range_next_little_endian :
    run littleEndian (program next)
        (refTo (caller 3 [2, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0])) 2 =
      .done (.returned
        ⟨.optionVal (some (.scalar ⟨.isize, false, 0x0102⟩)),
          caller 3 [3, 1, 0, 0, 0, 0, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0]⟩) := rfl

theorem range_next_big_endian :
    run bigEndian (program next)
        (refTo (caller 3 [0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 1, 3])) 2 =
      .done (.returned
        ⟨.optionVal (some (.scalar ⟨.isize, false, 0x0102⟩)),
          caller 3 [0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 1, 3]⟩) := rfl

def byteTy : MirTy := .int .i8 false

/-- The value of a `[u8; n]`. -/
def array (bs : List UInt8) : Val :=
  .array (bs.map fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)

/-- `fn set(c: &mut char, x: [u8; 4])` that stores `x` through the pointer
`c as *mut char as *mut [u8; 4]`. -/
def set : Body where
  argumentCount := 2
  locals := [.unit, .ref .mut .char, .array byteTy 4, .rawPtr .mut .char,
    .rawPtr .mut (.array byteTy 4)]
  basicBlocks := [
    { statements := [
        .assign ⟨3, []⟩ (.addressOf .mut ⟨1, [.deref]⟩),
        .assign ⟨4, []⟩ (.cast .ptrToPtr (.copy ⟨3, []⟩)
          (.rawPtr .mut (.array byteTy 4))),
        .assign ⟨4, [.deref]⟩ (.use (.copy ⟨2, []⟩))]
      terminator := .return_ }]
  identity := "rust-path-v1::set"

/-- What the caller of `set` gets back on the machine `order`, whose `char` in
memory is `a` before and `x` afterwards. -/
noncomputable def afterSet (order : ByteOrder) (a x : List UInt8) :
    StepResult StateTb TerminalOut :=
  run order (program set) ⟨[.ptr ⟨some 1, 0, .isize⟩, array x], caller 2 a⟩ 4

/-- The caller's reference must point to a `char` at the end. Whether four bytes
are one depends on the byte order. -/
theorem end_check_little_endian :
    afterSet littleEndian [0x61, 0, 0, 0] [0x41, 0, 0, 0] =
        .done (.returned ⟨.unit, caller 2 [0x41, 0, 0, 0]⟩) ∧
      afterSet littleEndian [0x61, 0, 0, 0] [0, 0, 0, 0x41] =
        .fault .unsupported := ⟨rfl, rfl⟩

theorem end_check_big_endian :
    afterSet bigEndian [0, 0, 0, 0x61] [0, 0, 0, 0x41] =
        .done (.returned ⟨.unit, caller 2 [0, 0, 0, 0x41]⟩) ∧
      afterSet bigEndian [0, 0, 0, 0x61] [0x41, 0, 0, 0] =
        .fault .unsupported := ⟨rfl, rfl⟩

def wordTy : MirTy := .int .i16 false

/-- A function of one argument that is `op` alone. -/
def call (identity : String) (op : CoreCallOp) (arg ret : MirTy) : Body where
  argumentCount := 1
  locals := [ret, arg]
  basicBlocks := [
    { statements := []
      terminator := .coreCall op [.move ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
    { statements := [], terminator := .return_ }]
  identity := identity

/-- `fn len(v: &Vec<u16>) -> usize { v.len() }` -/
def len : Body :=
  call "rust-path-v1::len" .vecLen (.ref .shared (.vec wordTy)) usizeTy

/-- A caller that owns a `Vec` in allocation 1 with its buffer in allocation 2.
`word` is the number of its elements and the size of its buffer. -/
def vecCaller (word buffer : List UInt8) : CallerMemory :=
  ⟨[⟨1, 3, .mut, bytes word ++ List.replicate 8 (.init 0 (some 2)) ++
      bytes word, true⟩,
    ⟨2, 1, .mut, bytes buffer, true⟩]⟩

/-- `vec![0x0102, 0x0304]`. -/
theorem vec_len_little_endian :
    let cm := vecCaller [2, 0, 0, 0, 0, 0, 0, 0] [2, 1, 4, 3]
    run littleEndian (program len) (refTo cm) 2 =
      .done (.returned ⟨.scalar ⟨.isize, false, 2⟩, cm⟩) := rfl

theorem vec_len_big_endian :
    let cm := vecCaller [0, 0, 0, 0, 0, 0, 0, 2] [1, 2, 3, 4]
    run bigEndian (program len) (refTo cm) 2 =
      .done (.returned ⟨.scalar ⟨.isize, false, 2⟩, cm⟩) := rfl

end Anneal.MiriTreeBorrows.TargetCanaries

end

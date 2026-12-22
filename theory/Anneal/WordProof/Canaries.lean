-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.WordProof
public import Anneal.MirSymExec.V2.Canaries.IntegerConversions

@[expose] public section

namespace Anneal.WordProof.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.Word Anneal.MirSymExec.V2
open Anneal.MirSymExec.V2.Canaries.IntegerConversions

def constant (n : Nat) : Operand := .constant ⟨u64, .scalar (BitVec.ofNat 128 n)⟩

/-- The two temporaries used by rustc for `x ^= x >> k`. -/
def mix (t k : Nat) : List StatementKind :=
  [ .storageLive t, .storageLive (t+1)
  , .assign ⟨t+1, []⟩ (.use (.copy ⟨1, []⟩))
  , .assign ⟨t, []⟩ (.binaryOp .shr (.move ⟨t+1, []⟩)
      (.constant ⟨.int .i32 true, .scalar (BitVec.ofNat 128 k)⟩))
  , .storageDead (t+1)
  , .assign ⟨1, []⟩ (.binaryOp .bitXor (.copy ⟨1, []⟩) (.move ⟨t, []⟩))
  , .storageDead t ]

def multiply (before : List StatementKind) (t c next : Nat) : BasicBlock :=
  { statements := before ++ [ .storageLive t, .storageLive (t+1)
      , .assign ⟨t+1, []⟩ (.use (.copy ⟨1, []⟩)) ]
    terminator := .sysrootCall ⟨.wrappingMul, .i64, false⟩
      [.move ⟨t+1, []⟩, constant c] ⟨t, []⟩ (some next) .continue_ }

def resume (t : Nat) : List StatementKind :=
  [.storageDead (t+1), .assign ⟨1, []⟩ (.use (.move ⟨t, []⟩)), .storageDead t]

def finish (t : Nat) : BasicBlock :=
  { statements := resume t ++ mix (t+2) 32 ++
      [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
    terminator := .return_ }

/-- Captured MIR with the two `xorshift` calls inlined. -/
def avalancheBody : Body :=
  { identity := "rust-path-v1::xxh3_avalanche"
    argumentCount := 1
    locals := List.replicate 8 u64
    basicBlocks := [multiply (mix 2 37) 4 0x165667919E3779F9 1, finish 4] }

def avalanche (x : U64) : U64 :=
  xorShift (wrappingMul (xorShift x 37) (BitVec.ofNat 64 0x165667919E3779F9)) 32

def foldWide (x y : U64) : U64 := xor (low (mulWide x y)) (high (mulWide x y))

theorem xxh3_avalanche (x : U64) (cm : CallerMemory)
    (hc : validCallerMemory cm = true) :
    Returns avalancheBody [x] cm (avalanche x) :=
  prove 40 (unary _ x cm hc rfl) (by decide) rfl rfl rfl

theorem mul128_and_xor (x y : U64) (cm : CallerMemory)
    (hc : validCallerMemory cm = true) :
    Returns mul128AndXor [x, y] cm (foldWide x y) :=
  prove 40 (binaryArgs _ x y cm hc rfl) (by decide) rfl rfl rfl

/-- Exercise a nonzero entry with a different function in slot zero.
Neither panic setting is fixed by the certificate. -/
def twoBodies (strategy : PanicStrategy) (localHandler : Bool) : Program :=
  { bodies := [avalancheBody, mul128AndXor], entryDefId := 1,
    pointerWidthBits := 64, mirProfileVersion := 2, scope := .unit,
    panicStrategy := strategy, hasLocalPanicHandler := localHandler }

theorem selected (strategy : PanicStrategy) (localHandler : Bool)
    (x y : U64) (cm : CallerMemory) (hc : validCallerMemory cm = true) :
    ReturnsIn (twoBodies strategy localHandler) [x, y] cm (foldWide x y) :=
  proveIn 40 rfl (binaryArgs mul128AndXor x y cm hc rfl) rfl rfl rfl rfl

theorem missing_entry (x y : U64) :
    computeIn (entryProgForBody (twoBodies .abort false) 2)
      [x, y] ⟨[]⟩ rfl 40 = none := rfl

/-- The checker must see a successful return and discharge every check,
even when the return value is already known. -/
theorem reject (x : U64) :
    compute avalancheBody [x] ⟨[]⟩ rfl 0 = none ∧
    dischargeAll (reduce [x] (entryMemoryWithCaller ⟨[]⟩) 4)
      [.checkVal (.arg 0) u64, .checkVal (.arg 0) u128] = none ∧
    reduce [x] (entryMemoryWithCaller ⟨[]⟩) 4
      (.binOp .div (.arg 0) (.arg 0)) .i64 = none :=
  ⟨rfl, rfl, rfl⟩

end Anneal.WordProof.Canaries

end

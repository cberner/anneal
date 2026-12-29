-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EmptyStart

namespace WriterPage
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine

def page : Spec.Page := ⟨0, 1, 0⟩
def raw (width : IntWidth) (n : Nat) := Val.scalar ⟨width, false, BitVec.ofNat 128 n⟩
def rawPage := Val.tuple [raw .i32 0, raw .i32 1, raw .i8 0]

def token (n : Nat) (k : UInt8) (xs : List AllocByte) :=
  Nat.beq xs.length n && xs.all fun byte =>
    match byte with
    | .init b none => b == k
    | _ => false

def readPage : Val → Bool
  | .tuple [.scalar ⟨.i32, false, a⟩, .scalar ⟨.i32, false, b⟩,
      .scalar ⟨.i8, false, d⟩] =>
    Nat.beq a.toNat 0 && Nat.beq b.toNat 1 && Nat.beq d.toNat 0
  | _ => false

-- Read the address of the allocator field in the public receiver.
def fromTable : Val → Bool
  | .ptr ⟨some 9, 88, .isize⟩ => true
  | _ => false

-- Require an empty release queue at the actual two addresses.
private noncomputable def merge (m : MemoryState) (xs : List (MirTy × Val)) :
    Option Val := do
  let [(_, .ptr ⟨some 7, 16, .isize⟩), (.ref .mut (.vec elem), .ptr q)] := xs | none
  let ⟨some 9, 64, .isize⟩ := q | none
  let .ok list := readVecFromRef m true elem q | none
  if list.len.toNat == 0 then some .unit else none

-- The sequential runs use the same operand, signature, live
-- return slot, reference and assignment checks at every service.
noncomputable def resume (engine : Engine State)
    (answer : MemoryState → Nat → List (MirTy × Val) → Option Val)
    (s : State) : Option (Nat × State) := do
  let f :: fs := s.frames | none
  let b ← activeFrameBody engine.program f
  let bb ← b.basicBlocks[f.blockIdx]?
  let .call id ops dst (some pc) .unreachable := bb.terminator | none
  let callee ← engine.program.bodies[id]?
  let result ← callee.locals.head?
  let expected ← b.locals[dst.localId]?
  let params := (callee.locals.drop 1).take callee.argumentCount
  let .ok (args, locals, mem) := evalArgOperandsV2 b.locals f.locals s.mem ops | none
  let vs := argValues args
  let v ← if id == 15 then merge mem args else answer mem id args
  let slot ← locals[dst.localId]?
  let live := match slot with | .dead => false | _ => true
  if live && dst.projection.isEmpty && MirTy.beq expected result &&
      typedArgsMatchV2 args params && checkArgsMatchV2 vs params &&
      refsValidInMemList mem params vs &&
      spansPairwiseDisjoint (valueAccessSpansList mem params vs) &&
      checkArgsMatchV2 [v] [result] && refsValidInMemList mem [result] [v] then
    let .ok (out, m) := writePlaceV2 b.locals locals mem dst expected v | none
    let g := { f with locals := out, blockIdx := pc, stmtIdx := 0 }
    some (id, { s with frames := g :: fs, mem := m })
  else none

end WriterPage

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditFrameSpec
import InsertionReadSpec

namespace Update.Machine.Header
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow

structure Fields where
  region : BitVec 128
  page : BitVec 128
  order : BitVec 128
  checksum : BitVec 128
  count : BitVec 128

def Fields.pageVal (v : Fields) : Val :=
  .tuple [.scalar ⟨.i32, false, v.region⟩, .scalar ⟨.i32, false, v.page⟩,
    .scalar ⟨.i8, false, v.order⟩]

def Fields.sumVal (v : Fields) : Val := .scalar ⟨.i128, false, v.checksum⟩
def Fields.countVal (v : Fields) : Val := .scalar ⟨.i64, false, v.count⟩

noncomputable def Fields.valid (v : Fields) : Bool :=
  checkValV2 v.pageVal WriteSeq.ty_1 &&
  checkValV2 v.sumVal (.int .i128 false) &&
  checkValV2 v.countVal (.int .i64 false)

def Fields.initial (v : Fields) : List LocalSlot :=
  [.immediate none, .immediate (some v.pageVal), .immediate (some v.sumVal),
    .immediate (some v.countVal), .dead, .dead, .dead]

-- Accept only the uninitialized return place, three live inputs
-- and three dead temporaries of the captured constructor at entry.
def unpack : (ls : List LocalSlot) → Option { v : Fields // ls = v.initial }
  | [.immediate none, .immediate (some (.tuple [
        .scalar ⟨.i32, false, r⟩, .scalar ⟨.i32, false, i⟩,
        .scalar ⟨.i8, false, o⟩])),
      .immediate (some (.scalar ⟨.i128, false, sum⟩)),
      .immediate (some (.scalar ⟨.i64, false, n⟩)),
      .dead, .dead, .dead] => some ⟨⟨r, i, o, sum, n⟩, rfl⟩
  | _ => none

def Fields.args (v : Fields) : List Data :=
  [num ⟨v.region.toNat, v.page.toNat, v.order.toNat⟩,
    .word v.checksum.toNat, .word v.count.toNat]

variable {σ : Type}

def returned (e : Engine σ) (x : σ) : Option Data := do
  let f ← e.active x
  let .immediate (some raw) ← f.locals[0]? | none
  Memory.Insertion.built raw

-- The two checked captures place BtreeHeader::new at entry 51.
-- Check only its three arguments, the number of transitions from
-- call through pop and the copy across that pop. The checker is
-- given no proposed header or result register file.
noncomputable def observed (e : Engine σ) (a : Layout σ) (xs : List Data)
    (dst : Nat) (y : σ) (path : List (σ × σ)) : Bool :=
  match path with
  | (_, x) :: rest =>
    match e.active x, rest.getLast? with
    | some f, some (r, _) =>
      match unpack f.locals with
      | some v =>
        Nat.beq f.defId 51 && Nat.beq rest.length 11 && v.val.valid &&
          EditCheck.compare v.val.args xs &&
          EditCheck.agreeReads (a.reg y dst) (returned e r)
      | none => false
    | _, _ => false
  | [] => false

end Update.Machine.Header

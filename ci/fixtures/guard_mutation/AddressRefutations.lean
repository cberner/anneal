-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import GuardRefuteBase

/-!
# Negative Refutations for Addresses

Exercises the guards of `ci/guard_mutation/mir_addresses.toml`: a body may cast
a pointer to an integer only to cast this integer back to a pointer
(`bodyConfinesAddressesV2`). The guards of the two casts themselves have their
theorems in `StepRvaluesRefutations` and `MemoryRefutations`.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def adUsize : MirTy := .int .isize false

private noncomputable def adPtr : MirTy := .rawPtr .shared (.int .i8 false)

private noncomputable def adWhole (l : LocalId) : Place := ⟨l, []⟩

private noncomputable def adCopy (l : LocalId) : Operand := .copy (adWhole l)

private noncomputable def adConst (n : Nat) : Operand :=
  .constant ⟨adUsize, .scalar (BitVec.ofNat 128 n)⟩

/-- `dst = _1 as usize`. -/
private noncomputable def adExpose (dst : Place) (ty : MirTy := adUsize) :
    StatementKind :=
  .assign dst (.cast .ptrToInt (adCopy 1) ty)

/-- `_5 = op as *const u8`. -/
private noncomputable def adRecover (op : Operand) : StatementKind :=
  .assign (adWhole 5) (.cast .intToPtr op adPtr)

/-- `fn(*const u8, usize) -> usize` with the locals `_3` and `_4` of type
`usize`, `_5` of type `*const u8`, and `_6` of type `(usize, usize)`. -/
private noncomputable def adBody (stmts : List StatementKind)
    (term : TerminatorKind := .return_) : Body := {
  argumentCount := 2
  locals := [adUsize, adPtr, adUsize, adUsize, adUsize, adPtr,
    .tuple [adUsize, adUsize]]
  basicBlocks := [
    { statements := stmts, terminator := term },
    { statements := [], terminator := .return_ }]
  identity := "guard_mutation::address"
}

private noncomputable def adProg (bodies : List Body) : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := bodies
}

/-- The answer for a program with this one body. -/
private noncomputable def adConfines (stmts : List StatementKind)
    (term : TerminatorKind := .return_) : Bool :=
  let body := adBody stmts term
  bodyConfinesAddressesV2 (adProg [body]) body

/-- The answer for `body` beside a body that casts a pointer to an integer. -/
private noncomputable def adBeside (stmts : List StatementKind) : Bool :=
  let body := adBody stmts
  bodyConfinesAddressesV2 (adProg [body, adBody [adExpose (adWhole 3)]]) body

/-- Anti-overreach canary: an address may move through locals on its way back to
a pointer, and a small constant may become a pointer beside it. -/
theorem positive_addr_v2_round_trip :
    adConfines [adExpose (adWhole 3), .storageLive 4,
      .assign (adWhole 4) (.use (adCopy 3)), adRecover (.move (adWhole 4)),
      .storageDead 4, .assign (adWhole 0) (.use (adCopy 2))] = true ∧
    adBeside [adRecover (adConst 4294967295)] = true ∧
    adConfines [adRecover (adCopy 2)] = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `addr_v2_admitted`, `addr_v2_locals` and `addr_v2_result`: no body
may return an address. Both sequential profiles ask for this. -/
theorem refute_addr_v2_result :
    let bad := adBody [adExpose (adWhole 0)]
    let good := adBody [.assign (adWhole 0) (.use (adCopy 2))]
    BodyStaticAdmittedV2 (adProg [bad]) bad = false ∧
      BodyStaticAdmittedV2 (adProg [good]) good = true ∧
      BodyStaticAdmittedTb { adProg [bad] with mirProfileVersion := 3 } bad =
        false ∧
      BodyStaticAdmittedTb { adProg [good] with mirProfileVersion := 3 } good =
        true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `addr_v2_other_use`: nor may a body compute with one. -/
theorem refute_addr_v2_other_use :
    adConfines [adExpose (adWhole 3),
      .assign (adWhole 4) (.binaryOp .bitAnd (adCopy 3) (adConst 1))] = false :=
  rfl

/-- Guard `addr_v2_other_value`: a local that gets an address gets nothing else,
or the cast to a pointer would take that for an address. -/
theorem refute_addr_v2_other_value :
    adConfines [adExpose (adWhole 3),
      .assign (adWhole 3) (.use (adConst 4294967296)), adRecover (adCopy 3)] =
      false :=
  rfl

/-- Guard `addr_v2_terminator`: no branch may depend on an address. -/
theorem refute_addr_v2_terminator :
    adConfines [adExpose (adWhole 3)] (.switchInt (adCopy 3) ⟨[(0, 1)], 1⟩) =
      false :=
  rfl

/-- Guard `addr_v2_narrow`: a cast to a narrow integer type drops a part of the
address, and the rest could be that of another allocation. -/
theorem refute_addr_v2_narrow :
    adConfines [adExpose (adWhole 3) (.int .i32 false)] = false :=
  rfl

/-- Guards `addr_v2_cast_part` and `addr_v2_copy_part`: an address goes to a
whole local. -/
theorem refute_addr_v2_part :
    let part : Place := ⟨6, [.field 1 adUsize]⟩
    stmtConfinesAddressesV2 [3, 6] (adExpose part) = false ∧
      stmtConfinesAddressesV2 [3, 6] (.assign part (.use (adCopy 3))) =
        false :=
  ⟨rfl, rfl⟩

/-- Guard `addr_v2_cast_source` and `addr_v2_recover_place`: an address is not
an index of the place that a cast reads or writes. -/
theorem refute_addr_v2_index :
    let at3 : Place := ⟨7, [.index 3]⟩
    stmtConfinesAddressesV2 [3, 4]
        (.assign (adWhole 4) (.cast .ptrToInt (.copy at3) adUsize)) = false ∧
      stmtConfinesAddressesV2 [3, 4]
        (.assign at3 (.cast .intToPtr (adCopy 4) adPtr)) = false :=
  ⟨rfl, rfl⟩

/-- Guards `addr_v2_mention`, `addr_v2_assume` and
`addr_v2_copy_nonoverlapping`: the other statements may not use one. -/
theorem refute_addr_v2_statements :
    stmtConfinesAddressesV2 [3] (.placeMention (adWhole 3)) = false ∧
      stmtConfinesAddressesV2 [3] (.intrinsicAssume (adCopy 3)) = false ∧
      stmtConfinesAddressesV2 [3]
        (.intrinsicCopyNonoverlapping adUsize (adCopy 1) (adCopy 5)
          (adCopy 3)) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `addr_v2_makes`, `addr_v2_guess` and `addr_v2_guess_operand`: beside
a body that casts a pointer to an integer, an argument may not become a
pointer. -/
theorem refute_addr_v2_guess_operand :
    adBeside [adRecover (adCopy 2)] = false :=
  rfl

/-- Guard `addr_v2_guess_constant`: nor may the constant `1 << 32`, the address
of the first allocation in the model. -/
theorem refute_addr_v2_guess_constant :
    adBeside [adRecover (adConst 4294967296)] = false :=
  rfl

end GuardMutation

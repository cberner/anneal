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
public import Init.Data.List.Basic
public import Anneal.MirWp.TbFraming

public section

/-!
# Canaries for the check of byte `Arc`s in moved values

`refsValidInMemTb` looks for a byte `Arc` only in structs and enums, because no
value of another type has one. `refsValidInMemTb_everywhere` proves that it has
the results of a function that looks in every value.

That function makes a proof by `rfl` about several steps of a run too large,
because Lean expands the memory for each value that the run reads.
`canary_arc_check_three_steps` is such a proof. It needs a second. With the
other function, Lean needs more than 6 GB for it.
-/

namespace Anneal.MiriTreeBorrows.ArcCheck

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-- `refsValidInMemTb` if it looked for an `Arc` in every value. -/
@[expose] noncomputable def checkedEverywhere (m : MemoryState) (ty : MirTy)
    (v : Val) (facts : MiriTypeFacts) (ptSizeOpt : Option Nat)
    (vtables : List VTableDesc) (sff : List ((Nat × Nat) × MiriTypeFacts)) :
    Except FaultKind Unit :=
  if !tbArcFieldsValid m ty v [] then .error .undefined
  else if !tyHasRefV2 ty && !tyHasDynV2 ty then .ok ()
  else match ty with
    | .ref reqMut pt => refValidInMemTb m reqMut pt v facts ptSizeOpt vtables
    | .rawPtr _ (.dynTrait traitId) =>
      match v with
      | .dynPtr _ vtId =>
        match tbDynPointeeSize vtables traitId vtId with
        | Option.some _ => .ok () | Option.none => .error .undefined
      | _ => .error .unsupported
    | .dynMetadata traitId =>
      match v with
      | .dynMeta vtId =>
        match tbDynPointeeSize vtables traitId vtId with
        | Option.some _ => .ok () | Option.none => .error .undefined
      | _ => .error .unsupported
    | .box _ =>
      if ptSizeOpt.isSome || facts.isDynTrait then .error .unsupported
      else ownedValidInMem m true ty v
    | .option inner =>
      if ptSizeOpt.isSome || !tbOptionFactsOk inner facts then
        .error .unsupported
      else refsValidInMemTbCore vtables sff m v ty facts
    | _ =>
      if ptSizeOpt.isSome || !tbFactsIsDefault facts then .error .unsupported
      else refsValidInMemTbCore vtables sff m v ty { isFreeze := true }

/-- To look only in structs and enums changes no result. -/
theorem refsValidInMemTb_everywhere (m : MemoryState) (ty : MirTy) (v : Val)
    (facts : MiriTypeFacts) (ptSizeOpt : Option Nat) (vtables : List VTableDesc)
    (sff : List ((Nat × Nat) × MiriTypeFacts)) :
    refsValidInMemTb m ty v facts ptSizeOpt vtables sff =
      checkedEverywhere m ty v facts ptSizeOpt vtables sff := by
  cases ty <;> rfl

/-! ## The proof about three steps -/

@[expose] def byte : MirTy := .int .i8 false

/-- `fn set(c: &mut char, x: [u8; 4])` that stores `x` through the pointer
`c as *mut char as *mut [u8; 4]`. -/
@[expose] def set : Program :=
  { scope := .unit
    pointerWidthBits := 64
    mirProfileVersion := 3
    bodies := [{
      argumentCount := 2
      identity := "anneal::arc_check"
      locals := [.unit, .ref .mut .char, .array byte 4, .rawPtr .mut .char,
        .rawPtr .mut (.array byte 4)]
      basicBlocks := [{
        statements := [
          .assign ⟨3, []⟩ (.addressOf .mut ⟨1, [.deref]⟩),
          .assign ⟨4, []⟩ (.cast .ptrToPtr (.copy ⟨3, []⟩)
            (.rawPtr .mut (.array byte 4))),
          .assign ⟨4, [.deref]⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ }] }] }

/-- The bytes of the `char` after the three assignments. -/
@[expose] noncomputable def afterSet (x : List UInt8) :
    Except FaultKind (List AllocByte) :=
  let array : Val := .array (x.map fun b =>
    .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
  match initStateTbWith set { bodyMeta := [] } ⟨[.ptr ⟨some 1, 0, .isize⟩, array],
      ⟨[{ allocId := 1, alignLog2 := 2, mutability := .mut
          bytes := [0x61, 0, 0, 0].map (.init · none), live := true }]⟩⟩ with
  | .error k => .error k
  | .ok s =>
    match runNStepsTb set { bodyMeta := [] } 3 s with
    | none => .error .unsupported
    | some t => readBytes t.mem ⟨1, 0⟩ 4 2

theorem canary_arc_check_three_steps :
    afterSet [0x41, 0, 0, 0] = .ok ([0x41, 0, 0, 0].map (.init · none)) :=
  rfl

end Anneal.MiriTreeBorrows.ArcCheck

end

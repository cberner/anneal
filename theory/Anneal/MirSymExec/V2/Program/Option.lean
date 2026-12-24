-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Borrow
public import Anneal.MirSymExec.V2.MemLawsCodec

public section

/-!
# Round trips of optional integers

A present integer has the same payload bytes before and after promotion.
An absent integer leaves the payload uninitialized. Reading its tag does
not require reading those uninitialized bytes.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

open Anneal.MirSymExec.V2

@[expose] noncomputable def tagSize (w : IntWidth) : Nat :=
  Nat.pow 2 (intLayout w).alignLog2

@[expose] noncomputable def optionLayout (w : IntWidth) : LayoutData :=
  ⟨tagSize w + (intLayout w).size, (intLayout w).alignLog2⟩

@[expose] noncomputable def someTag (w : IntWidth) : List AllocByte :=
  (encodeUInt profileV2TargetEndian (tagSize w) 1).map
    (fun b => AllocByte.init b none)

theorem decode_some_int (w : IntWidth) (s : Bool)
    (v : Val) (bs : List AllocByte) (hl : bs.length = w.byteSize)
    (hd : decodeValV2 profileV2TargetEndian (.int w s) bs = .ok (some v)) :
    decodeValV2 profileV2TargetEndian (.option (.int w s)) (someTag w ++ bs) =
      .ok (some (.optionVal (some v))) := by
  have hlen : Nat.beq (someTag w ++ bs).length
      (tagSize w + (intLayout w).size) = true := by
    rw [List.length_append, hl]
    cases w <;> rfl
  have ht : (someTag w ++ bs).take (tagSize w) = someTag w := by
    cases w <;> rfl
  have hp : (someTag w ++ bs).drop (tagSize w) = bs := by
    cases w <;> rfl
  have hdr : initBytes? (someTag w) =
      some (encodeUInt profileV2TargetEndian (tagSize w) 1) := by
    cases w <;> rfl
  have htag : decodeUInt profileV2TargetEndian
      (encodeUInt profileV2TargetEndian (tagSize w) 1) = 1 := by
    cases w <;> rfl
  change (if !Nat.beq (someTag w ++ bs).length
      (tagSize w + (intLayout w).size) then
      Except.error FaultKind.unsupported
    else
      match initBytes? ((someTag w ++ bs).take (tagSize w)) with
      | none => Except.ok none
      | some raw =>
        let tag := decodeUInt profileV2TargetEndian raw
        if Nat.beq tag 0 then .ok (some (Val.optionVal none))
        else if Nat.beq tag 1 then
          match decodeValV2 profileV2TargetEndian (.int w s)
              ((someTag w ++ bs).drop (tagSize w)) with
          | .ok (some x) => .ok (some (Val.optionVal (some x)))
          | .ok none => .ok none
          | .error k => .error k
        else .ok none) = _
  rw [hlen, ite_bool_false (b := !true) rfl, ht, hdr]
  dsimp only
  rw [htag, hp, hd]
  rfl

theorem readable_int_option (w : IntWidth) (s : Bool) (opt : Option Val)
    (hv : checkValV2 (.optionVal opt) (.option (.int w s)) = true) :
    Readable (.option (.int w s)) (.optionVal opt) (optionLayout w) := by
  refine ⟨⟨rfl, by cases w <;> rfl, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩
  · cases opt with
    | none =>
      refine ⟨(encodeUInt profileV2TargetEndian (tagSize w) 0).map
        (fun b => AllocByte.init b none) ++
        List.replicate (intLayout w).size .uninit, rfl, ?_, ?_⟩ <;>
        cases w <;> rfl
    | some v =>
      have h : checkValV2 v (.int w s) = true := hv
      let ⟨bits, heq, _⟩ := checkValV2_int_iff.mp h
      cases heq
      let ⟨bs, he, hl, hd⟩ := decodeValV2_encodeValV2_int h
      refine ⟨someTag w ++ bs, ?_, ?_, decode_some_int w s _ bs hl hd⟩
      · change (if !checkValV2 (.optionVal (some (.scalar ⟨w, s, bits⟩)))
            (.option (.int w s)) then Except.error FaultKind.unsupported
          else match encodeValV2 profileV2TargetEndian (.int w s)
              (.scalar ⟨w, s, bits⟩) with
            | .error k => Except.error k
            | .ok payload => Except.ok (someTag w ++ payload)) = _
        rw [hv, ite_bool_false (b := !true) rfl, he]
      · rw [List.length_append, hl]
        cases w <;> rfl
  · intro m id
    cases opt <;> rfl

end Anneal.MirSymExec.V2.ProgramExec

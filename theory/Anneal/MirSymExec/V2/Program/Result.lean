-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Conversion
public import Anneal.MirSymExec.V2.Program.Contract
public import Anneal.MirSymExec.V2.Program.Tags
public import Anneal.MirSymExec.V2.Program.Option

public section

/-!
# Stack representation of a fallible u16 conversion

A direct byte tag at offset zero distinguishes the two variants. The u16
occupies bytes two and three, and the conversion error occupies byte one.
The captured type IDs are arbitrary. Require this particular layout, and
check the tag, padding, payload and memory validity via the actual codecs.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

open Anneal.MirSymExec.V2

structure ResultIds where
  result : Nat
  success : Nat
  failure : Nat
  error : Nat
  kind : Nat

namespace ResultIds

/-- Read nominal IDs from the captured type. This operation does not
validate a layout. Clients still have to match `ids.ty` against the actual
type before the codec lemmas apply. -/
@[expose] def ofType? : MirTy → Option ResultIds
  | .adtEnum r [.struct_ a _, .struct_ b [.struct_ c [.enum e]]] =>
    some ⟨r.id, a.id, b.id, c.id, e.id⟩
  | _ => none

@[expose] def intError (ids : ResultIds) : EnumTy :=
  ⟨ids.kind, .isize, true, .scalar .i8 false, [0, 1, 2, 3, 4, 5]⟩

@[expose] def errorTy (ids : ResultIds) : MirTy :=
  .struct_ ⟨ids.error, 1, 0, [0]⟩ [.enum ids.intError]

@[expose] def okTy (ids : ResultIds) : MirTy :=
  .struct_ ⟨ids.success, 4, 1, [2]⟩ [.int .i16 false]

@[expose] def layout (ids : ResultIds) : AdtEnumLayout :=
  ⟨ids.result, 4, 1, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩

@[expose] def ty (ids : ResultIds) : MirTy :=
  .adtEnum ids.layout [ids.okTy,
    .struct_ ⟨ids.failure, 4, 1, [1]⟩ [ids.errorTy]]

@[expose] def overflow (ids : ResultIds) : Val :=
  .adtVal 1 (.tuple [.tuple [.enumVal ids.intError 2]])

theorem check_ok (ids : ResultIds) {v : Val}
    (hc : checkValV2 v (.int .i16 false) = true) :
    checkValV2 (.adtVal 0 (.tuple [v])) ids.ty = true :=
  (Bool.and_eq_true _ _).mpr ⟨hc, rfl⟩

/-- One layer of the enum codec. Keep the layout test abstract so that
reducing the codec does not recompute every field layout. -/
private theorem encode_zero (l : AdtEnumLayout) (t : MirTy) (ts : List MirTy)
    (v : Val) :
    encodeValV2 profileV2TargetEndian (.adtEnum l (t :: ts)) (.adtVal 0 v) =
      (if !checkValV2 (.adtVal 0 v) (.adtEnum l (t :: ts)) then
        Except.error FaultKind.unsupported
      else match layoutOfTyV2 (.adtEnum l (t :: ts)) with
        | none => .error .unsupported
        | some _ =>
          match encodeValV2 profileV2TargetEndian t v with
          | .error k => .error k
          | .ok buf => adtFinishEncodeV2 profileV2TargetEndian l 0 buf) := rfl

private theorem decode_enum (l : AdtEnumLayout) (vs : List MirTy)
    (bs : List AllocByte) :
    decodeValV2 profileV2TargetEndian (.adtEnum l vs) bs =
      (match layoutOfTyV2 (.adtEnum l vs) with
      | none => Except.error FaultKind.unsupported
      | some lay =>
        if !Nat.beq bs.length lay.size then .error .unsupported
        else match adtDecodeVariantV2 profileV2TargetEndian l bs with
          | .error k => .error k
          | .ok none => .ok none
          | .ok (some i) =>
            match decodeValNthV2 profileV2TargetEndian bs i vs with
            | .error k => .error k
            | .ok none => .ok none
            | .ok (some p) => .ok (some (Val.adtVal i p))) := rfl

private theorem encode_ok (ids : ResultIds)
    (hl : layoutOfTyV2 ids.ty = some ⟨4, 1⟩)
    (hs : layoutOfTyV2 ids.okTy = some ⟨4, 1⟩)
    {v : Val}
    (hc : checkValV2 v (.int .i16 false) = true) (x y : AllocByte)
    (he : encodeValV2 profileV2TargetEndian (.int .i16 false) v = .ok [x, y]) :
    encodeValV2 profileV2TargetEndian ids.ty (.adtVal 0 (.tuple [v])) =
      .ok [.init 0 none, .uninit, x, y] := by
  have hp : encodeValV2 profileV2TargetEndian ids.okTy (.tuple [v]) =
      .ok [.uninit, .uninit, x, y] := by
    have ho : checkValV2 (.tuple [v]) ids.okTy = true := ids.check_ok hc
    change (if !checkValV2 (.tuple [v]) ids.okTy then
        Except.error FaultKind.unsupported
      else match layoutOfTyV2 ids.okTy with
        | none => .error .unsupported
        | some _ => encodeStructFieldsV2 profileV2TargetEndian
            (List.replicate 4 .uninit) [2] [.int .i16 false] [v]) = _
    rw [ho, ite_bool_false (b := !true) rfl, hs]
    dsimp only
    unfold encodeStructFieldsV2
    rw [he]
    rfl
  have he := ids.check_ok hc
  unfold ty at hl he
  unfold ty
  rw [encode_zero, he, ite_bool_false (b := !true) rfl, hl, hp]
  rfl

private theorem decode_ok (ids : ResultIds)
    (hl : layoutOfTyV2 ids.ty = some ⟨4, 1⟩)
    (hs : layoutOfTyV2 ids.okTy = some ⟨4, 1⟩)
    {v : Val} (x y : AllocByte)
    (hd : decodeValV2 profileV2TargetEndian (.int .i16 false) [x, y] =
      .ok (some v)) :
    decodeValV2 profileV2TargetEndian ids.ty [.init 0 none, .uninit, x, y] =
      .ok (some (.adtVal 0 (.tuple [v]))) := by
  let bs := [AllocByte.init 0 none, .uninit, x, y]
  have hf : decodeStructFieldsV2 profileV2TargetEndian bs [2]
      [.int .i16 false] = .ok (some [v]) := by
    unfold decodeStructFieldsV2
    have hu : layoutOfTyV2 (.int .i16 false) = some ⟨2, 1⟩ := rfl
    rw [hu]
    dsimp only
    have hv : decodeValV2 profileV2TargetEndian (.int .i16 false)
        ((bs.drop 2).take 2) = .ok (some v) := hd
    rw [hv]
    rfl
  have hv : adtDecodeVariantV2 profileV2TargetEndian ids.layout bs =
      .ok (some 0) := by
    dsimp only [adtDecodeVariantV2, layout]
    rfl
  have hp : decodeValV2 profileV2TargetEndian ids.okTy bs =
      .ok (some (.tuple [v])) := by
    change (match layoutOfTyV2 ids.okTy with
      | none => Except.error FaultKind.unsupported
      | some lay =>
        if !Nat.beq bs.length lay.size then .error .unsupported
        else match decodeStructFieldsV2 profileV2TargetEndian bs [2]
            [.int .i16 false] with
          | .error k => .error k
          | .ok none => .ok none
          | .ok (some vs) => .ok (some (Val.tuple vs))) = _
    rw [hs, hf]
    rfl
  unfold ty at hl
  unfold ty
  rw [decode_enum, hl, hv]
  change (match decodeValV2 profileV2TargetEndian ids.okTy bs with
    | .error k => Except.error k
    | .ok none => Except.ok none
    | .ok (some p) => Except.ok (some (Val.adtVal 0 p))) = _
  rw [hp]

theorem readable_ok (ids : ResultIds)
    (ho : Readable ids.ty ids.overflow ⟨4, 1⟩)
    (hs : layoutOfTyV2 ids.okTy = some ⟨4, 1⟩)
    {sv : ScalarVal}
    (hc : checkValV2 (.scalar sv) (.int .i16 false) = true) :
    Readable ids.ty (.adtVal 0 (.tuple [.scalar sv])) ⟨4, 1⟩ := by
  refine ⟨⟨ho.1.1, rfl, ?_⟩, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ?_⟩
  · let ⟨bs, he, hl, hd⟩ := decodeValV2_encodeValV2_int hc
    cases bs with
    | nil => cases hl
    | cons x rest =>
      cases rest with
      | nil => cases hl
      | cons y tail =>
        cases tail with
        | cons _ _ => cases hl
        | nil =>
          exact ⟨_, ids.encode_ok ho.1.1 hs hc x y he, rfl,
            ids.decode_ok ho.1.1 hs x y hd⟩
  · intro m id
    rfl

end ResultIds

/-- Nominal type and codec checks that only depend on the captured layout. -/
structure TryLayout (ids : ResultIds) : Prop where
  admitted : enumAdmitted ids.intError = true
  ok : layoutOfTyV2 ids.okTy = some ⟨4, 1⟩
  err : MirTy.beq ids.errorTy ids.errorTy = true
  checked : checkValV2 ids.overflow ids.ty = true
  readable : Readable ids.ty ids.overflow ⟨4, 1⟩

/-- Compose a fallible usize-to-u16 conversion with the borrow for
`is_ok` and the release of its temporary. Both branches validate the
captured payload, including the layout of the integer error. -/
theorem try_u16_is_ok {cm : CallerMemory} {m : MemoryState}
    {ids : ResultIds} {x : BitVec 128} {test : Bool} {rest : Prop}
    (hl : TryLayout ids)
    (hm : Restored cm m)
    (hx : x.toNat < intWidthModulus .isize)
    (ht : decide (x.toNat < 65536) = test)
    (k : let v := narrowResult .i16 ids.intError x.toNat test
         let ms := spill m ids.ty v ⟨4, 1⟩
         Restored cm (afterFree ms (deallocateStack ms (address m))) → rest) :
    let v := narrowResult .i16 ids.intError x.toNat test
    let ms := spill m ids.ty v ⟨4, 1⟩
    let freed := deallocateStack ms (address m)
    execCoreCallOpWithMemOutcome m (.intTryFrom .isize false .i16 false)
      [(.int .isize false, unsigned .isize x)] ids.ty = .ok v m ∧
    checkValV2 v ids.ty = true ∧
    (Fresh m ∧ Readable ids.ty v ⟨4, 1⟩) ∧
    checkValV2 (.ptr (pointer m)) (.ref .shared ids.ty) = true ∧
    execCoreCallOpWithMemOutcome ms (.resultIsOk (.int .i16 false) ids.errorTy)
      [(.ref .shared ids.ty, .ptr (pointer m))] .bool = .ok (.bool test) ms ∧
    checkValV2 (.bool test) .bool = true ∧
    freed = .ok (afterFree ms freed) ∧ rest := by
  let ⟨he, hs, herr, hov, ho⟩ := hl
  have shape : adtResultShapeV2 (.int .i16 false) ids.errorTy [ids.okTy,
      .struct_ ⟨ids.failure, 4, 1, [1]⟩ [ids.errorTy]] = true := herr
  refine ⟨try_unsigned (d := .i16) (s := .isize) (x := x) (e := ids.intError)
    hx rfl he rfl ht, ?_⟩
  cases test with
  | true =>
    have hr := ids.readable_ok ho hs (scalar_ok .i16 x.toNat)
    have hd := hm.release hr
    exact ⟨ids.check_ok (scalar_ok _ _), ⟨hm.2.1, hr⟩, rfl,
      result_isOk (ok := .int .i16 false) (err := ids.errorTy)
        (load_enum hm.2.1 hr) shape, rfl, hd.1, k hd.2⟩
  | false =>
    have hd := hm.release ho
    exact ⟨hov, ⟨hm.2.1, ho⟩, rfl,
      result_isOk (ok := .int .i16 false) (err := ids.errorTy)
        (load_enum hm.2.1 ho) shape, rfl, hd.1, k hd.2⟩

end Anneal.MirSymExec.V2.ProgramExec

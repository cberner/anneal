-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetIds
public import Anneal.MirWp.TbCore
public import Anneal.MirWp.TbCalls
public import Anneal.MirWp.TbTransient
public import Anneal.Redb.LeafHeader
public import Anneal.Redb.RetainedFold

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafHeader Anneal.Redb.LeafField

abbrev usize := Anneal.Redb.Retained.word
theorem checked {d : Nat} {tys : List MirTy} {s : StateTb}
    {ls ls₁ ls₂ : List LocalSlot} {ts ts₁ ts₂ : List TbTagVal}
    {op : BinOp} {x y z : Val} {lhs rhs : Operand} {ty : MirTy}
    {vt : List VTableDesc}
    (ok : op = .subWithOverflow ∨ op = .addWithOverflow)
    (left : evalPrimitiveOperandTb tys ls ts s lhs = .ok (x, ls₁, ts₁, s))
    (right : evalPrimitiveOperandTb tys ls₁ ts₁ s rhs = .ok (y, ls₂, ts₂, s))
    (compute : evalBinOp op x y = .ok z) :
    evalRvalueTb {} (some d) tys ls ts s ty (.binaryOp op lhs rhs) vt =
      .ok (z, .none, ls₂, ts₂, s) := by
  cases ok <;> subst op <;>
    (dsimp only [evalRvalueTb]
     rw [left]
     dsimp only
     rw [right]
     dsimp only
     rw [compute])

theorem small {n : Nat} (h : n < Retained.limit) :
    (BitVec.ofNat 128 n).toNat < intWidthModulus .isize := by
  rw [bv_toNat_ofNat_of_lt (Nat.lt_trans h (by decide))]
  exact h

theorem valid {n : Nat} (h : n < Retained.limit) :
    checkValV2 (usize n) unsigned = true := checkVal_scalar_of_toNat_lt (small h)

theorem emitted {n : Nat} (h : n < Retained.limit) :
    usizeScalarVal n = usize n := by
  unfold usizeScalarVal
  rw [truncateBits_of_toNat_lt (small h)]

abbrev pairTy := MirTy.tuple [unsigned, .bool]
abbrev okVal (n : Nat) := Val.tuple [usize n, .bool false]

theorem validPair {n : Nat} (h : n < Retained.limit) :
    checkValV2 (okVal n) pairTy = true := by
  change (checkValV2 (usize n) unsigned && true) = true
  rw [valid h]
  rfl

abbrev byteSlice := MirTy.slice (.int .i8 false)
abbrev byteRef := MirTy.ref .shared byteSlice

/-- The accessor's actual stored widths and nested slice select this page.
A valid Rust allocation layout fits in isize on this 64-bit target. Only
the weaker usize bound on the page's own backing allocation is needed
to advance its slice pointer without wrapping. -/
structure Page (s : StateTb) (v : Val) (fmt : Layout) (raw : Bytes) (n : Nat) : Prop where
  header : Header s.mem v n
  fields : ∃ aid off p len a b,
    v = argument aid off ∧
    Field s.mem aid off 0 16 (.option unsigned) (.optionVal (fmt.keyWidth.map usize)) ∧
    Field s.mem aid off 2 16 (.option unsigned) (.optionVal (fmt.valueWidth.map usize)) ∧
    Field s.mem aid off 4 16 byteRef (.slicePtr p len) ∧
    Ref s byteSlice (.slicePtr p len)
      (tbReadValTags aid (startByte off 4) byteRef (.slicePtr p len) s.memTags) ∧
    p.allocId = some a ∧ findAllocation a s.mem.allocations = some b ∧
    len.toNat = raw.length ∧
    (b.bytes.drop p.offsetBytes.toNat).take len.toNat = raw.map (fun x => .init x none) ∧
    b.bytes.length < Retained.limit

theorem Page.keep {s u : StateTb} {v : Val} {fmt : Layout} {raw : Bytes} {n : Nat}
    (p : Page s v fmt raw n) (keep : Preserve s u) : Page u v fmt raw n := by
  let ⟨aid, off, ptr, len, a, b, shape, k, w, d, ref, id, find, size, data⟩ := p.fields
  refine ⟨p.header.keep keep, aid, off, ptr, len, a, b, shape, ?_, ?_, ?_, ?_, id,
    ?_, size, data⟩
  · rw [keep.mem]; exact k
  · rw [keep.mem]; exact w
  · rw [keep.mem]; exact d
  · rw [keep.stored]; exact ref.keep keep
  · rw [keep.mem]; exact find

theorem stillBelow {s u : StateTb} (keep : Stable s u) (below : Below s.nextFrameId s.tbState.frames) :
    Below u.nextFrameId u.tbState.frames := by
  rw [keep.frames]
  exact fun _ mem => Nat.lt_of_lt_of_le (below _ mem) keep.next

theorem splitMeasurement {fmt : Layout} {raw : Bytes} {n i j x : Nat}
    (range : i < j) (bound : j ≤ n) (measure : Retained.lengthOfPairs fmt raw n i j = some x) :
    ∃ base a b, Retained.keyPositions fmt raw n n = some base ∧
      Retained.distance raw.length (Retained.valuePositions fmt raw n base) i j = some a ∧
      Retained.distance raw.length (Retained.keyPositions fmt raw n) i j = some b ∧ x = a + b := by
  have nz : ¬ j = 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) range)
  unfold Retained.lengthOfPairs at measure
  rw [ite_eq_right nz, ite_eq_left (And.intro (Nat.lt_of_lt_of_le range bound) bound)] at measure
  dsimp only at measure
  cases h : Retained.keyPositions fmt raw n n with
  | none => rw [h] at measure; cases measure
  | some base =>
    rw [h] at measure
    dsimp only at measure
    cases val : Retained.distance raw.length (Retained.valuePositions fmt raw n base) i j with
    | none => rw [val] at measure; cases measure
    | some a =>
      rw [val] at measure
      cases key : Retained.distance raw.length (Retained.keyPositions fmt raw n) i j with
      | none => rw [key] at measure; cases measure
      | some b =>
        rw [key] at measure
        cases measure
        exact ⟨base, a, b, rfl, val, rfl, rfl⟩

theorem endpoints {limit i j amount : Nat} {pos : Nat → Option Nat}
    (measure : Retained.distance limit pos i j = some amount) :
    ∃ x y, pos j = some x ∧ pos i = some y ∧ y ≤ x ∧ x ≤ limit ∧ amount = x - y := by
  unfold Retained.distance at measure
  cases hy : pos i with
  | none => rw [hy] at measure; cases measure
  | some y =>
    rw [hy] at measure
    cases hx : pos j with
    | none => rw [hx] at measure; cases measure
    | some x =>
      rw [hx] at measure
      dsimp only at measure
      cases Decidable.em (y ≤ x ∧ x ≤ limit) with
      | inl ok =>
        rw [ite_eq_left ok] at measure
        cases measure
        exact ⟨x, y, rfl, rfl, ok.1, ok.2, rfl⟩
      | inr bad => rw [ite_eq_right bad] at measure; cases measure

end Removals

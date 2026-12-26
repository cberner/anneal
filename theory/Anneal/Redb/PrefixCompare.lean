-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.Prefix
public import Anneal.MirWp.TbTransient

@[expose] public section

namespace Anneal.Redb.KeyOrder.Prefix

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp Anneal.MirWp.ReadState

/-!
The byte separator closure compares two &&u8 fields by reference. The
two forwarding impls and the final comparison install nested protectors.
The bytes, or the pointers leading to them, may share an allocation.
-/

/-- The bits and stored provenance at a pointer, independent of the
tag used to read them. Each forwarding call gets a fresh read tag. -/
inductive Cell (s : StateTb) (ty : MirTy) : Val → Val → TbTagVal → Prop where
  | atPtr {id size align : Nat} {off : UInt64} {value : Val} {tag : TbTagVal}
      (lay : layoutOfTyV2 ty = some ⟨size,align⟩)
      (width : tbPointeeSize ty none none = some size)
      (load : loadIndirectV2 s.mem ty ⟨id,off.toNat⟩ = .ok (some value))
      (prov : tbCheckMemProvOk s.mem id off.toNat size ty value = true)
      (tags : tbReadValTags id off.toNat ty value s.memTags = tag) :
      Cell s ty (.ptr ⟨some id,off,.isize⟩) value tag

variable {s u : StateTb} {ty : MirTy} {v w : Val} {tv tw : TbTagVal}

theorem Cell.keep (cell : Cell s ty v w tw) (pres : Preserve s u) :
    Cell u ty v w tw := by
  cases cell with
  | atPtr lay width load prov tags =>
    exact .atPtr lay width (by rw [pres.mem]; exact load)
      (by rw [pres.mem]; exact prov) (by rw [pres.stored]; exact tags)

theorem Cell.read (cell : Cell s ty v w tw) (access : Shared s ty v tv) :
    ∃ z, tbReadCmpArg s (.ref .shared ty, v) tv = .ok (z, (ty, w), tw) ∧ Stable s z := by
  cases cell with
  | @atPtr id size align off value tag lay width load prov tags =>
    cases access with
    | ptr eq range =>
      rw [width] at eq
      cases eq
      let ⟨z, step, stable⟩ := range.read (start := off.toNat) (width := size) (Nat.le_refl _)
      refine ⟨z, ?_, stable⟩
      dsimp only [tbReadCmpArg, loadIndirectTb]
      rw [lay]
      dsimp only at step
      dsimp only
      rw [step]
      dsimp only
      rw [stable.mem, load]
      dsimp only
      rw [prov, stable.stored, tags]
      rfl

/-- One call to PartialEq, including both argument reborrows, both
loads and the removal of the two protectors after the continuation. -/
theorem forward {other : MirTy} {r x y result : Val} {tr tx ty' : TbTagVal}
    (left : Shared s ty v tv) (right : Shared s other r tr)
    (lhs : Cell s ty v x tx) (rhs : Cell s other r y ty')
    (below : Below s.nextFrameId s.tbState.frames)
    {f : StateTb → (MirTy × Val) → (MirTy × Val) → TbTagVal → TbTagVal →
      CoreCallOutcome × TbTagVal × StateTb}
    (body : ∀ t : StateTb, Preserve s t → Below t.nextFrameId t.tbState.frames →
      ∃ z : StateTb, f t (ty,x) (other,y) tx ty' = (.ok result z.mem, .none, z) ∧ Stable t z) :
    ∃ z : StateTb, tbWithCmpValues { localFacts := [] } s (.ref .shared ty,v) (.ref .shared other,r) tv tr f =
        (.ok result z.mem, .none, z) ∧ Stable s z := by
  unfold tbWithCmpValues
  apply ReadState.compare left right below
  intro t lt rt pres top l r'
  let ⟨u, one, a⟩ := (lhs.keep pres).read l
  let ⟨z, two, b⟩ := (rhs.keep (pres.trans a.toPreserve)).read (r'.keep a.toPreserve)
  have read := a.trans b
  let ⟨out, done, keep⟩ := body z (pres.trans read.toPreserve) (read.top top).below
  refine ⟨out, ?_, read.trans keep⟩
  rw [one]
  dsimp only
  rw [two]
  exact done

private theorem decode (x : UInt8) :
    decodeScalar ⟨.i8, false, BitVec.ofNat 128 x.toNat⟩ = Int.ofNat x.toNat := by
  have bound := u8_toNat_lt x
  have small := bv_toNat_ofNat_of_lt (Nat.lt_trans bound
    (show Nat.pow 2 8 < Nat.pow 2 128 from by decide))
  rw [decodeScalar_unsigned_of_lt (by rw [small]; exact bound), small]

theorem compareBytes (x y : UInt8) :
    evalBinOp .eq (byteValue x) (byteValue y) = .ok (.bool (equalByte x y)) := by
  unfold byteValue
  rw [(evalBinOp_cmp_eq .i8 false _ _).1, decode, decode]
  unfold equalByte byteCmp
  change Except.ok (Val.bool (decide (Int.ofNat x.toNat = Int.ofNat y.toNat))) = _
  have no (h : x.toNat ≠ y.toNat) : decide (Int.ofNat x.toNat = Int.ofNat y.toNat) = false :=
    decide_eq_false (fun eq => h (congrArg Int.toNat eq))
  cases Nat.lt_or_ge x.toNat y.toNat with
  | inl lt => rw [no (Nat.ne_of_lt lt), nat_blt_true lt]; rfl
  | inr le =>
    rw [nat_blt_false le]
    cases Nat.lt_or_ge y.toNat x.toNat with
    | inl gt => rw [no (Ne.symm (Nat.ne_of_lt gt)), nat_blt_true gt]; rfl
    | inr ge =>
      rw [nat_blt_false ge, Nat.le_antisymm le ge, decide_eq_true (Eq.refl (Int.ofNat x.toNat))]
      rfl

abbrev byte := MirTy.int .i8 false
abbrev one := MirTy.ref .shared byte
abbrev two := MirTy.ref .shared one
abbrev three := MirTy.ref .shared two

/-- Facts about the two outer pointer slots and the underlying byte.
The pointee tags of the slots are the ones used for the next call. -/
inductive ByteArg (s : StateTb) (v : Val) (tv : TbTagVal) (x : UInt8) : Prop where
  | intro {field data : Val} {ft dt : TbTagVal}
      (outer : Shared s two v tv) (slot : Cell s two v field ft)
      (inner : Shared s one field ft) (ptr : Cell s one field data dt)
      (access : Shared s byte data dt) (load : Cell s byte data (byteValue x) .none)

/-- The core operation used by the captured equality predicate is exact
and preserves the bytes and provenance of both keys. -/
theorem compareEq {x y : UInt8} (left : ByteArg s v tv x) (right : ByteArg s w tw y)
    (below : Below s.nextFrameId s.tbState.frames) :
    ∃ z : StateTb, execCoreCallTb { localFacts := [] } 0 { isFreeze := true } s (.refIntPartialEq .i8 false false)
      [(three,v), (three,w)] [tv, tw] .bool = (.ok (.bool (equalByte x y)) z.mem, .none, z) ∧
      Stable s z := by
  let ⟨lx, ls, lf, lp, ld, lc⟩ := left
  let ⟨rx, rs, rf, rp, rd, rc⟩ := right
  change ∃ z : StateTb,
    (tbWithCmpValues { localFacts := [] } s (three,v) (three,w) tv tw fun s1 l1 r1 lt1 rt1 =>
      tbWithCmpValues { localFacts := [] } s1 l1 r1 lt1 rt1 fun s2 l2 r2 lt2 rt2 =>
      tbWithCmpValues { localFacts := [] } s2 l2 r2 lt2 rt2 fun t a b _ _ =>
        match evalBinOp .eq a.2 b.2 with
        | .error k => (.fault k, .none, t)
        | .ok c => (.ok c t.mem, .none, t)) = (.ok (.bool (equalByte x y)) z.mem, .none, z) ∧
      Stable s z
  apply forward lx rx ls rs below
  intro u a first
  apply forward (lf.keep a) (rf.keep a) (lp.keep a) (rp.keep a) first
  intro t b second
  have ab := a.trans b
  apply forward (ld.keep ab) (rd.keep ab) (lc.keep ab) (rc.keep ab) second
  intro z _ _
  refine ⟨z, ?_, .refl z⟩
  dsimp only
  rw [compareBytes]

end Anneal.Redb.KeyOrder.Prefix

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp.Reflection
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Operand
public import Anneal.AutoV2.Args
public import Anneal.AutoV2.Borrow
public import Anneal.AutoV2.Scalar
public import Anneal.AutoV2.ScalarRvalue

public section

/-!
# Branches (`Anneal.AutoV2.Branch`)

A branch on a boolean or a discriminant says more about the local that the
value was computed from. `refineBool` and `refineDiscr` record that, and return
`none` for a branch that cannot be taken.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- An edge to a block, with the frame on arrival. -/
abbrev Edge := BasicBlockId × List AS

/-- Restrict the integer in local `j` to `lo..=hi`. `none` means that no value
is left. -/
@[expose] noncomputable def refineRange (st : List AS) (j : LocalId)
    (lo hi : Nat) : Option (List AS) :=
  match Trusted.MirSemantics.getElem? st j with
  | some (.val a) =>
    if Nat.ble (Nat.max lo a.lo) (Nat.min hi a.hi) then
      some (setAt j (.val (.range (Nat.max lo a.lo) (Nat.min hi a.hi))) st)
    else none
  | _ => some st

/-- The frame when a boolean described by `a` equals `b`. -/
@[expose] noncomputable def refineBool (st : List AS) (a : AV) (b : Bool) :
    Option (List AS) :=
  match a with
  | .bool c =>
    match c, b with
    | true, true | false, false => some st
    | _, _ => none
  | .test j tlo thi flo fhi =>
    match b with
    | true => refineRange st j tlo thi
    | false => refineRange st j flo fhi
  | .rel (.below j k) =>
    match b, Trusted.MirSemantics.getElem? st j with
    | true, some (.val _) => some (setAt j (.val (.rel (.idx k))) st)
    | _, _ => some st
  | _ => some st

/-- The frame when a discriminant described by `a` equals `i`. -/
@[expose] noncomputable def refineDiscr (st : List AS) (a : AV) (i : Nat) :
    Option (List AS) :=
  match a with
  | .discr j =>
    if Nat.ble i 1 then
      match Trusted.MirSemantics.getElem? st j with
      | some (.val (.variant k)) => if Nat.beq i k then some st else none
      | some (.val .any) => some (setAt j (.val (.variant i)) st)
      | _ => some st
    else none
  | .discrAt k j _ =>
    match Trusted.MirSemantics.getElem? st k with
    | some (.val .any) => some (setAt k (.val (.tag j i)) st)
    | _ => some st
  | _ => some st

/-- The edges that exist. -/
@[expose] def edge (t : BasicBlockId) : Option (List AS) → List Edge
  | some st => [(t, st)]
  | none => []

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- A better description of one slot. -/
theorem FrameOk.improve (h : FrameOk W B tys st ls m) {j : LocalId}
    {ty : MirTy} {a : AV} {v : Val} {s : AS}
    (hty : Trusted.MirSemantics.getElem? tys j = some ty)
    (hst : Trusted.MirSemantics.getElem? st j = some s)
    (hl : Trusted.MirSemantics.getElem? ls j = some (.immediate (some v)))
    (hv : AVOk W B tys ls ty a v) :
    FrameOk W B tys (setAt j (.val a) st) ls m := by
  refine ⟨h.ext, h.wf, h.wdom, fun k tk htk => ?_, h.len, h.fresh, h.apart⟩
  cases Nat.decEq k j with
  | isTrue he =>
    subst he
    rw [hty] at htk
    injection htk with htk
    subst htk
    exact ⟨.val a, _, getElem?_setAt_same _ hst, hl, v, rfl, hv⟩
  | isFalse hne =>
    exact match h.slots k tk htk with
    | ⟨sk, slk, hsk, hlk, hOk⟩ => by
      exact ⟨sk, slk, (getElem?_setAt_other _ st hne).trans hsk, hlk, hOk⟩

theorem nat_max_le {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) :
    Nat.max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c
  cases Nat.decLe a b with
  | isTrue h => rw [ite_eq_left h]; exact h2
  | isFalse h => rw [ite_eq_right h]; exact h1

theorem nat_le_min {a b c : Nat} (h1 : c ≤ a) (h2 : c ≤ b) :
    c ≤ Nat.min a b := by
  change c ≤ (if a ≤ b then a else b)
  cases Nat.decLe a b with
  | isTrue h => rw [ite_eq_left h]; exact h1
  | isFalse h => rw [ite_eq_right h]; exact h2

/-- `refineRange` is sound. -/
theorem refineRange_ok (h : FrameOk W B tys st ls m) {j : LocalId}
    {w : IntWidth} {bits : BitVec 128} {lo hi : Nat}
    (hty : Trusted.MirSemantics.getElem? tys j = some (.int w false))
    (hl : Trusted.MirSemantics.getElem? ls j =
      some (.immediate (some (.scalar ⟨w, false, bits⟩))))
    (h1 : lo ≤ bits.toNat) (h2 : bits.toNat ≤ hi) :
    ∃ st', refineRange st j lo hi = some st' ∧ FrameOk W B tys st' ls m := by
  unfold refineRange
  exact match h.slots j _ hty with
  | ⟨s, sl, hs, hl', hOk⟩ => by
    rw [hs]
    cases s with
    | val a =>
      dsimp only
      exact match hOk with
      | ⟨v, hv, hAV⟩ => by
        subst hv
        rw [hl] at hl'
        injection hl' with hl'
        injection hl' with hl'
        injection hl' with hl'
        subst hl'
        have hI := hAV.interval
        have hLo : Nat.max lo a.lo ≤ bits.toNat := nat_max_le h1 hI.1
        have hHi : bits.toNat ≤ Nat.min hi a.hi := nat_le_min h2 hI.2
        rw [nat_ble_true (Nat.le_trans hLo hHi)]
        exact ⟨_, rfl, h.improve hty hs hl
          ⟨w, bits, rfl, rfl, hAV.check, hLo, hHi⟩⟩
    | _ => exact ⟨st, rfl, h⟩

/-- `refineBool` is sound, and `none` only for an impossible branch. -/
theorem refineBool_ok (h : FrameOk W B tys st ls m) {a : AV} {ty : MirTy}
    {b : Bool} (ha : AVOk W B tys ls ty a (.bool b)) :
    ∃ st', refineBool st a b = some st' ∧ FrameOk W B tys st' ls m := by
  cases a with
  | bool c =>
    exact match ha with
    | ⟨_, hv⟩ => by
      injection hv with hv
      subst hv
      cases b <;> exact ⟨st, rfl, h⟩
  | test j tlo thi flo fhi =>
    exact match ha with
    | ⟨_, b', w, bits, hv, hty, hl, h1, h2⟩ => by
      injection hv with hv
      subst hv
      cases b with
      | true => exact refineRange_ok h hty hl (h1 rfl).1 (h1 rfl).2
      | false => exact refineRange_ok h hty hl (h2 rfl).1 (h2 rfl).2
  | rel r =>
    cases r with
    | below j k =>
      exact match ha with
      | ⟨b', bits, n, _, hv, hty, hl, hS, hLt⟩ => by
        injection hv with hv
        subst hv
        cases b with
        | false => exact ⟨st, rfl, h⟩
        | true =>
          unfold refineBool
          dsimp only
          exact match h.slots j _ hty with
          | ⟨s, sl, hs, hl', hOk⟩ => by
            rw [hs]
            cases s with
            | val c =>
              exact match hOk with
              | ⟨v, hv, hAV⟩ => by
                subst hv
                rw [hl] at hl'
                injection hl' with hl'
                injection hl' with hl'
                injection hl' with hl'
                subst hl'
                exact ⟨_, rfl, h.improve hty hs hl
                  ⟨bits, n, rfl, rfl, hAV.check, hS, hLt rfl⟩⟩
            | _ => exact ⟨st, rfl, h⟩
    | _ => exact ⟨st, rfl, h⟩
  | _ => exact ⟨st, rfl, h⟩

theorem variantOf_le {o : Option Val} {i : Nat}
    (h : variantOf (.optionVal o) = some i) : i ≤ 1 := by
  cases o with
  | none => injection h with h; subst h; exact Nat.zero_le 1
  | some x => injection h with h; subst h; exact Nat.le_refl 1

/-- `refineDiscr` is sound. -/
theorem refineDiscr_ok (h : FrameOk W B tys st ls m) {a : AV} {ty : MirTy}
    {sv : ScalarVal} (ha : AVOk W B tys ls ty a (.scalar sv)) :
    ∃ st', refineDiscr st a sv.bits.toNat = some st' ∧
      FrameOk W B tys st' ls m := by
  cases a with
  | discr j =>
    exact match ha with
    | ⟨_, t, o, i, hty, hl, hi, hv⟩ => by
      injection hv with hv
      subst hv
      have hLe := variantOf_le hi
      have hBits : (BitVec.ofNat 128 i).toNat = i :=
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLe (by decide))
      unfold refineDiscr
      dsimp only
      rw [hBits, nat_ble_true hLe]
      exact match h.slots j _ hty with
      | ⟨s, sl, hs, hl', hOk⟩ => by
        rw [hs]
        cases s with
        | val b =>
          exact match hOk with
          | ⟨v, hv, hAV⟩ => by
            subst hv
            rw [hl] at hl'
            injection hl' with hl'
            injection hl' with hl'
            injection hl' with hl'
            subst hl'
            cases b with
            | any =>
              exact ⟨_, rfl, h.improve hty hs hl ⟨hAV, hi⟩⟩
            | variant k =>
              exact match hAV with
              | ⟨_, hk⟩ => by
                rw [hi] at hk
                injection hk with hk
                subst hk
                change ∃ st', (if Nat.beq i i then some st else none) =
                  some st' ∧ _
                rw [nat_beq_refl]
                exact ⟨st, rfl, h⟩
            | _ => exact ⟨st, rfl, h⟩
        | _ => exact ⟨st, rfl, h⟩
  | discrAt k j n =>
    exact match ha with
    | ⟨_, tk, r, i, hty, hl, _, hT, _, hi, hv⟩ => by
      injection hv with hv
      subst hv
      have hBits : (BitVec.ofNat 128 i).toNat = i :=
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi (by decide))
      unfold refineDiscr
      dsimp only
      rw [hBits]
      exact match h.slots k _ hty with
      | ⟨s, sl, hs, hl', hOk⟩ => by
        rw [hs]
        cases s with
        | val b =>
          exact match hOk with
          | ⟨v, hv, hAV⟩ => by
            subst hv
            rw [hl] at hl'
            injection hl' with hl'
            injection hl' with hl'
            injection hl' with hl'
            subst hl'
            cases b with
            | any => exact ⟨_, rfl, h.improve hty hs hl ⟨hAV, hT⟩⟩
            | _ => exact ⟨st, rfl, h⟩
        | _ => exact ⟨st, rfl, h⟩
  | _ => exact ⟨st, rfl, h⟩

end

/-! ## `switchInt` -/

/-- Edges of a switch on a boolean described by `a`. -/
@[expose] noncomputable def boolEdges (st : List AS) (a : AV)
    (branches : List (BitVec 128 × BasicBlockId)) (otherwise : BasicBlockId) :
    Option (List Edge) :=
  match evalBoolSwitchBranches true otherwise branches,
      evalBoolSwitchBranches false otherwise branches with
  | .ok t, .ok f =>
    some (edge t (refineBool st a true) ++ edge f (refineBool st a false))
  | _, _ => none

/-- Case `i` of a switch on a discriminant is among the branches. -/
@[expose] noncomputable def hasCase (i : Nat) :
    List (BitVec 128 × BasicBlockId) → Bool
  | [] => false
  | (bits, _) :: rest => Nat.beq bits.toNat i || hasCase i rest

/-- Edges to the explicit cases of a switch on an integer of width `w`. -/
@[expose] noncomputable def caseEdges (st : List AS) (a : AV) (w : IntWidth) :
    List (BitVec 128 × BasicBlockId) → Option (List Edge)
  | [] => some []
  | (bits, t) :: rest =>
    match caseEdges st a w rest with
    | none => none
    | some es =>
      if truncateBits w bits != bits then none
      else some (edge t (refineDiscr st a bits.toNat) ++ es)

/-- Edge to the default case. A discriminant that some case covers is
excluded. -/
@[expose] noncomputable def otherEdges (st : List AS) (a : AV)
    (branches : List (BitVec 128 × BasicBlockId)) (t : BasicBlockId) :
    List Edge :=
  match a with
  | .discr _ =>
    match hasCase 0 branches, hasCase 1 branches with
    | true, true => []
    | true, false => edge t (refineDiscr st a 1)
    | false, true => edge t (refineDiscr st a 0)
    | false, false => [(t, st)]
  | .discrAt _ _ n =>
    if allBelow (fun i => hasCase i branches) n then [] else [(t, st)]
  | _ => [(t, st)]

/-- Edges of a switch on an operand of type `ty` described by `a`. -/
@[expose] noncomputable def switchEdges (st : List AS) (ty : MirTy) (a : AV)
    (targets : SwitchTargets) : Option (List Edge) :=
  if isBoolTy ty then boolEdges st a targets.branches targets.otherwise
  else
    match asInt ty with
    | some (w, _) =>
      match caseEdges st a w targets.branches with
      | some es =>
        some (es ++ otherEdges st a targets.branches targets.otherwise)
      | none => none
    | none => none

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- One of the edges is taken. -/
@[expose] def EdgeOk (W : WriteSet) (B : MemoryState) (tys : List MirTy)
    (ls : List LocalSlot) (m : MemoryState) (es : List Edge)
    (t : BasicBlockId) : Prop :=
  ∃ st, (t, st) ∈ es ∧ FrameOk W B tys st ls m

theorem mem_edge {t : BasicBlockId} {o : Option (List AS)} {st : List AS}
    (h : o = some st) : (t, st) ∈ edge t o := by
  subst h
  exact .head _

theorem EdgeOk.left {es es' : List Edge} {t : BasicBlockId}
    (h : EdgeOk W B tys ls m es t) : EdgeOk W B tys ls m (es ++ es') t :=
  match h with
  | ⟨st, h1, h2⟩ => ⟨st, mem_append_left es' h1, h2⟩

theorem EdgeOk.right {es es' : List Edge} {t : BasicBlockId}
    (h : EdgeOk W B tys ls m es' t) : EdgeOk W B tys ls m (es ++ es') t :=
  match h with
  | ⟨st, h1, h2⟩ => ⟨st, mem_append_right es h1, h2⟩

theorem boolEdges_ok (h : FrameOk W B tys st ls m) {a : AV} {ty : MirTy}
    {b : Bool} (ha : AVOk W B tys ls ty a (.bool b))
    {branches : List (BitVec 128 × BasicBlockId)} {otherwise : BasicBlockId}
    {es : List Edge} (he : boolEdges st a branches otherwise = some es) :
    ∃ t, evalBoolSwitchBranches b otherwise branches = .ok t ∧
      EdgeOk W B tys ls m es t := by
  unfold boolEdges at he
  cases h1 : evalBoolSwitchBranches true otherwise branches with
  | error k => rw [h1] at he; injection he
  | ok t =>
    cases h2 : evalBoolSwitchBranches false otherwise branches with
    | error k => rw [h1, h2] at he; injection he
    | ok f =>
      rw [h1, h2] at he
      injection he with he
      subst he
      exact match refineBool_ok h ha with
      | ⟨st', hr, hF⟩ => by
        cases b with
        | true => exact ⟨t, h1, EdgeOk.left ⟨st', mem_edge hr, hF⟩⟩
        | false => exact ⟨f, h2, EdgeOk.right ⟨st', mem_edge hr, hF⟩⟩

theorem bne_false_eq {x y : BitVec 128} (h : (x != y) = false) : x = y := by
  cases hb : x == y with
  | true => exact eq_of_beq hb
  | false =>
    have h' : (!(x == y)) = false := h
    rw [hb] at h'
    injection h'

theorem evalSwitch_cons (w : IntWidth) (sBits bits : BitVec 128)
    (t otherwise : BasicBlockId) (rest : List (BitVec 128 × BasicBlockId)) :
    evalSwitchBranches w sBits otherwise ((bits, t) :: rest) =
      if truncateBits w bits != bits then .error .unsupported
      else if truncateBits w sBits == truncateBits w bits then .ok t
      else evalSwitchBranches w sBits otherwise rest := rfl

/-- A switch on an integer takes an explicit case with an equal value, or the
default when no case is equal. -/
theorem caseEdges_ok (h : FrameOk W B tys st ls m) {a : AV} {ty : MirTy}
    {sv : ScalarVal} (ha : AVOk W B tys ls ty a (.scalar sv))
    (hwf : truncateBits sv.width sv.bits = sv.bits)
    {otherwise : BasicBlockId} :
    ∀ {branches : List (BitVec 128 × BasicBlockId)} {es : List Edge},
      caseEdges st a sv.width branches = some es →
      ∃ t, evalSwitchBranches sv.width sv.bits otherwise branches = .ok t ∧
        (EdgeOk W B tys ls m es t ∨
          t = otherwise ∧ hasCase sv.bits.toNat branches = false)
  | [], es, _ => ⟨otherwise, rfl, .inr ⟨rfl, rfl⟩⟩
  | (bits, t) :: rest, es, he => by
    unfold caseEdges at he
    cases h1 : caseEdges st a sv.width rest with
    | none => rw [h1] at he; injection he
    | some es' =>
      rw [h1] at he
      dsimp only at he
      cases h2 : (truncateBits sv.width bits != bits) with
      | true => rw [h2] at he; injection he
      | false =>
        rw [h2] at he
        injection he with he
        subst he
        have hEq := bne_false_eq h2
        rw [evalSwitch_cons, h2, hwf, hEq]
        cases h3 : (sv.bits == bits) with
        | true =>
          have hB : sv.bits = bits := eq_of_beq h3
          exact match refineDiscr_ok h ha with
          | ⟨st', hr, hF⟩ => by
            rw [hB] at hr
            exact ⟨t, rfl, .inl (EdgeOk.left ⟨st', mem_edge hr, hF⟩)⟩
        | false =>
          exact match caseEdges_ok (otherwise := otherwise) h ha hwf h1 with
          | ⟨t', h4, hOr⟩ => by
            refine ⟨t', h4, ?_⟩
            induction hOr with
            | inl hE => exact .inl hE.right
            | inr hO =>
              refine .inr ⟨hO.1, ?_⟩
              change (Nat.beq bits.toNat sv.bits.toNat ||
                hasCase sv.bits.toNat rest) = false
              rw [hO.2, Bool.or_false]
              cases h5 : Nat.beq bits.toNat sv.bits.toNat with
              | false => rfl
              | true =>
                have h6 : sv.bits = bits := by
                  rw [← bitVec128_ofNat_toNat sv.bits,
                    ← nat_eq_of_beq h5,
                    bitVec128_ofNat_toNat bits]
                rw [h6, beq_self_eq_true] at h3
                injection h3

theorem otherEdges_ok (h : FrameOk W B tys st ls m) {a : AV} {ty : MirTy}
    {sv : ScalarVal} (ha : AVOk W B tys ls ty a (.scalar sv))
    {branches : List (BitVec 128 × BasicBlockId)} {t : BasicBlockId}
    (hNo : hasCase sv.bits.toNat branches = false) :
    EdgeOk W B tys ls m (otherEdges st a branches t) t := by
  have hAll : EdgeOk W B tys ls m [(t, st)] t := ⟨st, .head _, h⟩
  cases a with
  | discr j =>
    exact match refineDiscr_ok h ha with
    | ⟨st', hr, hF⟩ => by
      exact match ha with
      | ⟨_, _, o, i, _, _, hi, hv⟩ => by
        injection hv with hv
        subst hv
        have hLe := variantOf_le hi
        have hBits : (BitVec.ofNat 128 i).toNat = i :=
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hLe (by decide))
        rw [hBits] at hNo hr
        unfold otherEdges
        dsimp only
        have hCase : i = 0 ∨ i = 1 := by
          cases i with
          | zero => exact .inl rfl
          | succ n =>
            cases n with
            | zero => exact .inr rfl
            | succ k =>
              exact absurd (Nat.le_of_succ_le_succ hLe) (Nat.not_succ_le_zero _)
        induction hCase with
        | inl h0 =>
          subst h0
          rw [hNo]
          cases hasCase 1 branches with
          | true => exact ⟨st', mem_edge hr, hF⟩
          | false => exact hAll
        | inr h1 =>
          subst h1
          rw [hNo]
          cases hasCase 0 branches with
          | true => exact ⟨st', mem_edge hr, hF⟩
          | false => exact hAll
  | discrAt k j n =>
    exact match ha with
    | ⟨_, _, _, i, _, _, _, _, hn, hi, hv⟩ => by
      injection hv with hv
      subst hv
      rw [show (BitVec.ofNat 128 i).toNat = i from
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi (by decide))] at hNo
      unfold otherEdges
      dsimp only
      cases h1 : allBelow (fun i => hasCase i branches) n with
      | false => exact hAll
      | true =>
        have := (allBelow_spec h1 i hn).symm.trans hNo
        injection this
  | _ => exact hAll

end

end Anneal.AutoV2

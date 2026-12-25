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
public import Anneal.AutoV2.Tagged
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Operand

public section

/-!
# Reading and borrowing enums behind references (`Anneal.AutoV2.EnumRef`)

`if let Some(ref x) = self.field` reads the discriminant of `self.field`
(`absTag`), and then borrows a field of the payload (`isPayloadRef`). The borrow
is valid only for the variant that the enum holds, so the checker allows it only
after a branch on the discriminant, which `AV.tag` records.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Position of the leaf `p` in `ls`, counted from `j`. -/
@[expose] noncomputable def leafIndex (p : Nat × Leaf) : Nat →
    List (Nat × Leaf) → Option Nat
  | _, [] => none
  | j, q :: ls => if leafBeq p q then some j else leafIndex p (j + 1) ls

/-- Leaf index, layout and variants of the enum that the fields `fs` of the
pointee `pt` lead to. -/
@[expose] noncomputable def enumAt (pt : MirTy) (fs : List ProjectionElem) :
    Option (Nat × AdtEnumLayout × List MirTy) :=
  match projectMemoryLayoutV2 pt fs with
  | .error _ => none
  | .ok (ty, d) =>
    match asAdtEnum ty, layoutOfTyV2 ty, pointeeLeaves pt with
    | some (l, vs), some lay, some (_, ls) =>
      if allFields fs && !fs.isEmpty && Nat.blt 0 lay.size &&
          (underAlignedPlaceAlignV2 (.rawPtr .shared pt)
            (.deref :: fs)).isNone then
        match leafIndex (d, .other ty lay.size lay.alignLog2) 0 ls with
        | some j => some (j, l, vs)
        | none => none
      else none
    | _, _, _ => none

/-- What `enumAt` finds: an enum at displacement `d` with layout `lay`, which is
leaf `j` of `ls`. -/
structure EnumAt (pt : MirTy) (fs : List ProjectionElem) (j d : Nat)
    (l : AdtEnumLayout) (vs : List MirTy) (lay lay' : LayoutData)
    (ls : List (Nat × Leaf)) : Prop where
  fields : allFields fs = true
  nonempty : fs.isEmpty = false
  place : projectMemoryLayoutV2 pt fs = .ok (.adtEnum l vs, d)
  layout : layoutOfTyV2 (.adtEnum l vs) = some lay
  leaves : pointeeLeaves pt = some (lay', ls)
  leaf : Trusted.MirSemantics.getElem? ls j =
    some (d, Leaf.other (.adtEnum l vs) lay.size lay.alignLog2)
  pos : 0 < lay.size
  align : underAlignedPlaceAlignV2 (.rawPtr .shared pt) (.deref :: fs) = none

theorem leafIndex_spec {p : Nat × Leaf} : ∀ {ls : List (Nat × Leaf)}
    {i j : Nat}, leafIndex p i ls = some j →
      ∃ k, j = i + k ∧ Trusted.MirSemantics.getElem? ls k = some p
  | [], _, _, h => by injection h
  | q :: ls, i, j, h => by
    unfold leafIndex at h
    induction h1 : leafBeq p q with
    | true =>
      rw [h1] at h
      injection h with h
      subst h
      rw [leafBeq_eq h1]
      exact ⟨0, rfl, rfl⟩
    | false =>
      rw [h1] at h
      exact match leafIndex_spec (ls := ls) h with
      | ⟨k, hj, hk⟩ => by
        exact ⟨k + 1, by rw [hj, Nat.add_assoc, Nat.add_comm 1 k], hk⟩

theorem enumAt_inv {pt : MirTy} {fs : List ProjectionElem} {j : Nat}
    {l : AdtEnumLayout} {vs : List MirTy} (h : enumAt pt fs = some (j, l, vs)) :
    ∃ d lay lay' ls, EnumAt pt fs j d l vs lay lay' ls := by
  unfold enumAt at h
  induction h1 : projectMemoryLayoutV2 pt fs with
  | error k => rw [h1] at h; injection h
  | ok q =>
    exact match q, h1 with
    | (ty, d), h1 => by
      rw [h1] at h
      dsimp only at h
      induction h2 : asAdtEnum ty with
      | none => rw [h2] at h; injection h
      | some r =>
        induction h3 : layoutOfTyV2 ty with
        | none => rw [h2, h3] at h; injection h
        | some lay =>
          induction h4 : pointeeLeaves pt with
          | none => rw [h2, h3, h4] at h; injection h
          | some z =>
            exact match r, h2, z, h4 with
            | (l', vs'), h2, (lay', ls), h4 => by
              rw [h2, h3, h4] at h
              dsimp only at h
              induction h5 : (allFields fs && !fs.isEmpty && Nat.blt 0 lay.size &&
                  (underAlignedPlaceAlignV2 (.rawPtr .shared pt)
                    (.deref :: fs)).isNone) with
              | false => rw [h5] at h; injection h
              | true =>
                rw [h5] at h
                induction h8 : leafIndex (d, .other ty lay.size lay.alignLog2) 0
                    ls with
                | none => rw [h8] at h; injection h
                | some j' =>
                  rw [h8] at h
                  injection h with h
                  injection h with e1 h
                  injection h with e2 e3
                  subst e1
                  subst e2
                  subst e3
                  have hT := asAdtEnum_eq h2
                  subst hT
                  have h6 := bool_and_left h5
                  have h7 := bool_and_left h6
                  exact match leafIndex_spec h8 with
                  | ⟨k, hj, hk⟩ => by
                    rw [Nat.zero_add] at hj
                    subst hj
                    exact ⟨d, lay, lay', ls, bool_and_left h7,
                      bool_not_true_eq_false (bool_and_right h7), h1, h3, h4,
                      hk, (nat_blt_iff _ _).mp (bool_and_right h6),
                      eq_none_of_isNone (bool_and_right h5)⟩

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- A leaf that the checker does not take apart loads as its value. -/
theorem PointsTo.loadLeaf {mu : Bool} {pt ty : MirTy} {aid : AllocId}
    {off d : Nat} {a : Allocation} {lay lay' : LayoutData}
    {lv : List (Nat × Leaf)} (h : PointsTo m W mu pt aid off)
    (ha : look m aid = some a) (hp : pointeeLeaves pt = some (lay', lv))
    (hLay : layoutOfTyV2 ty = some lay)
    (hm : (d, Leaf.other ty lay.size lay.alignLog2) ∈ lv) :
    loadIndirectV2 m ty ⟨aid, off + d⟩ =
        decodeValV2 profileV2TargetEndian ty
          (((a.bytes.drop off).drop d).take lay.size) ∧
      off + d + lay.size ≤ a.bytes.length := by
  exact match h, pointeeLeaves_inv hp with
  | ⟨a', _, _, _, hp0, ha', hLive, _, hA, hEnd, _⟩, ⟨_, _, _, hFit, _⟩ => by
    rw [ha] at ha'
    injection ha' with ha'
    subst ha'
    rw [hp] at hp0
    injection hp0 with hp0
    injection hp0 with h1 _
    subst h1
    have hf := hFit _ hm
    have hf1 := bool_and_left hf
    have hB : off + d + lay.size ≤ a.bytes.length := by
      rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add_left
        ((nat_ble_iff _ _).mp (bool_and_left hf1)) off) hEnd
    have hAl : isAligned a (off + d) lay.alignLog2 = true :=
      isAligned_add hA ((nat_ble_iff _ _).mp (bool_and_right hf1))
        (bool_and_right hf)
    refine ⟨?_, hB⟩
    unfold loadIndirectV2
    rw [hLay]
    dsimp only
    rw [readBytes_ok ha hLive hAl hB, drop_drop]

/-- An enum behind a valid reference loads as a value of the variant that the
snapshot has. -/
theorem Tagged.load (h : FrameOk W B tys st ls m) {mu : Mutability}
    {pt : MirTy} {fs : List ProjectionElem} {j d i : Nat} {l : AdtEnumLayout}
    {vs : List MirTy} {lay lay' : LayoutData} {lv : List (Nat × Leaf)}
    {aid : AllocId} {o : UInt64} {w : IntWidth}
    (hT : Tagged B j i (.ref mu pt) (.ptr ⟨some aid, o, w⟩))
    (hV : ValOk B W (.ref mu pt) (.ptr ⟨some aid, o, w⟩))
    (hE : EnumAt pt fs j d l vs lay lay' lv) :
    ∃ a x, look m aid = some a ∧ PointsTo m W (Mutability.beq mu .mut) pt aid
        o.toNat ∧
      decodeValV2 profileV2TargetEndian (.adtEnum l vs)
        (((a.bytes.drop o.toNat).drop d).take lay.size) =
          .ok (some (.adtVal i x)) ∧
      loadIndirectV2 m (.adtEnum l vs) ⟨aid, o.toNat + d⟩ =
        .ok (some (.adtVal i x)) ∧
      o.toNat + d < Nat.pow 2 64 := by
  exact match (hV.ext h.ext).refOk with
  | ⟨_, aid', hq, hP⟩ => by
    injection hq with hq
    subst hq
    exact match hP.alloc with
    | ⟨a, _, _, _, ha, _⟩ => by
      exact match (hT.ext h.ext hV).decode rfl ha hE.leaves hE.leaf with
      | ⟨x, hd⟩ => by
        exact match hP.loadLeaf ha hE.leaves hE.layout
            (mem_of_getElem? hE.leaf) with
        | ⟨hLoad, hB⟩ => by
          exact ⟨a, x, ha, hP, hd, hLoad.trans hd, Nat.lt_of_le_of_lt
            (Nat.le_trans (Nat.le_add_right _ _) hB)
            (Nat.lt_trans (h.wf aid a ha).2 (by decide))⟩

/-- Reading an enum behind a valid reference. -/
theorem enumAt_read (h : FrameOk W B tys st ls m) {k : LocalId}
    {mu : Mutability} {pt : MirTy} {fs : List ProjectionElem} {j : Nat}
    {l : AdtEnumLayout} {vs : List MirTy} {v : Val}
    (hty : Trusted.MirSemantics.getElem? tys k = some (.ref mu pt))
    (hl : Trusted.MirSemantics.getElem? ls k = some (.immediate (some v)))
    (hV : ValOk B W (.ref mu pt) v) (he : enumAt pt fs = some (j, l, vs)) :
    ∃ i x, readPlaceV2 tys ls m false ⟨k, .deref :: fs⟩ =
        .ok (.adtEnum l vs, some (.adtVal i x), ls, m) ∧
      Tagged B j i (.ref mu pt) v ∧ i < vs.length := by
  exact match enumAt_inv he with
  | ⟨d, lay, lay', lv, hE⟩ => by
    induction hV.ref_inv with
    | inl hS =>
      exact match hS with
      | ⟨_, _, _, _, hpt, _, _⟩ => by
        subst hpt
        exact nomatch pointeeLeaves_shape hE.leaves
    | inr hP =>
      exact match hP with
      | ⟨⟨_, o, _⟩, aid, hv, hw, hq, hPt⟩ => by
        dsimp only at hw hq hPt
        subst hv
        subst hw
        subst hq
        exact match hPt with
        | ⟨a, _, _, _, hp0, ha, _, _, _, _, hLeaf, _⟩ => by
          have hp1 := hE.leaves
          rw [hp1] at hp0
          injection hp0 with hp0
          injection hp0 with _ h2
          subst h2
          exact match hLeaf _ (mem_of_getElem? hE.leaf) with
          | ⟨_, v, hv⟩ => by
            exact match decode_enum_inv hv with
            | ⟨i, x, t, hvx, ht, _⟩ => by
              subst hvx
              have hT : Tagged B j i (.ref mu pt)
                  (.ptr ⟨some aid, o, .isize⟩) :=
                ⟨mu, pt, _, aid, a, lay', lv, d, l, vs, _, _, x, rfl, rfl, rfl,
                  ha, hE.leaves, hE.leaf, hv⟩
              exact match hT.load h hV hE with
              | ⟨_, x', _, hNow, _, hLoad, hLt⟩ => by
                refine ⟨i, x', ?_, hT, lt_of_getElem? ht⟩
                cases fs with
                | nil => exact nomatch hE.nonempty
                | cons p ps =>
                  rw [readPlace_derefProj hty hl
                    (resolve_allFields _ hE.fields)]
                  exact read_derefProj hNow hE.place hE.layout hE.align hLt
                    hLoad

/-! ## Discriminants -/

end

/-- Whether `ds` are `i, i + 1, …`. -/
@[expose] noncomputable def countsFrom : Nat → List Nat → Bool
  | _, [] => true
  | i, d :: ds => Nat.beq d i && countsFrom (i + 1) ds

theorem countsFrom_spec : ∀ {ds : List Nat} {i k : Nat},
    countsFrom i ds = true → k < ds.length →
      Trusted.MirSemantics.getElem? ds k = some (i + k)
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | d :: ds, i, 0, h, _ => congrArg some (nat_eq_of_beq (bool_and_left h))
  | d :: ds, i, k + 1, h, hk => by
    have := countsFrom_spec (ds := ds) (bool_and_right h)
      (Nat.lt_of_succ_lt_succ hk)
    rw [Nat.add_assoc, Nat.add_comm 1 k] at this
    exact this

/-- Description of the discriminant of the enum `(*k).fs`, where local `k` has
type `ty` and slot `s`. -/
@[expose] noncomputable def absTag (k : LocalId) (ty : MirTy) (s : AS)
    (fs : List ProjectionElem) (dstTy : MirTy) : Option AV :=
  match s, asRef ty with
  | .val .any, some (_, pt) =>
    match enumAt pt fs with
    | some (j, l, vs) =>
      if countsFrom 0 l.discriminants &&
          Nat.beq l.discriminants.length vs.length &&
          Nat.ble vs.length 256 && MirTy.beq dstTy (.int .isize true) &&
          MirTy.beq dstTy (.int l.discrWidth l.discrSigned) then
        some (.discrAt k j vs.length)
      else none
    | none => none
  | _, _ => none

/-- Whether `place` is an enum behind a valid reference. -/
@[expose] noncomputable def isEnumPlace (tys : List MirTy) (st : List AS)
    (place : Place) : Bool :=
  match place.projection, Trusted.MirSemantics.getElem? tys place.localId,
      Trusted.MirSemantics.getElem? st place.localId with
  | .deref :: fs, some ty, some (.val .any) =>
    match asRef ty with
    | some (_, pt) => (enumAt pt fs).isSome
    | none => false
  | _, _, _ => false

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

/-- `absTag` is sound. -/
theorem absTag_ok (h : FrameOk W B tys st ls m) {k : LocalId} {ty : MirTy}
    {s : AS} {fs : List ProjectionElem} {dstTy : MirTy} {a : AV}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hst : Trusted.MirSemantics.getElem? st k = some s)
    (ha : absTag k ty s fs dstTy = some a) (vt : List VTableDesc) :
    ∃ v, evalRvalueV2 tys ls m dstTy (.discriminant ⟨k, .deref :: fs⟩) vt =
        .ok (v, ls, m) ∧ AVOk W B tys ls dstTy a v := by
  unfold absTag at ha
  induction s with
  | val b =>
    induction b with
    | any =>
      induction h1 : asRef ty with
      | none => rw [h1] at ha; injection ha
      | some r =>
        exact match r, h1 with
        | (mu, pt), h1 => by
          rw [h1] at ha
          dsimp only at ha
          have h2 := asRef_eq h1
          subst h2
          induction h3 : enumAt pt fs with
          | none => rw [h3] at ha; injection ha
          | some q =>
            exact match q, h3 with
            | (j, l, vs), h3 => by
              rw [h3] at ha
              dsimp only at ha
              induction h4 : (countsFrom 0 l.discriminants &&
                  Nat.beq l.discriminants.length vs.length &&
                  Nat.ble vs.length 256 && MirTy.beq dstTy (.int .isize true) &&
                  MirTy.beq dstTy (.int l.discrWidth l.discrSigned)) with
              | false => rw [h4] at ha; injection ha
              | true =>
                rw [h4] at ha
                injection ha with ha
                subst ha
                have hEq := bool_and_right h4
                have h5 := bool_and_left h4
                have h6 := bool_and_left h5
                have h7 := bool_and_left h6
                have hD := mirTy_beq_sound _ _ (bool_and_right h5)
                have hD2 := mirTy_beq_sound _ _ hEq
                have hLen := nat_eq_of_beq (bool_and_right h7)
                have hMax := (nat_ble_iff _ _).mp (bool_and_right h6)
                rw [hD] at hD2
                injection hD2 with hw hs
                exact match h.slot hty hst with
                | ⟨sl, hl, v, hv, hAV⟩ => by
                  subst hv
                  exact match enumAt_read h hty hl hAV h3 with
                  | ⟨i, x, hR, hT, hi⟩ => by
                    have hi2 := Nat.lt_of_lt_of_le hi hMax
                    have hGet := countsFrom_spec (bool_and_left h7)
                      (hLen ▸ hi)
                    rw [Nat.zero_add] at hGet
                    refine ⟨.scalar ⟨.isize, true, BitVec.ofNat 128 i⟩, ?_, hD,
                      _, v, i, hty, hl, hAV, hT, hi, hi2, rfl⟩
                    unfold evalRvalueV2
                    dsimp only
                    rw [hR]
                    change evalAdtDiscriminantOfVal l dstTy
                      (some (.adtVal i x)) ls m = _
                    unfold evalAdtDiscriminantOfVal
                    rw [hEq]
                    dsimp only
                    rw [hGet, ← hw, ← hs]
                    dsimp only
                    rw [truncateBits_ofNat_of_lt .isize
                      (Nat.lt_of_lt_of_le hi2 (by decide))]
                    rfl
    | _ => injection ha
  | _ => injection ha

/-- Mentioning an enum behind a valid reference has no effect. -/
theorem isEnumPlace_ok (h : FrameOk W B tys st ls m) {place : Place}
    (ha : isEnumPlace tys st place = true) :
    ∃ ty v, readPlaceV2 tys ls m false place = .ok (ty, v, ls, m) ∧
      placeMentionZstDerefV2 place ty = false := by
  exact match place, ha with
  | ⟨k, []⟩, ha => nomatch ha
  | ⟨k, .deref :: fs⟩, ha => by
    unfold isEnumPlace at ha
    dsimp only at ha
    induction hty : Trusted.MirSemantics.getElem? tys k with
    | none => rw [hty] at ha; injection ha
    | some ty =>
      induction hst : Trusted.MirSemantics.getElem? st k with
      | none => rw [hty, hst] at ha; injection ha
      | some s =>
        rw [hty, hst] at ha
        induction s with
        | val b =>
          induction b with
          | any =>
            dsimp only at ha
            induction h1 : asRef ty with
            | none => rw [h1] at ha; injection ha
            | some r =>
              exact match r, h1 with
              | (mu, pt), h1 => by
                rw [h1] at ha
                dsimp only at ha
                have h2 := asRef_eq h1
                subst h2
                induction h3 : enumAt pt fs with
                | none => rw [h3] at ha; injection ha
                | some q =>
                  exact match q, h3, h.slot hty hst with
                  | (j, l, vs), h3, ⟨sl, hl, v, hv, hAV⟩ => by
                    subst hv
                    exact match enumAt_read h hty hl hAV h3, enumAt_inv h3 with
                    | ⟨i, x, hR, _⟩, ⟨_, _, _, _, hE⟩ => by
                      refine ⟨_, _, hR, ?_⟩
                      unfold placeMentionZstDerefV2
                      dsimp only
                      rw [hE.layout]
                      dsimp only
                      induction hz : Nat.beq _ 0 with
                      | false => rfl
                      | true =>
                        have := hE.pos
                        rw [nat_eq_of_beq hz] at this
                        exact absurd this (Nat.lt_irrefl 0)
          | _ => injection ha
        | _ => injection ha
  | ⟨k, .field _ _ :: _⟩, ha | ⟨k, .index _ :: _⟩, ha
  | ⟨k, .constantIndex _ _ _ :: _⟩, ha | ⟨k, .subslice _ _ _ :: _⟩, ha
  | ⟨k, .downcast _ :: _⟩, ha | ⟨k, .unsupported :: _⟩, ha => nomatch ha

end

/-! ## The payload -/

/-- Splits projections into fields, a variant, and a field of its payload. -/
@[expose] def splitPayload : List ProjectionElem →
    Option (List ProjectionElem × Nat × ProjectionElem)
  | [] => none
  | p :: ps =>
    match p with
    | .field j t =>
      match splitPayload ps with
      | some (fs, r) => some (.field j t :: fs, r)
      | none => none
    | .downcast i =>
      match ps with
      | [.field j t] => some ([], i, .field j t)
      | _ => none
    | .deref | .index _ | .constantIndex _ _ _ | .subslice _ _ _
    | .unsupported => none

/-- The offset of a place is not known without its memory. -/
@[expose] def isDynamic : Except FaultKind (MirTy × Nat) → Bool
  | .error _ => true
  | .ok _ => false

/-- Whether `&(*k).ps` is a valid reference of type `dstTy` to a field of a
payload, if local `k` is a reference of type `ty` to a `pt`, and leaf `j` of it
is an enum with variant `i`. -/
@[expose] noncomputable def isPayloadRef (dstTy ty pt : MirTy)
    (ps : List ProjectionElem) (j i : Nat) : Bool :=
  match splitPayload ps with
  | none => false
  | some (fs, i', p) =>
    match enumAt pt fs with
    | none => false
    | some (j', l, vs) =>
      match Trusted.MirSemantics.getElem? vs i with
      | none => false
      | some vt =>
        match projectMemoryLayoutV2 vt [p], pointeeLeaves vt,
            layoutOfTyV2 (.adtEnum l vs) with
        | .ok (t, o), some (lay', _), some lay =>
          Nat.beq j j' && Nat.beq i' i && MirTy.beq dstTy (.ref .shared t) &&
            Nat.beq lay'.size lay.size &&
            Nat.ble lay'.alignLog2 lay.alignLog2 && isPart vt o t &&
            !pathIsUnderAlignedV2 ty (.deref :: ps) &&
            (underAlignedPlaceAlignV2 pt fs).isNone &&
            isDynamic (projectMemoryLayoutV2 pt ps)
        | _, _, _ => false

theorem splitPayload_spec : ∀ {ps fs : List ProjectionElem} {i : Nat}
    {p : ProjectionElem}, splitPayload ps = some (fs, i, p) →
      ps = fs ++ [.downcast i, p] ∧ allFields fs = true ∧
        ∃ j t, p = .field j t
  | [], _, _, _, h => by injection h
  | .field j t :: ps, fs, i, p, h => by
    unfold splitPayload at h
    induction h1 : splitPayload ps with
    | none => rw [h1] at h; injection h
    | some r =>
      exact match r, h1 with
      | (fs', i', p'), h1 => by
        rw [h1] at h
        injection h with h
        injection h with h2 h3
        injection h3 with h3 h4
        subst h2
        subst h3
        subst h4
        have ih := splitPayload_spec h1
        exact ⟨congrArg (List.cons _) ih.1, ih.2.1, ih.2.2⟩
  | [.downcast i', .field j t], fs, i, p, h => by
    injection h with h
    injection h with h2 h3
    injection h3 with h3 h4
    subst h2
    subst h3
    subst h4
    exact ⟨rfl, rfl, j, t, rfl⟩
  | [.downcast _], _, _, _, h | .downcast _ :: .field _ _ :: _ :: _, _, _, _, h
  | .downcast _ :: .deref :: _, _, _, _, h
  | .downcast _ :: .index _ :: _, _, _, _, h
  | .downcast _ :: .constantIndex _ _ _ :: _, _, _, _, h
  | .downcast _ :: .subslice _ _ _ :: _, _, _, _, h
  | .downcast _ :: .downcast _ :: _, _, _, _, h
  | .downcast _ :: .unsupported :: _, _, _, _, h
  | .deref :: _, _, _, _, h | .index _ :: _, _, _, _, h
  | .constantIndex _ _ _ :: _, _, _, _, h | .subslice _ _ _ :: _, _, _, _, h
  | .unsupported :: _, _, _, _, h => by injection h

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem resolve_payload {i j : Nat} {t : MirTy} :
    ∀ fs : List ProjectionElem, allFields fs = true →
      resolveIndexProjsV2 tys ls m (fs ++ [.downcast i, .field j t]) =
        .ok (fs ++ [.downcast i, .field j t])
  | [], _ => rfl
  | .field k u :: fs, h => by
    change consResolvedProjV2 (.field k u)
      (resolveIndexProjsV2 tys ls m (fs ++ [.downcast i, .field j t])) = _
    rw [resolve_payload fs h]
    rfl
  | .deref :: _, h => by injection h
  | .constantIndex _ _ _ :: _, h => by injection h
  | .subslice _ _ _ :: _, h => by injection h
  | .downcast _ :: _, h => by injection h
  | .index _ :: _, h => by injection h
  | .unsupported :: _, h => by injection h

theorem project_fields {aid : AllocId} {base : Nat} {pt : MirTy}
    {rest : List ProjectionElem} : ∀ (fs pre : List ProjectionElem),
      allFields fs = true →
      projectMemoryPlaceAuxV2 m aid base none pt pre (fs ++ rest) =
        projectMemoryPlaceAuxV2 m aid base none pt (pre ++ fs) rest
  | [], pre, _ => by rw [List.append_nil]; rfl
  | .field j t :: fs, pre, h => by
    change projectMemoryPlaceAuxV2 m aid base none pt (pre ++ [.field j t])
      (fs ++ rest) = _
    rw [project_fields fs _ h, List.append_assoc]
    rfl
  | .deref :: _, _, h => by injection h
  | .constantIndex _ _ _ :: _, _, h => by injection h
  | .subslice _ _ _ :: _, _, h => by injection h
  | .downcast _ :: _, _, h => by injection h
  | .index _ :: _, _, h => by injection h
  | .unsupported :: _, _, h => by injection h

/-- One step of `projectMemoryPlaceAuxV2`, at a variant. -/
theorem project_downcast (aid : AllocId) (base vi fi : Nat) (ty fTy : MirTy)
    (pre : List ProjectionElem) :
    projectMemoryPlaceAuxV2 m aid base none ty pre
        [.downcast vi, .field fi fTy] =
      match projectMemoryLayoutV2 ty pre with
      | .error k => .error k
      | .ok (.option inner, off) =>
        if !Nat.beq vi 1 || !Nat.beq fi 0 then .error .unsupported else
        match optionPayloadOffsetV2 inner with
        | none => .error .unsupported
        | some someOff =>
          if !MirTy.beq inner fTy then .error .unsupported
          else
            match loadOptAlignV2 m (.option inner) ⟨aid, base + off⟩
                (downcastAlignAtV2 none ty pre) with
            | .error k => .error k
            | .ok (some (.optionVal (some _))) =>
              projectMemoryPlaceAuxV2 m aid (base + off + someOff)
                (match downcastAlignAtV2 none ty pre with
                | some midAlign =>
                  match layoutOfTyV2 inner with
                  | some innerLay =>
                    some (Nat.min (restrictAlignForOffsetV2 midAlign someOff)
                      innerLay.alignLog2)
                  | none => some midAlign
                | none => none) inner [] []
            | .ok (some (.optionVal none)) | .ok none => .error .undefined
            | .ok (some _) => .error .unsupported
      | .ok (eTy, off) =>
        match adtVariantPayloadV2 eTy vi with
        | none => .error .unsupported
        | some pTy =>
          match loadOptAlignV2 m eTy ⟨aid, base + off⟩
              (downcastAlignAtV2 none ty pre) with
          | .error k => .error k
          | .ok (some (.adtVal w _)) =>
            if !Nat.beq w vi then .error .undefined
            else
              projectMemoryPlaceAuxV2 m aid (base + off)
                (downcastAlignAtV2 none ty pre) pTy [.field fi fTy] []
          | .ok none => .error .undefined
          | .ok (some _) => .error .unsupported := rfl

/-- The address of a field of the payload that an enum in memory holds. -/
theorem project_variant {aid : AllocId} {base d i j o : Nat}
    {pt vt t leafTy : MirTy} {fs : List ProjectionElem} {l : AdtEnumLayout}
    {vs : List MirTy} {x : Val} (hF : allFields fs = true)
    (hPlace : projectMemoryLayoutV2 pt fs = .ok (.adtEnum l vs, d))
    (hAl : underAlignedPlaceAlignV2 pt fs = none)
    (hLoad : loadIndirectV2 m (.adtEnum l vs) ⟨aid, base + d⟩ =
      .ok (some (.adtVal i x)))
    (hvt : Trusted.MirSemantics.getElem? vs i = some vt)
    (hField : projectMemoryLayoutV2 vt [.field j t] = .ok (leafTy, o)) :
    projectMemoryPlaceV2 m aid base pt []
        (fs ++ [.downcast i, .field j t]) =
      .ok (leafTy, base + d + o) := by
  unfold projectMemoryPlaceV2
  rw [project_fields fs [] hF]
  rw [show ([] ++ fs) = fs from rfl, project_downcast, hPlace]
  dsimp only
  rw [show adtVariantPayloadV2 (.adtEnum l vs) i = some vt from hvt]
  dsimp only
  rw [show downcastAlignAtV2 none pt fs = none from hAl]
  change (match loadIndirectV2 m (.adtEnum l vs) ⟨aid, base + d⟩ with
    | .error k => Except.error k
    | .ok (some (.adtVal w _)) =>
      if !Nat.beq w i then Except.error FaultKind.undefined
      else match projectMemoryLayoutV2 vt [.field j t] with
        | .error k => Except.error k
        | .ok (leafTy, off) => Except.ok (leafTy, base + d + off)
    | .ok none => Except.error FaultKind.undefined
    | .ok (some _) => Except.error FaultKind.unsupported) = _
  rw [hLoad]
  dsimp only
  rw [nat_beq_refl, hField]
  rfl

theorem placeAddr_dynamic {mu : Mutability} {pt leafTy : MirTy} {k : LocalId}
    {aid : AllocId} {o : UInt64} {off : Nat} {rest : List ProjectionElem}
    (hty : Trusted.MirSemantics.getElem? tys k = some (.ref mu pt))
    (hl : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.ptr ⟨some aid, o, .isize⟩))))
    (hP : PointsTo m W (Mutability.beq mu .mut) pt aid o.toNat)
    (hDyn : isDynamic (projectMemoryLayoutV2 pt rest) = true)
    (hProj : projectMemoryPlaceV2 m aid o.toNat pt [] rest =
      .ok (leafTy, off)) :
    placeAddrV2 tys ls m true k (.deref :: rest) =
      .ok (leafTy, mu, ⟨some aid, UInt64.ofNat off, .isize⟩, ls, m) := by
  exact match hP.supported, hP.alloc with
  | ⟨_, _, hp⟩, ⟨a, lay, hLay, _, ha, hLive, _, hal, hb⟩ => by
    have hf : findAllocation aid m.allocations = some a := ha
    have hIB : isInBounds a o.toNat lay.size = true := nat_ble_true hb
    unfold placeAddrV2
    rw [hty, hl]
    dsimp only
    rw [isUnsized_of_leaves hp, hLay]
    induction hL : projectMemoryLayoutV2 pt rest with
    | ok q => rw [hL] at hDyn; injection hDyn
    | error k =>
      dsimp only
      rw [hProj]
      dsimp only
      rw [hf]
      dsimp only
      rw [hLive, hIB, hal]
      rfl

/-- `evalRefRvalueV2` on a place whose address is known. -/
theorem evalRef_place {vt : List VTableDesc} {rm sm : Mutability}
    {ty leafTy dstTy : MirTy} {k : LocalId} {p : ProjectionElem}
    {ps : List ProjectionElem} {q : PtrVal}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hRes : resolveIndexProjsV2 tys ls m (.deref :: p :: ps) =
      .ok (.deref :: p :: ps))
    (hSub : ∀ a b c, p ≠ .subslice a b c)
    (hUA : pathIsUnderAlignedV2 ty (.deref :: p :: ps) = false)
    (hDc : (Mutability.beq rm .mut &&
      projsDowncastMutUnsafeV2 ty (.deref :: p :: ps)) = false)
    (hAddr : placeAddrV2 tys ls m true k (.deref :: p :: ps) =
      .ok (leafTy, sm, q, ls, m))
    (hG : (Mutability.beq sm .shared && Mutability.beq rm .mut) = false)
    (hEqT : MirTy.beq dstTy (.ref rm leafTy) = true)
    (hR : refValidInMem m rm leafTy (.ptr q) = .ok ()) :
    evalRvalueV2 tys ls m dstTy (.ref rm ⟨k, .deref :: p :: ps⟩) vt =
      .ok (.ptr q, ls, m) := by
  have hBody : evalRvalueV2 tys ls m dstTy (.ref rm ⟨k, .deref :: p :: ps⟩)
      vt = (if pathIsUnderAlignedV2 ty (.deref :: p :: ps)
        then Except.error FaultKind.unsupported
      else if (Mutability.beq rm .mut &&
        projsDowncastMutUnsafeV2 ty (.deref :: p :: ps))
        then Except.error FaultKind.unsupported
      else match placeAddrV2 tys ls m true k (.deref :: p :: ps) with
        | .error k => Except.error k
        | .ok (leafTy, srcMut, ptr, locals1, mem1) =>
          if Mutability.beq srcMut .shared && Mutability.beq rm .mut then
            Except.error FaultKind.undefined
          else if !MirTy.beq dstTy (.ref rm leafTy) then
            Except.error FaultKind.unsupported
          else match refValidInMem mem1 rm leafTy (.ptr ptr) with
            | .error k => Except.error k
            | .ok () => Except.ok (Val.ptr ptr, locals1, mem1)) := by
    change evalRefRvalueV2 tys ls m dstTy rm ⟨k, .deref :: p :: ps⟩ vt = _
    unfold evalRefRvalueV2
    dsimp only
    rw [hRes]
    dsimp only
    rw [hty]
    induction p with
    | subslice a b c => exact absurd rfl (hSub a b c)
    | _ => rfl
  rw [hBody, hUA, hDc, hAddr]
  dsimp only
  rw [hG, hEqT, hR]
  rfl

/-- `isPayloadRef` is sound. -/
theorem isPayloadRef_ok (h : FrameOk W B tys st ls m) {vt : List VTableDesc}
    {k : LocalId} {sm : Mutability} {pt dstTy : MirTy}
    {ps : List ProjectionElem} {j i : Nat} {v : Val}
    (hty : Trusted.MirSemantics.getElem? tys k = some (.ref sm pt))
    (hl : Trusted.MirSemantics.getElem? ls k = some (.immediate (some v)))
    (hV : ValOk B W (.ref sm pt) v) (hT : Tagged B j i (.ref sm pt) v)
    (ha : isPayloadRef dstTy (.ref sm pt) pt ps j i = true) :
    ∃ v', evalRvalueV2 tys ls m dstTy (.ref .shared ⟨k, .deref :: ps⟩) vt =
        .ok (v', ls, m) ∧ ValOk B W dstTy v' := by
  unfold isPayloadRef at ha
  induction h1 : splitPayload ps with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (fs, i', p), h1 => by
      rw [h1] at ha
      dsimp only at ha
      induction h2 : enumAt pt fs with
      | none => rw [h2] at ha; injection ha
      | some r =>
        exact match r, h2 with
        | (j', l, vs), h2 => by
          rw [h2] at ha
          dsimp only at ha
          induction h3 : Trusted.MirSemantics.getElem? vs i with
          | none => rw [h3] at ha; injection ha
          | some vt' =>
            rw [h3] at ha
            dsimp only at ha
            induction h4 : projectMemoryLayoutV2 vt' [p] with
            | error e => rw [h4] at ha; injection ha
            | ok r =>
              induction h5 : pointeeLeaves vt' with
              | none => rw [h4, h5] at ha; injection ha
              | some r2 =>
                exact match r, h4, r2, h5, enumAt_inv h2,
                    splitPayload_spec h1 with
                | (t, o'), h4, (lay', ls'), h5, ⟨d, lay, _, _, hE⟩,
                    ⟨hps, hF, jf, tf, hp⟩ => by
                  rw [h4, h5, hE.layout] at ha
                  dsimp only at ha
                  subst hp
                  have g1 := bool_and_left ha
                  have g2 := bool_and_left g1
                  have g3 := bool_and_left g2
                  have g4 := bool_and_left g3
                  have g5 := bool_and_left g4
                  have g6 := bool_and_left g5
                  have g7 := bool_and_left g6
                  have ej := nat_eq_of_beq (bool_and_left g7)
                  have ei := nat_eq_of_beq (bool_and_right g7)
                  subst ej
                  subst ei
                  have hEqT := bool_and_right g6
                  have hD := mirTy_beq_sound _ _ hEqT
                  have hN := nat_eq_of_beq (bool_and_right g5)
                  have hAl := (nat_ble_iff _ _).mp (bool_and_right g4)
                  have hPart := bool_and_right g3
                  have hUA := bool_not_true_eq_false (bool_and_right g2)
                  have hUP := eq_none_of_isNone (bool_and_right g1)
                  have hDyn := bool_and_right ha
                  subst hD
                  exact match hV.ref_inv with
                  | .inl ⟨_, _, _, _, hpt, _, _⟩ => by
                    subst hpt
                    exact nomatch pointeeLeaves_shape hE.leaves
                  | .inr ⟨⟨_, o, _⟩, aid, hv, hw, hq, hP⟩ => by
                    dsimp only at hw hq hP
                    subst hv
                    subst hw
                    subst hq
                    exact match hP.alloc, hT.load h hV hE with
                    | ⟨aB, _, _, _, haB, _⟩, ⟨_, x, _, hNow, _, hLoad, _⟩ => by
                      exact match hT.decode rfl haB hE.leaves hE.leaf with
                      | ⟨xB, hdB⟩ => by
                        have hFld := (hP.variant haB hE.leaves
                          (mem_of_getElem? hE.leaf) hdB h3 h5 hN hAl).part hPart
                        have hNat := toNat_uint64_ofNat_lt
                          ((hFld.ext h.ext).toNat_lt h.wf)
                        have hNew : ValOk B W (.ref .shared t) (.ptr
                            ⟨some aid, UInt64.ofNat (o.toNat + d + o'),
                              .isize⟩) := by
                          refine .ref ⟨rfl, aid, rfl, ?_⟩
                          rw [hNat]
                          exact hFld
                        have hProj := project_variant (aid := aid) hF hE.place
                          hUP hLoad h3 h4
                        rw [← hps] at hProj
                        have hAddr := placeAddr_dynamic hty hl hNow hDyn hProj
                        have hRes : resolveIndexProjsV2 tys ls m
                            (.deref :: ps) = .ok (.deref :: ps) := by
                          change consResolvedProjV2 .deref
                            (resolveIndexProjsV2 tys ls m ps) = _
                          rw [hps, resolve_payload fs hF]
                          rfl
                        refine ⟨_, ?_, hNew⟩
                        cases fs with
                        | nil => exact nomatch hE.nonempty
                        | cons p' fs' =>
                          induction p' with
                          | field _ _ =>
                            subst hps
                            exact evalRef_place hty hRes
                              (fun _ _ _ h => nomatch h) hUA rfl hAddr
                              (by induction sm <;> rfl) hEqT
                              (hNew.ext h.ext).ref_refValid
                          | _ => exact nomatch hF

end

end Anneal.AutoV2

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
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values

public section

/-!
# Enums behind references (`Anneal.AutoV2.Tagged`)

An enum in the memory of a caller is one leaf of the pointee (`Leaf.other`), and
the checker lets nothing change it. So it keeps its variant, and a test of its
discriminant says something about the reference (`Tagged`).

The payload of a variant is a struct that starts at the first byte of the enum.
It is as valid as the enum, so the body may borrow it (`PointsTo.variant`), but
only through a shared reference.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Layout and variants of an enum. -/
@[expose] def asAdtEnum : MirTy → Option (AdtEnumLayout × List MirTy)
  | .adtEnum l vs => some (l, vs)
  | _ => none

theorem asAdtEnum_eq {ty : MirTy} {l : AdtEnumLayout} {vs : List MirTy}
    (h : asAdtEnum ty = some (l, vs)) : ty = .adtEnum l vs := by
  cases ty with
  | adtEnum l' vs' =>
    injection h with h; injection h with h1 h2; subst h1 h2; rfl
  | _ => injection h

/-- The value `v` of type `ty` is a reference, and leaf `j` of its pointee is an
enum with variant `i`. -/
@[expose] def Tagged (m : MemoryState) (j i : Nat) (ty : MirTy) (v : Val) :
    Prop :=
  ∃ mu pt p aid a lay ls d l vs n al x, ty = .ref mu pt ∧ v = .ptr p ∧
    p.allocId = some aid ∧ look m aid = some a ∧
    pointeeLeaves pt = some (lay, ls) ∧
    Trusted.MirSemantics.getElem? ls j =
      some (d, Leaf.other (.adtEnum l vs) n al) ∧
    decodeValV2 profileV2TargetEndian (.adtEnum l vs)
      (((a.bytes.drop p.offsetBytes.toNat).drop d).take n) =
        .ok (some (.adtVal i x))

/-- What `Tagged` says about a known pointee. -/
theorem Tagged.decode {m : MemoryState} {j i d n al : Nat} {mu : Mutability}
    {pt : MirTy} {p : PtrVal} {aid : AllocId} {a : Allocation}
    {lay : LayoutData} {ls : List (Nat × Leaf)} {l : AdtEnumLayout}
    {vs : List MirTy} (h : Tagged m j i (.ref mu pt) (.ptr p))
    (hp : p.allocId = some aid) (ha : look m aid = some a)
    (hls : pointeeLeaves pt = some (lay, ls))
    (hj : Trusted.MirSemantics.getElem? ls j =
      some (d, Leaf.other (.adtEnum l vs) n al)) :
    ∃ x, decodeValV2 profileV2TargetEndian (.adtEnum l vs)
      (((a.bytes.drop p.offsetBytes.toNat).drop d).take n) =
        .ok (some (.adtVal i x)) := by
  exact match h with
  | ⟨_, _, _, _, _, _, _, _, _, _, _, _, x, ht, hv, hp', ha', hls', hj',
      hd⟩ => by
    injection ht with _ ht
    injection hv with hv
    subst ht
    subst hv
    rw [hp] at hp'
    injection hp' with hp'
    subst hp'
    rw [ha] at ha'
    injection ha' with ha'
    subst ha'
    rw [hls] at hls'
    injection hls' with hls'
    injection hls' with _ hls'
    subst hls'
    rw [hj] at hj'
    injection hj' with hj'
    injection hj' with e1 hj'
    injection hj' with e2 e3 e4
    injection e2 with e5 e6
    subst e1
    subst e3
    subst e4
    subst e5
    subst e6
    exact ⟨x, hd⟩

/-- The enum keeps its variant while memory evolves. -/
theorem Tagged.ext {W : WriteSet} {B m : MemoryState} {j i : Nat} {ty : MirTy}
    {v : Val} (h : Tagged B j i ty v) (hExt : MemExt W B m)
    (hV : ValOk B W ty v) : Tagged m j i ty v := by
  exact match h with
  | ⟨mu, pt, p, aid, a, lay, ls, d, l, vs, n, al, x, ht, hv, hp, ha, hls, hj,
      hd⟩ => by
    subst ht
    subst hv
    exact match hV.refOk with
    | ⟨_, aid', hp', a', lay', ls', _, hls', ha', _, _, _, _, _, _, hAcc⟩ => by
      rw [hp] at hp'
      injection hp' with hp'
      subst hp'
      rw [ha] at ha'
      injection ha' with ha'
      subst ha'
      rw [hls] at hls'
      injection hls' with hls'
      injection hls' with _ hls'
      subst hls'
      exact match hExt.keep aid a ha with
      | ⟨b, hb, hab⟩ => by
        refine ⟨mu, pt, p, aid, b, lay, ls, d, l, vs, n, al, x, rfl, rfl, hp,
          hb, hls, hj, ?_⟩
        rw [hab.window _ d n (hAcc _ (mem_of_getElem? hj)).1]
        exact hd

/-! ## Decoding -/

theorem decodeNth_inv {bs : List AllocByte} {x : Val} :
    ∀ {i : Nat} {vs : List MirTy},
      decodeValNthV2 profileV2TargetEndian bs i vs = .ok (some x) →
      ∃ t, Trusted.MirSemantics.getElem? vs i = some t ∧
        decodeValV2 profileV2TargetEndian t bs = .ok (some x)
  | i, [], h => by cases i <;> injection h
  | 0, t :: _, h => by
    unfold decodeValNthV2 at h
    cases hi : isInhabitedV2Ty t with
    | false => rw [hi] at h; injection h with h; injection h
    | true => rw [hi] at h; exact ⟨t, rfl, h⟩
  | i + 1, _ :: ts, h => by
    unfold decodeValNthV2 at h
    exact decodeNth_inv (vs := ts) (i := i) h

theorem decode_enum_eq (l : AdtEnumLayout) (vs : List MirTy)
    (bs : List AllocByte) :
    decodeValV2 profileV2TargetEndian (.adtEnum l vs) bs =
      match layoutOfTyV2 (.adtEnum l vs) with
      | none => .error .unsupported
      | some lay =>
        if !Nat.beq bs.length lay.size then .error .unsupported
        else match adtDecodeVariantV2 profileV2TargetEndian l bs with
          | .error k => .error k
          | .ok none => .ok none
          | .ok (some i) =>
            match decodeValNthV2 profileV2TargetEndian bs i vs with
            | .error k => .error k
            | .ok none => .ok none
            | .ok (some p) => .ok (some (.adtVal i p)) := rfl

/-- A window that decodes at an enum decodes at the payload of its variant. -/
theorem decode_enum_inv {l : AdtEnumLayout} {vs : List MirTy}
    {bs : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.adtEnum l vs) bs =
      .ok (some v)) :
    ∃ i x t, v = .adtVal i x ∧ Trusted.MirSemantics.getElem? vs i = some t ∧
      decodeValV2 profileV2TargetEndian t bs = .ok (some x) := by
  rw [decode_enum_eq] at h
  cases h1 : layoutOfTyV2 (.adtEnum l vs) with
  | none => rw [h1] at h; injection h
  | some lay =>
    rw [h1] at h
    dsimp only at h
    cases h2 : Nat.beq bs.length lay.size with
    | false => rw [h2] at h; injection h
    | true =>
      rw [h2] at h
      cases h3 : adtDecodeVariantV2 profileV2TargetEndian l bs with
      | error k => rw [h3] at h; injection h
      | ok o =>
        rw [h3] at h
        cases o with
        | none => injection h with h; injection h
        | some i =>
          dsimp only at h
          cases h4 : decodeValNthV2 profileV2TargetEndian bs i vs with
          | error k => rw [h4] at h; injection h
          | ok o =>
            rw [h4] at h
            cases o with
            | none => injection h with h; injection h
            | some x =>
              injection h with h
              injection h with h
              subst h
              exact match decodeNth_inv h4 with
              | ⟨t, ht, hd⟩ => by exact ⟨i, x, t, rfl, ht, hd⟩

/-- `decode_enum_inv` for a known variant. -/
theorem decode_payload {l : AdtEnumLayout} {vs : List MirTy}
    {bs : List AllocByte} {i : Nat} {x : Val} {t : MirTy}
    (h : decodeValV2 profileV2TargetEndian (.adtEnum l vs) bs =
      .ok (some (.adtVal i x)))
    (ht : Trusted.MirSemantics.getElem? vs i = some t) :
    decodeValV2 profileV2TargetEndian t bs = .ok (some x) :=
  match decode_enum_inv h with
  | ⟨_, _, _, hv, ht', hd⟩ => by
    injection hv with h1 h2
    subst h1
    subst h2
    rw [ht] at ht'
    injection ht' with ht'
    subst ht'
    exact hd

theorem walkNth_eq {m : MemoryState} {mu : Bool}
    {hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {self : Option (Nat × MirTy)} {vis : List AllocId} {x : Val} :
    ∀ {i : Nat} {vs : List MirTy} {t : MirTy},
      Trusted.MirSemantics.getElem? vs i = some t →
      recOwnedWalkNthV2 m mu hr self vis x i vs =
        recOwnedWalkV2 m mu hr self vis t x
  | i, [], _, h => by cases i <;> injection h
  | 0, _ :: _, _, h => by injection h with h; subst h; rfl
  | i + 1, _ :: ts, _, h => walkNth_eq (vs := ts) (i := i) h

/-- An enum owns what its payload owns. -/
theorem ownWalk_enum {m : MemoryState} {mu : Bool} {l : AdtEnumLayout}
    {vs : List MirTy} {i : Nat} {t : MirTy}
    (h : Trusted.MirSemantics.getElem? vs i = some t) (x : Val)
    (vis : List AllocId) :
    ownWalk m mu (.adtEnum l vs) (.adtVal i x) vis = ownWalk m mu t x vis :=
  walkNth_eq h

/-! ## The payload of a variant -/

section
variable {m : MemoryState} {W : WriteSet} {mu : Bool} {pt : MirTy}
  {aid : AllocId} {off d n al i : Nat} {a : Allocation} {lay : LayoutData}
  {ls : List (Nat × Leaf)} {l : AdtEnumLayout} {vs : List MirTy}

/-- The payload of the variant that an enum in a valid pointee holds. -/
theorem PointsTo.variant {x : Val} {t : MirTy} {lay' : LayoutData}
    {ls' : List (Nat × Leaf)} (h : PointsTo m W mu pt aid off)
    (ha : look m aid = some a) (hp : pointeeLeaves pt = some (lay, ls))
    (hm : (d, Leaf.other (.adtEnum l vs) n al) ∈ ls)
    (hv : decodeValV2 profileV2TargetEndian (.adtEnum l vs)
      (((a.bytes.drop off).drop d).take n) = .ok (some (.adtVal i x)))
    (ht : Trusted.MirSemantics.getElem? vs i = some t)
    (hp' : pointeeLeaves t = some (lay', ls')) (hn : lay'.size = n)
    (hal : lay'.alignLog2 ≤ al) : PointsTo m W false t aid (off + d) := by
  subst hn
  exact match h, pointeeLeaves_inv hp, pointeeLeaves_inv hp' with
  | ⟨a', _, _, _, hp0, ha', hLive, _, hA, hEnd, hLeaf, hWalk, hAcc⟩,
      ⟨_, _, _, hFit, _, _⟩, ⟨hLay', hLs', _, hFit', _, _⟩ => by
    rw [ha] at ha'
    injection ha' with ha'
    subst ha'
    rw [hp] at hp0
    injection hp0 with hp0
    injection hp0 with h1 h2
    subst h1
    subst h2
    have hB : d + lay'.size ≤ (a.bytes.drop off).length := (hLeaf _ hm).1
    have hNo : ∀ i, i < lay'.size → ¬ W aid (off + d + i) := (hAcc _ hm).1
    have hf := hFit _ hm
    have hf1 := bool_and_left hf
    have hd : alignedTo d lay'.alignLog2 = true :=
      alignedTo_mono hal (bool_and_right hf)
    have hle : lay'.alignLog2 ≤ lay.alignLog2 :=
      Nat.le_trans hal ((nat_ble_iff _ _).mp (bool_and_right hf1))
    have hIn : 0 + lay'.size ≤ ((a.bytes.drop off).drop d).length := by
      rw [Nat.zero_add, length_drop]
      exact le_sub_of_add_le hB
    have hLv := decode_leaves m false ((a.bytes.drop off).drop d) t 0 ls' lay'
      x hLs' hLay' hIn (decode_payload hv ht)
    have hFro : Frozen m W mu (.adtEnum l vs)
      (((a.bytes.drop off).drop d).take lay'.size) := (hAcc _ hm).2
    exact match bufWalk_value (vis0 := [aid]) hWalk hm (fun _ h => h),
        hFro with
    | ⟨v, r, hv1, hw, _⟩, ⟨v2, r2, hv2, hw2, hW2⟩ => by
      rw [hv] at hv1 hv2
      injection hv1 with hv1
      injection hv1 with hv1
      injection hv2 with hv2
      injection hv2 with hv2
      subst hv1
      subst hv2
      rw [ownWalk_enum ht] at hw hw2
      exact match (ownWalk_follows (S := fun _ => True) (m := m) (m' := m)
            (mu := mu) (mu' := false) (fun _ _ _ h => h) (fun h => nomatch h)
            (Nat.le_refl _) t x (.inl rfl)).run hw (fun _ h => h)
            (fun _ _ => .inr True.intro),
          ownWalk_same hw (vis0 := []) (fun _ h => nomatch h) with
      | ⟨r3, hw3, hR3⟩, ⟨r4, hw4, hR4⟩ => by
        rw [hw2] at hw4
        injection hw4 with hw4
        subst hw4
        have hw3' := (hLv.2 [aid]).symm.trans hw3
        have hNew : ∀ b, b ∈ r3 → ¬ b ∈ [aid] → ∀ i, ¬ W b i :=
          fun b hb hc => hW2 b ((hR4.all b (hR3.sub b hb)).resolve_left hc)
        have hPos : ∀ (q : Nat × Leaf), q ∈ ls' → ∀ j, j < q.2.size →
            ¬ W aid (off + d + q.1 + j) := fun q hq j hj => by
          rw [Nat.add_assoc]
          exact hNo _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
            ((nat_ble_iff _ _).mp (bool_and_left (bool_and_left
              (hFit' q hq)))))
        rw [drop_drop] at hLv hw3'
        refine ⟨a, lay', ls', r3, hp', ha, hLive, fun h => (nomatch h),
          isAligned_add hA hle hd, ?_, hLv.1, hw3', fun q hq => ?_⟩
        · rw [Nat.add_assoc]
          exact Nat.le_trans (Nat.add_le_add_left ((nat_ble_iff _ _).mp
            (bool_and_left hf1)) off) hEnd
        · exact match q, hq with
          | (e, .ints _ _), _ => fun h => nomatch h
          | (e, .vec _ _), hq => ⟨hPos _ hq, fun h => nomatch h⟩
          | (e, .other ty' n' al'), hq =>
            ⟨hPos _ hq, match bufWalk_frozen hw3' hq with
              | ⟨v', r', h1, h2, h3⟩ =>
                ⟨v', r', h1, h2, fun b hb => hNew b (h3 b hb).2 (h3 b hb).1⟩⟩

end

end Anneal.AutoV2

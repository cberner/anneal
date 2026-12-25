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
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Cell
public import Anneal.AutoV2.EntryArgs

public section

/-!
# A `&mut` parameter that owns `Vec`s (`Anneal.AutoV2.OwnerArgs`)

A body with one parameter `&mut S`, where `S` contains `Vec`s, may write the
integer fields of `S` and the elements of buffers of integers, but neither the
handles of the `Vec`s nor a field that the checker does not take apart.
`ownerWrites` is that set of positions.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- No integer leaf overlaps the `sz` bytes at displacement `d`. -/
@[expose] noncomputable def apartFrom (d sz : Nat) :
    List (Nat × Leaf) → Bool
  | [] => true
  | (e, .ints n _) :: ls =>
    (Nat.ble (e + n) d || Nat.ble (d + sz) e) && apartFrom d sz ls
  | (_, .vec _ _) :: ls | (_, .other _ _ _) :: ls => apartFrom d sz ls

/-- No integer leaf of `all` overlaps another kind of leaf in `ls`. -/
@[expose] noncomputable def handlesApart (all : List (Nat × Leaf)) :
    List (Nat × Leaf) → Bool
  | [] => true
  | (_, .ints _ _) :: ls => handlesApart all ls
  | (d, .vec _ _) :: ls => apartFrom d 24 all && handlesApart all ls
  | (d, .other _ n _) :: ls => apartFrom d n all && handlesApart all ls

/-- A `&mut` to a pointee whose integer fields are apart from the others. -/
@[expose] noncomputable def isOwnerRef (ty : MirTy) : Bool :=
  match asRef ty with
  | some (.mut, pt) =>
    match pointeeLeaves pt with
    | some (_, ls) => handlesApart ls ls
    | none => false
  | _ => false

/-- One parameter is a `&mut` that owns `Vec`s, and the others neither are
`&mut` nor reach a `Vec`. -/
@[expose] noncomputable def oneOwner : List MirTy → Bool
  | [] => false
  | ty :: tys =>
    (isOwnerRef ty && tys.all (paramOk false false)) ||
      (paramOk false false ty && oneOwner tys)

/-- Positions that a frame may write through a `&mut` to leaves `ls` at `off`
in allocation `aid`, whose bytes from `off` on are `bs`. -/
@[expose] def ownerWrites (bs : List AllocByte) (aid : AllocId) (off : Nat)
    (ls : List (Nat × Leaf)) : WriteSet := fun b i =>
  (b = aid ∧ ∃ d n al j, (d, Leaf.ints n al) ∈ ls ∧ j < n ∧ i = off + d + j) ∨
    ∃ d w s bp cap len j, (d, Leaf.vec w s) ∈ ls ∧
      decodeVecHandleV2 .little ((bs.drop d).take 24) =
        some (.vec bp cap len) ∧ bp.allocId = some b ∧
      j < len.toNat * (intLayout w).size ∧ i = bp.offsetBytes.toNat + j

theorem apartFrom_mem {d sz : Nat} : ∀ {ls : List (Nat × Leaf)}
    {e n al : Nat}, apartFrom d sz ls = true → (e, Leaf.ints n al) ∈ ls →
      e + n ≤ d ∨ d + sz ≤ e
  | [], _, _, _, _, h => by cases h
  | (e', .ints n' al') :: ls, e, n, al, ha, h => by
    cases h with
    | head =>
      induction (bool_or_eq_true_iff _ _).mp (bool_and_left ha) with
      | inl h => exact .inl ((nat_ble_iff _ _).mp h)
      | inr h => exact .inr ((nat_ble_iff _ _).mp h)
    | tail _ h => exact apartFrom_mem (ls := ls) (bool_and_right ha) h
  | (_, .vec _ _) :: ls, e, n, al, ha, h
  | (_, .other _ _ _) :: ls, e, n, al, ha, h => by
    cases h with
    | tail _ h => exact apartFrom_mem (ls := ls) ha h

theorem handlesApart_mem {all : List (Nat × Leaf)} :
    ∀ {ls : List (Nat × Leaf)} {d : Nat} {l : Leaf},
      handlesApart all ls = true → (d, l) ∈ ls →
        (∀ n al, l ≠ .ints n al) → apartFrom d l.size all = true
  | [], _, _, _, h, _ => by cases h
  | (_, .ints n al) :: ls, d, l, ha, h, hne => by
    cases h with
    | head => exact absurd rfl (hne n al)
    | tail _ h => exact handlesApart_mem (ls := ls) ha h hne
  | (_, .vec _ _) :: ls, d, l, ha, h, hne
  | (_, .other _ _ _) :: ls, d, l, ha, h, hne => by
    cases h with
    | head => exact bool_and_left ha
    | tail _ h => exact handlesApart_mem (ls := ls) (bool_and_right ha) h hne

/-- A position inside a leaf that is apart from the integers is in none of
them. -/
theorem not_in_ints {ls : List (Nat × Leaf)} {off d sz i : Nat}
    (ha : apartFrom d sz ls = true) (hi : i < sz) :
    ¬ ∃ e n al j, (e, Leaf.ints n al) ∈ ls ∧ j < n ∧
      off + d + i = off + e + j := by
  intro h
  exact match h with
  | ⟨e, n, al, j, hm, hj, he⟩ => by
    rw [Nat.add_assoc, Nat.add_assoc] at he
    have he' : d + i = e + j := Nat.add_left_cancel he
    induction apartFrom_mem ha hm with
    | inl h1 =>
      have h2 : e + j < d + i :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj e)
          (Nat.le_trans h1 (Nat.le_add_right d i))
      rw [he'] at h2
      exact Nat.lt_irrefl _ h2
    | inr h1 =>
      have h2 : d + i < e + j :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi d)
          (Nat.le_trans h1 (Nat.le_add_right e j))
      rw [he'] at h2
      exact Nat.lt_irrefl _ h2

/-- What the ownership walk says about each `Vec`: its buffer is valid and was
not visited before. -/
theorem bufWalk_leaf {m : MemoryState} {mu : Bool} {bs : List AllocByte} :
    ∀ {ls : List (Nat × Leaf)} {vis r : List AllocId} {d : Nat} {w : IntWidth}
      {s : Bool}, bufWalk m mu bs vis ls = .ok r → (d, Leaf.vec w s) ∈ ls →
      ∃ bp cap len, decodeVecHandleV2 .little ((bs.drop d).take 24) =
          some (.vec bp cap len) ∧ BufOk m mu w bp cap.toNat len.toNat ∧
        ∀ b, bp.allocId = some b → ¬ b ∈ vis
  | [], _, _, _, _, _, _, h => by cases h
  | (_, .ints _ _) :: ls, vis, r, d, w, s, hw, h => by
    cases h with
    | tail _ h => exact bufWalk_leaf (ls := ls) hw h
  | (d', .other ty n al) :: ls, vis, r, d, w, s, hw, h => by
    cases h with
    | tail _ h =>
      rw [bufWalk_other] at hw
      cases hd : decodeValV2 profileV2TargetEndian ty
          ((bs.drop d').take n) with
      | error k => rw [hd] at hw; injection hw
      | ok o =>
        rw [hd] at hw
        cases o with
        | none => injection hw
        | some v =>
          dsimp only at hw
          cases he : ownWalk m mu ty v vis with
          | error k => rw [he] at hw; injection hw
          | ok vis' =>
            rw [he] at hw
            have hG := (ownWalk_follows (S := fun _ => True) (m := m)
              (m' := m) (mu := mu) (mu' := mu) (fun _ _ _ h => h) id
              (Nat.le_refl _) ty v (.inl rfl)).grows he
            exact match bufWalk_leaf (ls := ls) hw h with
            | ⟨bp, cap, len, h1, h2, h3⟩ => by
              exact ⟨bp, cap, len, h1, h2,
                fun b hb hm => h3 b hb (hG b hm)⟩
  | (d', .vec w' s') :: ls, vis, r, d, w, s, hw, h => by
    rw [bufWalk_vec] at hw
    cases hd : decodeVecHandleV2 .little ((bs.drop d').take 24) with
    | none => rw [hd] at hw; injection hw
    | some v =>
      exact match decodeVecHandle_inv hd with
      | ⟨bp, cap, len, hv, _, _⟩ => by
        subst hv
        rw [hd] at hw
        dsimp only at hw
        rw [recEnterBuf_int_eq] at hw
        cases he : enterVis vis bp with
        | none => rw [he] at hw; injection hw
        | some vis' =>
          rw [he] at hw
          dsimp only at hw
          cases ho : ownedHeapBufValidInMem m mu (.int w' s') bp cap len with
          | error k => rw [ho] at hw; injection hw
          | ok u =>
            rw [ho] at hw
            have hNew : ∀ b, bp.allocId = some b → ¬ b ∈ vis := by
              intro b hb
              unfold enterVis at he
              rw [hb] at he
              dsimp only at he
              cases hc : allocIdListContains b vis with
              | true => rw [hc] at he; injection he
              | false => exact not_mem_of_contains_false hc
            have hSub : ∀ b, b ∈ vis → b ∈ vis' := by
              intro b hb
              unfold enterVis at he
              cases hp : bp.allocId with
              | none =>
                rw [hp] at he
                injection he with he
                subst he
                exact hb
              | some c =>
                rw [hp] at he
                dsimp only at he
                cases hc : allocIdListContains c vis with
                | true => rw [hc] at he; injection he
                | false =>
                  rw [hc] at he
                  injection he with he
                  subst he
                  exact .tail _ hb
            cases h with
            | head =>
              exact ⟨bp, cap, len, hd, bufOk_of_ownedBuf ho, hNew⟩
            | tail _ h =>
              exact match bufWalk_leaf (ls := ls) hw h with
              | ⟨bp', cap', len', h1, h2, h3⟩ => by
                exact ⟨bp', cap', len', h1, h2,
                  fun b hb hm => h3 b hb (hSub b hm)⟩

theorem recEnterBuf_mem {m : MemoryState} {mu : Bool}
    {hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {vis r : List AllocId} {w : IntWidth} {s : Bool} {p : PtrVal}
    {cap len : UInt64} {b : AllocId}
    (h : recEnterBufV2 m mu hr vis (.int w s) p cap len = .ok r)
    (hb : p.allocId = some b) : b ∈ r := by
  rw [recEnterBuf_int_eq] at h
  unfold enterVis at h
  rw [hb] at h
  dsimp only at h
  cases hc : allocIdListContains b vis with
  | true => rw [hc] at h; injection h
  | false =>
    rw [hc] at h
    change (match ownedHeapBufValidInMem m mu (.int w s) p cap len with
      | .error k => Except.error k
      | .ok () => .ok (b :: vis)) = _ at h
    cases ho : ownedHeapBufValidInMem m mu (.int w s) p cap len with
    | error k => rw [ho] at h; injection h
    | ok u =>
      rw [ho] at h
      injection h with h
      subst h
      exact .head _

/-- The walk enters no allocation twice, so the buffer of a `Vec` of integers
belongs to no other leaf. -/
theorem bufWalk_apart {m : MemoryState} {mu : Bool} {bs : List AllocByte}
    {d e n al : Nat} {w : IntWidth} {s : Bool} {ty : MirTy} {bp : PtrVal}
    {cap len : UInt64} {b : AllocId} {v : Val} {r0 : List AllocId}
    (hd : decodeVecHandleV2 .little ((bs.drop d).take 24) =
      some (.vec bp cap len)) (hb : bp.allocId = some b)
    (hv : decodeValV2 profileV2TargetEndian ty ((bs.drop e).take n) =
      .ok (some v)) (h0 : ownWalk m mu ty v [] = .ok r0) :
    ∀ {ls : List (Nat × Leaf)} {vis r : List AllocId},
      bufWalk m mu bs vis ls = .ok r → (d, Leaf.vec w s) ∈ ls →
      (e, Leaf.other ty n al) ∈ ls → ¬ b ∈ r0
  | [], _, _, _, h, _ => by cases h
  | (_, .ints _ _) :: ls, vis, r, hw, h1, h2 => by
    cases h1 with
    | tail _ h1 =>
      cases h2 with
      | tail _ h2 => exact bufWalk_apart hd hb hv h0 (ls := ls) hw h1 h2
  | (d', .vec w' s') :: ls, vis, r, hw, h1, h2 => by
    cases h2 with
    | tail _ h2 =>
      rw [bufWalk_vec] at hw
      cases hd' : decodeVecHandleV2 .little ((bs.drop d').take 24) with
      | none => rw [hd'] at hw; injection hw
      | some v' =>
        exact match decodeVecHandle_inv hd' with
        | ⟨bp', cap', len', hv', _, _⟩ => by
          subst hv'
          rw [hd'] at hw
          dsimp only at hw
          cases he : recEnterBufV2 m mu (fun _ _ _ => .error .unsupported) vis
              (.int w' s') bp' cap' len' with
          | error k => rw [he] at hw; injection hw
          | ok vis' =>
            rw [he] at hw
            cases h1 with
            | head =>
              rw [hd] at hd'
              injection hd' with hd'
              injection hd' with h3 _ _
              subst h3
              exact match bufWalk_frozen (ls := ls) hw h2 with
              | ⟨v2, r2, h4, h5, h6⟩ => by
                rw [hv] at h4
                injection h4 with h4
                injection h4 with h4
                subst h4
                rw [h0] at h5
                injection h5 with h5
                subst h5
                exact fun hm => (h6 b hm).1 (recEnterBuf_mem he hb)
            | tail _ h1 => exact bufWalk_apart hd hb hv h0 (ls := ls) hw h1 h2
  | (e', .other ty' n' al') :: ls, vis, r, hw, h1, h2 => by
    cases h1 with
    | tail _ h1 =>
      rw [bufWalk_other] at hw
      cases hd' : decodeValV2 profileV2TargetEndian ty'
          ((bs.drop e').take n') with
      | error k => rw [hd'] at hw; injection hw
      | ok o =>
        rw [hd'] at hw
        cases o with
        | none => injection hw
        | some v' =>
          dsimp only at hw
          cases he : ownWalk m mu ty' v' vis with
          | error k => rw [he] at hw; injection hw
          | ok vis' =>
            rw [he] at hw
            cases h2 with
            | head =>
              rw [hv] at hd'
              injection hd' with hd'
              injection hd' with hd'
              subst hd'
              exact match ownWalk_same he (vis0 := [])
                  (fun _ h => by cases h), bufWalk_leaf (ls := ls) hw h1 with
              | ⟨r2, h4, hR⟩, ⟨bp2, _, _, h5, _, h6⟩ => by
                rw [h0] at h4
                injection h4 with h4
                subst h4
                rw [hd] at h5
                injection h5 with h5
                injection h5 with h5 _ _
                subst h5
                exact fun hm => h6 b hb (hR.sub b hm)
            | tail _ h2 => exact bufWalk_apart hd hb hv h0 (ls := ls) hw h1 h2

/-- `ownerWrites` gives exactly the access that a `&mut` needs. -/
theorem ownerWrites_access {m : MemoryState} {bs : List AllocByte}
    {aid : AllocId} {off : Nat} {ls : List (Nat × Leaf)} {vis : List AllocId}
    (hw : bufWalk m true bs [aid] ls = .ok vis)
    (ha : handlesApart ls ls = true) {q : Nat × Leaf} (hq : q ∈ ls) :
    LeafAccess m (ownerWrites bs aid off ls) true bs aid off q := by
  have hOwn : ∀ {d i : Nat} {l : Leaf}, (d, l) ∈ ls →
      (∀ n al, l ≠ .ints n al) → i < l.size →
      ¬ ownerWrites bs aid off ls aid (off + d + i) := by
    intro d i l hm hne hi hW
    cases hW with
    | inl hI => exact not_in_ints (handlesApart_mem ha hm hne) hi hI.2
    | inr hB =>
      exact match hB with
      | ⟨e, w', s', bp, cap, len, j, hm, hd, hb, _, _⟩ => by
        exact match bufWalk_leaf hw hm with
        | ⟨bp', cap', len', hd', _, hNew⟩ => by
          rw [hd] at hd'
          injection hd' with hd'
          injection hd' with h1 _ _
          subst h1
          exact hNew aid hb (.head _)
  exact match q, hq with
  | (d, .ints n al), hq => by
    intro _ i hi
    exact .inl ⟨rfl, d, n, al, i, hq, hi, rfl⟩
  | (d, .vec w s), hq => by
    refine ⟨fun i hi => hOwn hq (fun _ _ he => by injection he) hi,
      fun _ bp cap len b hd hb i hi => ?_⟩
    exact .inr ⟨d, w, s, bp, cap, len, i, hq, hd, hb, hi, rfl⟩
  | (d, .other ty n al), hq => by
    refine ⟨fun i hi => hOwn hq (fun _ _ he => by injection he) hi, ?_⟩
    exact match bufWalk_frozen hw hq with
    | ⟨v, r0, h1, h2, h3⟩ => by
      refine ⟨v, r0, h1, h2, fun b hb i hW => ?_⟩
      cases hW with
      | inl hI => exact (h3 b hb).1 (by rw [hI.1]; exact .head _)
      | inr hB =>
        exact match hB with
        | ⟨e, w', s', bp, cap, len, j, hm, hd, hb', _, _⟩ => by
          exact bufWalk_apart hd hb' h1 h2 hw hm hq hb

/-- Every position that the frame may write belongs to memory. -/
theorem ownerWrites_dom {m : MemoryState} {bs : List AllocByte}
    {aid : AllocId} {off : Nat} {ls : List (Nat × Leaf)} {vis : List AllocId}
    {a : Allocation} (hl : look m aid = some a)
    (hw : bufWalk m true bs [aid] ls = .ok vis) {b : AllocId} {i : Nat}
    (h : ownerWrites bs aid off ls b i) : ∃ c, look m b = some c := by
  cases h with
  | inl h => rw [h.1]; exact ⟨a, hl⟩
  | inr h =>
    exact match h with
    | ⟨d, w, s, bp, cap, len, j, hm, hd, hb, hj, _⟩ => by
      exact match bufWalk_leaf hw hm with
      | ⟨bp', cap', len', hd', hBuf, _⟩ => by
        rw [hd] at hd'
        injection hd' with hd'
        injection hd' with h1 h2 h3
        subst h1
        subst h2
        subst h3
        exact match hBuf with
        | ⟨_, hle, _, hor⟩ => by
          induction hor with
          | inl hz =>
            rw [hz.1] at hle
            rw [Nat.le_antisymm hle (Nat.zero_le _), Nat.zero_mul] at hj
            exact absurd hj (Nat.not_lt_zero _)
          | inr hn =>
            exact match hn with
            | ⟨_, c, x, hc, hx, _⟩ => by
              rw [hb] at hc
              injection hc with hc
              subst hc
              exact ⟨x, hx⟩

theorem paramsFalse_valOk {B : MemoryState} (W : WriteSet) {tys : List MirTy}
    {vs : List Val} (hp : tys.all (paramOk false false) = true)
    (hc : checkArgsMatchV2 vs tys = true)
    (hr : refsValidInMemList B tys vs = true) : ValsOk B W tys vs :=
  params_valOk ⟨fun h => (by injection h), fun h => (by injection h)⟩ hp hc hr

/-- The write set of a valid `&mut` argument that owns `Vec`s. -/
theorem owner_valOk {B : MemoryState} {ty : MirTy} {v : Val}
    (ho : isOwnerRef ty = true) (hc : checkValV2 v ty = true)
    (hr : refsValidInMem B ty v = true) :
    ∃ W : WriteSet, (∀ aid i, W aid i → ∃ a, look B aid = some a) ∧
      ValOk B W ty v := by
  unfold isOwnerRef at ho
  cases ht : asRef ty with
  | none => rw [ht] at ho; injection ho
  | some q =>
    exact match q, ht with
    | (.shared, pt), ht => by rw [ht] at ho; injection ho
    | (.mut, pt), ht => by
      rw [ht] at ho
      dsimp only at ho
      have hT := asRef_eq ht
      subst hT
      cases hpl : pointeeLeaves pt with
      | none => rw [hpl] at ho; injection ho
      | some z =>
        exact match thin_val_inv hpl hc with
        | ⟨⟨pa, o, wd⟩, hv, hw⟩ => by
          subst hv
          dsimp only at hw
          subst hw
          exact match z, hpl, ho with
          | (lay, ls), hpl, ho => by
            rw [hpl] at ho
            have hV := refValid_of_refsValid hr
            cases pa with
            | none =>
              exact match pointsTo_of_refValid
                  (W := fun _ _ => False) hpl hV
                  (fun _ _ _ h => by injection h) with
              | ⟨_, h, _⟩ => by injection h
            | some aid =>
              have hGet : ∃ a, look B aid = some a := by
                cases ha : look B aid with
                | some a => exact ⟨a, rfl⟩
                | none =>
                  exact match pointsTo_of_refValid
                      (W := fun _ _ => False) hpl hV
                      (fun aid' a vis hId hl => by
                        injection hId with hId
                        subst hId
                        rw [ha] at hl
                        injection hl) with
                  | ⟨aid', hId, a, _, _, _, _, hl, _⟩ => by
                    injection hId with hId
                    subst hId
                    rw [ha] at hl
                    injection hl
              exact match hGet with
              | ⟨a, ha⟩ => by
                have hP := pointsTo_of_refValid
                  (W := ownerWrites (a.bytes.drop o.toNat) aid o.toNat ls)
                  hpl hV (fun aid' a' vis hId hl hWalk q hq => by
                    injection hId with hId
                    subst hId
                    rw [ha] at hl
                    injection hl with hl
                    subst hl
                    exact ownerWrites_access hWalk ho hq)
                exact match hP with
                | ⟨aid', hId, hPt⟩ => by
                  injection hId with hId
                  subst hId
                  refine ⟨ownerWrites (a.bytes.drop o.toNat) aid o.toNat ls,
                    ?_, ?_⟩
                  · intro b i hW
                    exact match hPt with
                    | ⟨a', _, ls', vis, hpl', hl, _, _, _, _, _, hWalk, _⟩ => by
                      rw [hpl] at hpl'
                      injection hpl' with hpl'
                      injection hpl' with _ hpl'
                      subst hpl'
                      rw [ha] at hl
                      injection hl with hl
                      subst hl
                      exact ownerWrites_dom ha hWalk hW
                  · exact .ref ⟨rfl, aid, rfl, hPt⟩

/-- Valid arguments when one parameter owns `Vec`s. -/
theorem oneOwner_valsOk {B : MemoryState} : ∀ {tys : List MirTy}
    {vs : List Val}, oneOwner tys = true → checkArgsMatchV2 vs tys = true →
      refsValidInMemList B tys vs = true →
      ∃ W : WriteSet, (∀ aid i, W aid i → ∃ a, look B aid = some a) ∧
        ValsOk B W tys vs
  | [], _, h, _, _ => by injection h
  | _ :: _, [], _, h, _ => by injection h
  | ty :: tys, v :: vs, ho, hc, hr => by
    induction (bool_or_eq_true_iff _ _).mp ho with
    | inl h =>
      exact match owner_valOk (bool_and_left h) (bool_and_left hc)
        (bool_and_left hr) with
      | ⟨W, hD, hV⟩ => by
        exact ⟨W, hD, hV, paramsFalse_valOk W (bool_and_right h)
          (bool_and_right hc) (bool_and_right hr)⟩
    | inr h =>
      exact match oneOwner_valsOk (tys := tys) (vs := vs) (bool_and_right h)
        (bool_and_right hc) (bool_and_right hr) with
      | ⟨W, hD, hVs⟩ => by
        exact ⟨W, hD, param_valOk (mu := false) (vec := false)
          ⟨fun h => (by cases h), fun h => (by cases h)⟩ (bool_and_left h)
            (bool_and_left hc) (bool_and_left hr), hVs⟩

end Anneal.AutoV2

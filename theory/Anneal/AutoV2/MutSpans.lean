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
public import Anneal.AutoV2.NoRef
public import Anneal.AutoV2.Spans
public import Anneal.AutoV2.Owned
public import Anneal.AutoV2.OwnedSpans

public section

/-!
# Access spans of a `&mut` argument (`Anneal.AutoV2.MutSpans`)

A call may pass one `&mut` next to arguments without references. The memory
that it reaches is its pointee and the buffers of the `Vec`s inside, and the
ownership walk behind `PointsTo` visits each of them once.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

section
variable (m : MemoryState) (f : Bool → MirTy → Val → List Span)
  (bs : List AllocByte)

/-- Spans of the buffers that the leaves of `bs` own. -/
@[expose] noncomputable def bufSpans : List (Nat × Leaf) → List Span
  | [] => []
  | (_, .ints _ _) :: ls => bufSpans ls
  | (d, .vec w s) :: ls =>
    (match decodeVecHandleV2 .little ((bs.drop d).take 24) with
      | some (.vec bp cap _) =>
        ownedBufAccessSpansWithMut true (.int w s) bp cap
      | _ => []) ++ bufSpans ls
  | (d, .other ty n _) :: ls =>
    (match decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) with
      | .ok (some v) => nestedOwnedWalkSpansV2 m f true true none ty v
      | _ => []) ++ bufSpans ls

theorem bufSpans_vec (d : Nat) (w : IntWidth) (s : Bool)
    (ls : List (Nat × Leaf)) :
    bufSpans m f bs ((d, .vec w s) :: ls) =
      (match decodeVecHandleV2 .little ((bs.drop d).take 24) with
        | some (.vec bp cap _) =>
          ownedBufAccessSpansWithMut true (.int w s) bp cap
        | _ => []) ++ bufSpans m f bs ls := rfl

theorem bufSpans_other (d : Nat) (ty : MirTy) (n al : Nat)
    (ls : List (Nat × Leaf)) :
    bufSpans m f bs ((d, .other ty n al) :: ls) =
      (match decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) with
        | .ok (some v) => nestedOwnedWalkSpansV2 m f true true none ty v
        | _ => []) ++ bufSpans m f bs ls := rfl

theorem bufSpans_append : ∀ xs ys : List (Nat × Leaf),
    bufSpans m f bs (xs ++ ys) = bufSpans m f bs xs ++ bufSpans m f bs ys
  | [], _ => rfl
  | (_, .ints _ _) :: xs, ys => bufSpans_append xs ys
  | (d, .vec w s) :: xs, ys | (d, .other ty n al) :: xs, ys => by
    change _ ++ bufSpans m f bs (xs ++ ys) =
      _ ++ bufSpans m f bs xs ++ bufSpans m f bs ys
    rw [bufSpans_append xs ys, List.append_assoc]

theorem spans_int (w : IntWidth) (s : Bool) (v : Val) :
    nestedOwnedWalkSpansV2 m f true true none (.int w s) v = [] := by
  cases v <;> rfl

theorem spans_ints (w : IntWidth) (s : Bool) : ∀ vs : List Val,
    collectValSpansV2
      (fun v => nestedOwnedWalkSpansV2 m f true true none (.int w s) v) vs = []
  | [] => rfl
  | v :: vs => by
    unfold collectValSpansV2
    rw [spans_int m f w s v, spans_ints w s vs]
    rfl

/-- `spans_leavesAt` for struct fields. -/
theorem spans_fieldLeaves
    {leaves : Nat → MirTy → Option (List (Nat × Leaf))}
    (hL : ∀ (ty : MirTy) (d : Nat) (ls : List (Nat × Leaf)) (lay : LayoutData)
      (v : Val), leaves d ty = some ls → layoutOfTyV2 ty = some lay →
      d + lay.size ≤ bs.length →
      decodeValV2 profileV2TargetEndian ty ((bs.drop d).take lay.size) =
        .ok (some v) →
      nestedOwnedWalkSpansV2 m f true true none ty v = bufSpans m f bs ls) :
    ∀ (tys : List MirTy) (d sz : Nat)
    (offs : List Nat) (ls : List (Nat × Leaf)) (vs : List Val),
    fieldLeaves leaves d sz offs tys = some ls → d + sz ≤ bs.length →
    decodeStructFieldsV2 profileV2TargetEndian ((bs.drop d).take sz) offs
      tys = .ok (some vs) →
    nestedOwnedWalkSpansListV2 m f true true none tys vs = bufSpans m f bs ls
  | [], d, sz, offs, ls, vs, hls, _, hdec => by
    cases offs with
    | cons o offs => injection hls
    | nil =>
      injection hls with hls
      injection hdec with hdec
      injection hdec with hdec
      subst hls
      subst hdec
      rfl
  | ty :: tys, d, sz, offs, ls, vs, hls, hIn, hdec => by
    cases offs with
    | nil => injection hls
    | cons off offs =>
      unfold fieldLeaves at hls
      rw [decode_fields_eq] at hdec
      cases hlay : layoutOfTyV2 ty with
      | none => rw [hlay] at hls; injection hls
      | some fl =>
        rw [hlay] at hls hdec
        dsimp only at hls hdec
        cases hfit : Nat.ble (off + fl.size) sz with
        | false => rw [hfit] at hls; injection hls
        | true =>
          rw [hfit] at hls
          have hle : off + fl.size ≤ sz := (nat_ble_iff _ _).mp hfit
          cases h1 : leaves (d + off) ty with
          | none => rw [h1] at hls; injection hls
          | some xs =>
            rw [h1] at hls
            cases h2 : fieldLeaves leaves d sz offs tys with
            | none => rw [h2] at hls; injection hls
            | some ys =>
              rw [h2] at hls
              injection hls with hls
              subst hls
              rw [window_window bs hle] at hdec
              cases h3 : decodeValV2 profileV2TargetEndian ty
                  ((bs.drop (d + off)).take fl.size) with
              | error k => rw [h3] at hdec; injection hdec
              | ok o =>
                rw [h3] at hdec
                cases h4 : decodeStructFieldsV2 profileV2TargetEndian
                    ((bs.drop d).take sz) offs tys with
                | error k => rw [h4] at hdec; cases o <;> injection hdec
                | ok o2 =>
                  rw [h4] at hdec
                  cases o with
                  | none => injection hdec with hdec; injection hdec
                  | some v =>
                    cases o2 with
                    | none => injection hdec with hdec; injection hdec
                    | some vs' =>
                      injection hdec with hdec
                      injection hdec with hdec
                      subst hdec
                      have hIn' : d + off + fl.size ≤ bs.length := by
                        rw [Nat.add_assoc]
                        exact Nat.le_trans (Nat.add_le_add_left hle d) hIn
                      change nestedOwnedWalkSpansV2 m f true true none ty v ++
                        nestedOwnedWalkSpansListV2 m f true true none tys
                          vs' = _
                      rw [hL ty (d + off) xs fl v h1 hlay hIn' h3,
                        spans_fieldLeaves hL tys d sz offs ys vs' h2 hIn h4,
                        bufSpans_append]

/-- `spans_leavesAt` for a type that the checker does not take apart. -/
theorem spans_other {ty : MirTy} {d : Nat} {ls : List (Nat × Leaf)}
    {lay : LayoutData} {v : Val} (hls : otherLeaf d ty = some ls)
    (hlay : layoutOfTyV2 ty = some lay)
    (hdec : decodeValV2 profileV2TargetEndian ty ((bs.drop d).take lay.size) =
      .ok (some v)) :
    nestedOwnedWalkSpansV2 m f true true none ty v = bufSpans m f bs ls := by
  unfold otherLeaf at hls
  rw [hlay] at hls
  injection hls with hls
  subst hls
  change _ = (match decodeValV2 profileV2TargetEndian ty
      ((bs.drop d).take lay.size) with
    | .ok (some v) => nestedOwnedWalkSpansV2 m f true true none ty v
    | _ => []) ++ []
  rw [hdec, List.append_nil]

/-- The buffers reachable from a decoded pointee are those of its leaves. -/
theorem spans_leavesAt : ∀ (n : Nat) (ty : MirTy) (d : Nat)
    (ls : List (Nat × Leaf)) (lay : LayoutData) (v : Val),
    leavesAt n d ty = some ls → layoutOfTyV2 ty = some lay →
    d + lay.size ≤ bs.length →
    decodeValV2 profileV2TargetEndian ty ((bs.drop d).take lay.size) =
      .ok (some v) →
    nestedOwnedWalkSpansV2 m f true true none ty v = bufSpans m f bs ls := by
  intro n
  induction n with
  | zero =>
    intro ty d ls lay v hls _ _ _
    injection hls
  | succ n ih =>
    intro ty d ls lay v hls hlay hIn hdec
    cases ty with
    | int w s =>
      injection hls with hls
      subst hls
      exact spans_int m f w s v
    | array elem k =>
      cases elem with
      | int w s =>
        injection hls with hls
        injection hlay with hlay
        subst hls
        subst hlay
        rw [decode_array_eq, length_window bs hIn, nat_beq_refl] at hdec
        cases hc : decodeFixedChunks (intLayout w).size
              (decodeValV2 profileV2TargetEndian (.int w s)) k
              ((bs.drop d).take (k * (intLayout w).size)) with
        | error k => rw [hc] at hdec; injection hdec
        | ok o =>
          rw [hc] at hdec
          cases o with
          | none => injection hdec with hdec; injection hdec
          | some vs =>
            injection hdec with hdec
            injection hdec with hdec
            subst hdec
            exact spans_ints m f w s vs
      | _ => exact spans_other m f bs hls hlay hdec
    | vec elem =>
      cases elem with
      | int w s =>
        injection hls with hls
        injection hlay with hlay
        subst hls
        subst hlay
        rw [decode_vec_eq, length_window bs hIn] at hdec
        injection hdec with hdec
        exact match decodeVecHandle_inv hdec with
        | ⟨bp, cap, len, hv, _, _⟩ => by
          subst hv
          change _ = (match decodeVecHandleV2 .little ((bs.drop d).take 24) with
            | some (.vec bp cap _) =>
              ownedBufAccessSpansWithMut true (.int w s) bp cap
            | _ => []) ++ []
          rw [hdec, List.append_nil]
          rfl
      | _ => exact spans_other m f bs hls hlay hdec
    | struct_ l fs =>
      unfold leavesAt at hls
      dsimp only at hls
      induction hS : isString l with
      | true => rw [hS] at hls; exact spans_other m f bs hls hlay hdec
      | false =>
      rw [hS, hlay] at hls
      rw [decode_struct_eq, hlay] at hdec
      dsimp only at hdec hls
      rw [length_window bs hIn, nat_beq_refl] at hdec
      cases hf : decodeStructFieldsV2 profileV2TargetEndian
          ((bs.drop d).take lay.size) l.fieldOffsets fs with
      | error k => rw [hf] at hdec; injection hdec
      | ok o =>
        rw [hf] at hdec
        cases o with
        | none => injection hdec with hdec; injection hdec
        | some vs =>
          injection hdec with hdec
          injection hdec with hdec
          subst hdec
          exact spans_fieldLeaves m f bs ih fs d lay.size l.fieldOffsets ls vs
            hls hIn hf
    | _ => exact spans_other m f bs hls hlay hdec

/-- `spans_leavesAt` for the depth that the checker supports. -/
theorem spans_leaves (ty : MirTy) (d : Nat) (ls : List (Nat × Leaf))
    (lay : LayoutData) (v : Val) (hls : leavesOf d ty = some ls)
    (hlay : layoutOfTyV2 ty = some lay) (hIn : d + lay.size ≤ bs.length)
    (hdec : decodeValV2 profileV2TargetEndian ty ((bs.drop d).take lay.size) =
      .ok (some v)) :
    nestedOwnedWalkSpansV2 m f true true none ty v = bufSpans m f bs ls :=
  spans_leavesAt m f bs tyDepth ty d ls lay v hls hlay hIn hdec

end

/-! ## Disjointness -/

theorem disjoint_snoc {a : Span} : ∀ {xs : List Span},
    spansPairwiseDisjoint xs = true → (∀ s, s ∈ xs → s.2.1 ≠ a.2.1) →
      spansPairwiseDisjoint (xs ++ [a]) = true
  | [], _, _ => rfl
  | b :: xs, hd, h => by
    have h1 : spanDisjointWith b xs = true := bool_and_left hd
    have h2 : spansPairwiseDisjoint xs = true := bool_and_right hd
    have hW : ∀ {ys : List Span}, spanDisjointWith b ys = true →
        spanDisjointWith b (ys ++ [a]) = true := by
      intro ys
      induction ys with
      | nil =>
        intro _
        change (spanDisjoint b a && true) = true
        rw [disjoint_of_ne (h b (.head _))]
        rfl
      | cons y ys ih =>
        intro hy
        change (spanDisjoint b y && spanDisjointWith b (ys ++ [a])) = true
        rw [show spanDisjoint b y = true from bool_and_left hy,
          ih (bool_and_right hy)]
        rfl
    change (spanDisjointWith b (xs ++ [a]) &&
      spansPairwiseDisjoint (xs ++ [a])) = true
    rw [hW h1, disjoint_snoc h2 (fun s hs => h s (.tail _ hs))]
    rfl

/-- Leaves that the checker does not take apart own memory only through `Vec`
and `Box`. -/
@[expose] noncomputable def leavesOwned : List (Nat × Leaf) → Bool
  | [] => true
  | (_, .ints _ _) :: ls | (_, .vec _ _) :: ls => leavesOwned ls
  | (_, .other ty _ _) :: ls => isOwnedTy ty && leavesOwned ls

/-- The walk visits each buffer once, so the buffers do not overlap. -/
theorem bufSpans_disjoint {m : MemoryState} {mu : Bool} {bs : List AllocByte}
    {k : Nat} : ∀ {ls : List (Nat × Leaf)} {vis r : List AllocId},
      leavesOwned ls = true → bufWalk m mu bs vis ls = .ok r →
      (∀ s, s ∈ bufSpans m (nestedOwnedSpansAtV2 m k true) bs ls →
          ¬ s.2.1 ∈ vis) ∧
        spansPairwiseDisjoint
          (bufSpans m (nestedOwnedSpansAtV2 m k true) bs ls) = true
  | [], _, _, _, _ => ⟨fun _ h => (by cases h), rfl⟩
  | (_, .ints _ _) :: ls, vis, r, hO, h => bufSpans_disjoint (ls := ls) hO h
  | (d, .vec w s) :: ls, vis, r, hO, h => by
    rw [bufWalk_vec] at h
    rw [bufSpans_vec]
    cases hd : decodeVecHandleV2 .little ((bs.drop d).take 24) with
    | none => rw [hd] at h; injection h
    | some v =>
      exact match decodeVecHandle_inv hd with
      | ⟨bp, cap, len, hv, _, _⟩ => by
        subst hv
        rw [hd] at h
        dsimp only at h
        cases he : recEnterBufV2 m mu (fun _ _ _ => .error .unsupported) vis
            (.int w s) bp cap len with
        | error k => rw [he] at h; injection h
        | ok vis' =>
          rw [he] at h
          have ih := bufSpans_disjoint (k := k) (ls := ls) hO h
          have hOne := Spanned.enter (m := m) (mu := mu)
            (hr := fun _ _ _ => .error .unsupported) (hs := fun _ _ _ => [])
            (elem := .int w s) (fun _ => .fail _ _) bp cap len vis vis' he
          refine ⟨fun x hx => ?_, disjoint_append hOne.2.2 ih.2
            (fun a b ha hb hab => ih.1 b hb (hab ▸ (hOne.2.1 a ha).1))⟩
          induction mem_append_cases hx with
          | inl hx => exact (hOne.2.1 x hx).2
          | inr hx => exact fun hv => ih.1 x hx (hOne.1 _ hv)
  | (d, .other ty n al) :: ls, vis, r, hO, h => by
    rw [bufWalk_other] at h
    rw [bufSpans_other]
    cases hd : decodeValV2 profileV2TargetEndian ty ((bs.drop d).take n) with
    | error k => rw [hd] at h; injection h
    | ok o =>
      rw [hd] at h
      cases o with
      | none => injection h
      | some v =>
        dsimp only at h
        cases he : ownWalk m mu ty v vis with
        | error k => rw [he] at h; injection h
        | ok vis' =>
          rw [he] at h
          have ih := bufSpans_disjoint (k := k) (ls := ls) (bool_and_right hO)
            h
          have hOne := owned_spanned (m := m) (mu := mu) tyDepth ty
            (bool_and_left hO) (m.allocations.length + 1) k v vis vis' he
          refine ⟨fun x hx => ?_, disjoint_append hOne.2.2 ih.2
            (fun a b ha hb hab => ih.1 b hb (hab ▸ (hOne.2.1 a ha).1))⟩
          induction mem_append_cases hx with
          | inl hx => exact (hOne.2.1 x hx).2
          | inr hx => exact fun hv => ih.1 x hx (hOne.1 _ hv)

/-! ## One `&mut` argument -/

/-- A `&mut` to a supported pointee. -/
@[expose] noncomputable def isMutRef (ty : MirTy) : Bool :=
  match asRef ty with
  | some (.mut, pt) =>
    match pointeeLeaves pt with
    | some (_, ls) => leavesOwned ls
    | none => false
  | _ => false

/-- A `&mut` to a slice of integers. -/
@[expose] def isMutSlice : MirTy → Bool
  | .ref .mut (.slice (.int _ _)) => true
  | _ => false

/-- One argument is a `&mut`, and the others contain no reference. -/
@[expose] noncomputable def oneMut : List MirTy → Bool
  | [] => false
  | ty :: tys =>
    ((isMutRef ty || isMutSlice ty) && isNoRefTys tys) ||
      (isNoRefTy ty && oneMut tys)

/-- An edit cursor carries at least the loan of the transaction root. -/
private theorem noEditReceiver {pt : MirTy} (h : tyHasRefLeafV2 pt = false) :
    isEditReceiver (.ref .mut pt) = false := by
  have plain : isTxnRecord pt = false := by
    induction pt using isTxnRecord.fun_cases with
    | case1 => cases h
    | case2 t other => exact isTxnRecord.eq_4 t other
  have receiver : ∀ ty : MirTy, isEditReceiver ty = true →
      ∃ mu t, ty = .ref mu t ∧ isTxnRecord t = true := by
    intro ty
    induction ty using isEditReceiver.fun_cases with
    | case1 => exact fun h => ⟨_, _, rfl, h⟩
    | case2 mu t other =>
      rw [isEditReceiver.eq_2 _ _ other]
      exact fun h => nomatch h
    | case3 t other =>
      rw [isEditReceiver.eq_3 _ other]
      exact fun h => nomatch h
  cases e : isEditReceiver (.ref .mut pt) with
  | false => rfl
  | true =>
    exact match receiver _ e with
    | ⟨_, _, rfl, record⟩ => by rw [plain] at record; cases record

/-- Spans of a `&mut` to a pointee with leaves `ls`. -/
theorem mutRef_disjoint {m : MemoryState} {W : WriteSet} {ty : MirTy} {v : Val}
    (ht : isMutRef ty = true) (h : ValOk m W ty v) :
    spansPairwiseDisjoint (valueAccessSpans m ty v) = true := by
  unfold isMutRef at ht
  cases hr : asRef ty with
  | none => rw [hr] at ht; injection ht
  | some q =>
    exact match q, hr with
    | (.shared, pt), hr => by rw [hr] at ht; injection ht
    | (.mut, pt), hr => by
      rw [hr] at ht
      have hT := asRef_eq hr
      subst hT
      induction h.ref_inv with
      | inl hS =>
        exact match hS with
        | ⟨w, s, _, _, he, _⟩ => by subst he; injection ht
      | inr hP =>
        exact match hP with
        | ⟨⟨_, o, w⟩, aid, hv, _, hId, hPt⟩ => by
          subst hv
          dsimp only at hId hPt
          subst hId
          exact match hPt with
          | ⟨a, lay, ls, vis, hpl, ha, _, _, _, hb, hLeaf, hWalk, _⟩ => by
            have hInv := pointeeLeaves_inv hpl
            have hO : leavesOwned ls = true := by
              change (match pointeeLeaves pt with
                | some (_, ls) => leavesOwned ls
                | none => false) = true at ht
              rw [hpl] at ht
              exact ht
            have hIn : 0 + lay.size ≤ (a.bytes.drop o.toNat).length := by
              rw [Nat.zero_add, length_drop]
              exact le_sub_of_add_le hb
            have hf : findAllocation aid m.allocations = some a := ha
            have hOwn : refAccessSpans (.ref .mut pt)
                (.ptr ⟨some aid, o, w⟩) =
                [(true, aid, o.toNat, lay.size)] := by
              have hE : refAccessSpans (.ref .mut pt)
                  (.ptr ⟨some aid, o, w⟩) =
                  match layoutOfTyV2 pt, some aid with
                  | some lay, some aid =>
                    [(Mutability.beq .mut .mut, aid, o.toNat, lay.size)]
                  | _, _ => [] := by
                exact pointee_ind (P := fun pt => refAccessSpans (.ref .mut pt)
                    (.ptr ⟨some aid, o, w⟩) =
                    match layoutOfTyV2 pt, some aid with
                    | some lay, some aid =>
                      [(Mutability.beq .mut .mut, aid, o.toNat, lay.size)]
                    | _, _ => []) hpl (fun _ _ => rfl) rfl rfl
                  (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
              rw [hE, hInv.1]
              rfl
            unfold valueAccessSpans
            rw [hOwn]
            cases hn : tyHasNestedHeapHandleV2 (.ref .mut pt) with
            | false => rfl
            | true =>
              exact match leaves_decode (a.bytes.drop o.toNat) pt 0 ls lay
                  hInv.2.1 hInv.1 hIn hLeaf with
              | ⟨u, hDec, _⟩ => by
                have hNo := pointeeLeaves_noRefs hpl
                have hHeap : tyHasHeapHandleV2 pt = true := by
                  have hE : tyHasNestedHeapHandleV2 (.ref .mut pt) =
                      (isRefHolderTyV2 pt || false || tyHasHeapHandleV2 pt) :=
                    pointee_ind (P := fun pt =>
                      tyHasNestedHeapHandleV2 (.ref .mut pt) =
                        (isRefHolderTyV2 pt || false || tyHasHeapHandleV2 pt))
                      hpl (fun _ _ => rfl) rfl rfl (fun _ _ => rfl)
                      (fun _ => rfl) (fun l fs => by
                        change ((_ || false || false) || _) = _
                        rw [Bool.or_false, Bool.or_false]
                        rfl)
                  rw [hE, hNo.1] at hn
                  exact hn
                have hNested : nestedOwnedAccessSpans m (.ref .mut pt)
                    (.ptr ⟨some aid, o, w⟩) =
                    bufSpans m (nestedOwnedSpansAtV2 m m.allocations.length
                      true) (a.bytes.drop o.toNat) ls := by
                  have hE : nestedOwnedAccessSpans m (.ref .mut pt)
                      (.ptr ⟨some aid, o, w⟩) =
                      if !tyHasNestedHeapHandleV2 (.ref .mut pt) then []
                      else if isRefHolderTyV2 pt && true then
                        match loadRefHolderV2 m false pt ⟨some aid, o, w⟩ with
                        | .ok (_, pv) =>
                          (refAccessSpans pt pv).map (fun s => (s.1, s.2)) ++
                            nestedOwnedWalkSpansV2 m
                              (nestedOwnedSpansAtV2 m (m.allocations.length + 1)
                                true) true true none pt pv
                        | .error _ => []
                      else if !tyHasHeapHandleV2 pt && !false && !false &&
                          !false && !false then []
                      else match layoutOfTyV2 pt, some aid with
                        | some lay, some aid =>
                          match findAllocation aid m.allocations with
                          | none => []
                          | some a =>
                            match decodeValV2 profileV2TargetEndian pt
                                ((a.bytes.drop o.toNat).take lay.size) with
                            | .ok (some d) =>
                              nestedOwnedWalkSpansV2 m (nestedOwnedSpansAtV2 m
                                m.allocations.length true) true true none pt d
                            | _ => []
                        | _, _ => [] := by
                    have he : editSpansV2 (entryMemoryWithCaller ⟨m.allocations⟩)
                        (.ref .mut pt) (.ptr ⟨some aid, o, w⟩) = none := by
                      rw [editSpansV2.eq_1, noEditReceiver hNo.2.1]
                      rfl
                    unfold nestedOwnedAccessSpans
                    rw [he]
                    have hs := pointeeLeaves_shape hpl
                    cases pt with
                    | int w s => rfl
                    | bool => rfl
                    | char => rfl
                    | array e n => rfl
                    | vec e => rfl
                    | struct_ l fs => rfl
                    | _ => injection hs
                  have hDec' : decodeValV2 profileV2TargetEndian pt
                      ((a.bytes.drop o.toNat).take lay.size) =
                        .ok (some u) := hDec
                  rw [hE, hn, hNo.1, hHeap, hInv.1]
                  dsimp only
                  rw [hf]
                  dsimp only
                  rw [hDec']
                  exact spans_leaves m _ (a.bytes.drop o.toNat) pt 0 ls lay u
                    hInv.2.1 hInv.1 hIn hDec
                have hD := bufSpans_disjoint (k := m.allocations.length) hO
                  hWalk
                rw [hNested]
                exact disjoint_snoc hD.2 (fun s hs he =>
                  hD.1 s hs (by rw [he]; exact .head _))

/-- A `&mut` to a slice has one span. -/
theorem mutSlice_disjoint {m : MemoryState} {W : WriteSet} {ty : MirTy}
    {v : Val} (ht : isMutSlice ty = true) (h : ValOk m W ty v) :
    spansPairwiseDisjoint (valueAccessSpans m ty v) = true := by
  unfold isMutSlice at ht
  cases ty with
  | ref mu pt =>
    cases mu with
    | shared => injection ht
    | «mut» =>
      cases pt with
      | slice e =>
        cases e with
        | int w s =>
          induction h.ref_inv with
          | inl hS =>
            exact match hS with
            | ⟨_, _, p, len, _, hv, _⟩ => by
              subst hv
              change spansPairwiseDisjoint (match layoutOfTyV2 (.int w s),
                  p.allocId with
                | some lay, some aid => [(Mutability.beq .mut .mut, aid,
                    p.offsetBytes.toNat, len.toNat * lay.size)]
                | _, _ => []) = true
              rw [show layoutOfTyV2 (.int w s) = some (intLayout w) from rfl]
              cases p.allocId <;> rfl
          | inr hP =>
            exact match hP with
            | ⟨_, _, _, _, _, _, _, _, _, hpl, _⟩ => by
              injection pointeeLeaves_shape hpl
        | _ => injection ht
      | _ => injection ht
  | _ => injection ht

theorem noRef_nested {m : MemoryState} : ∀ {tys : List MirTy}
    {vs : List Val}, isNoRefTys tys = true →
      nestedOwnedAccessSpansList m tys vs = []
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | ty :: tys, v :: vs, h => by
    change nestedOwnedAccessSpans m ty v ++
      nestedOwnedAccessSpansList m tys vs = []
    rw [noRef_nested (tys := tys) (vs := vs) (bool_and_right h)]
    unfold nestedOwnedAccessSpans
    rw [(noRef_dyn (bool_and_left h)).2]
    rfl

/-- Spans of arguments with one `&mut`. -/
theorem oneMut_plain {m : MemoryState} {W : WriteSet} :
    ∀ {tys : List MirTy} {vs : List Val}, oneMut tys = true →
      ValsOk m W tys vs →
      spansPairwiseDisjoint (plainSpansList m tys vs) = true
  | [], _, h, _ => by injection h
  | _ :: _, [], _, h => by cases h
  | ty :: tys, v :: vs, ho, hv => by
    induction (bool_or_eq_true_iff _ _).mp ho with
    | inl h =>
      have hRest := ValsOk.noRefs m (tys := tys) (vs := vs) (bool_and_right h)
        hv.2
      have hOne : spansPairwiseDisjoint (valueAccessSpans m ty v) = true := by
        induction (bool_or_eq_true_iff _ _).mp (bool_and_left h) with
        | inl h => exact mutRef_disjoint h hv.1
        | inr h => exact mutSlice_disjoint h hv.1
      have hE : plainSpansList m (ty :: tys) (v :: vs) =
          valueAccessSpans m ty v := by
        have hB : tyListHasNestedHeapHandleV2 (ty :: tys) =
            tyHasNestedHeapHandleV2 ty := by
          change (tyHasNestedHeapHandleV2 ty ||
            tyListHasNestedHeapHandleV2 tys) = _
          rw [hRest.nested, Bool.or_false]
        have hR : refAccessSpansList (ty :: tys) (v :: vs) =
            refAccessSpans ty v := by
          change refAccessSpans ty v ++ refAccessSpansList tys vs = _
          rw [hRest.spans, List.append_nil]
        have hN : nestedOwnedAccessSpansList m (ty :: tys) (v :: vs) =
            nestedOwnedAccessSpans m ty v := by
          change nestedOwnedAccessSpans m ty v ++
            nestedOwnedAccessSpansList m tys vs = _
          rw [noRef_nested (bool_and_right h), List.append_nil]
        unfold plainSpansList valueAccessSpans nestedOwnedAccessSpans
        rw [hB, hR, hN]
        cases hn : tyHasNestedHeapHandleV2 ty with
        | false => rfl
        | true =>
          unfold nestedOwnedAccessSpans
          rw [hn]
      rw [hE]
      exact hOne
    | inr h =>
      have hHead := ValOk.noRef m (ty := ty) (v := v) (bool_and_left h) hv.1
      have ih := oneMut_plain (tys := tys) (vs := vs) (bool_and_right h)
        hv.2
      have hE : plainSpansList m (ty :: tys) (v :: vs) =
          plainSpansList m tys vs := by
        have hB : tyListHasNestedHeapHandleV2 (ty :: tys) =
            tyListHasNestedHeapHandleV2 tys := by
          change (tyHasNestedHeapHandleV2 ty ||
            tyListHasNestedHeapHandleV2 tys) = _
          rw [hHead.nested]
          rfl
        have hR : refAccessSpansList (ty :: tys) (v :: vs) =
            refAccessSpansList tys vs := by
          change refAccessSpans ty v ++ refAccessSpansList tys vs = _
          rw [hHead.spans]
          rfl
        have hN : nestedOwnedAccessSpansList m (ty :: tys) (v :: vs) =
            nestedOwnedAccessSpansList m tys vs := by
          change nestedOwnedAccessSpans m ty v ++
            nestedOwnedAccessSpansList m tys vs = _
          unfold nestedOwnedAccessSpans
          rw [hHead.nested]
          rfl
        unfold plainSpansList
        rw [hB, hR, hN]
      rw [hE]
      exact ih

/-- The accesses of a call do not overlap if only one of its arguments is a
`&mut` and none is a reference to a view of a byte slice. -/
theorem oneMut_disjoint {m : MemoryState} {W : WriteSet} {tys : List MirTy}
    {vs : List Val} (h : oneMut tys = true)
    (hNo : tys.any isByteViewRefV2 = false) (hv : ValsOk m W tys vs) :
    spansPairwiseDisjoint (valueAccessSpansList m tys vs) = true := by
  rw [valueSpans_plain hNo]
  exact oneMut_plain h hv

end Anneal.AutoV2

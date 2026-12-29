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
public import Anneal.AutoV2.Leaves

public section

/-!
# Access spans of shared arguments (`Anneal.AutoV2.Spans`)

A call requires that memory reachable through a `&mut` argument is not
reachable through another argument. Arguments that hold only shared references
satisfy this trivially, because two reads never conflict.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- A span: whether it is written, its allocation, offset and size. -/
abbrev Span := Bool × AllocId × Nat × Nat

/-- No span is written. -/
@[expose] def AllRead (xs : List Span) : Prop := ∀ s, s ∈ xs → s.1 = false

theorem allRead_nil : AllRead [] := fun _ h => by cases h

theorem AllRead.append {xs ys : List Span} (h1 : AllRead xs)
    (h2 : AllRead ys) : AllRead (xs ++ ys) := fun s h => by
  induction mem_append_cases h with
  | inl h => exact h1 s h
  | inr h => exact h2 s h

theorem allRead_one {s : Span} (h : s.1 = false) : AllRead [s] :=
  fun _ hm => by
    cases hm with
    | head => exact h
    | tail _ h => cases h

theorem disjointWith_of_read {a : Span} (ha : a.1 = false) :
    ∀ {xs : List Span}, AllRead xs → spanDisjointWith a xs = true
  | [], _ => rfl
  | b :: xs, h => by
    have hb := h b (.head _)
    unfold spanDisjointWith
    rw [disjointWith_of_read ha (fun s hs => h s (.tail _ hs))]
    exact match a, b, ha, hb with
    | (_, _, _, _), (_, _, _, _), ha, hb => by
      dsimp only at ha hb
      subst ha
      subst hb
      rfl

/-- Reads never conflict. -/
theorem disjoint_of_read : ∀ {xs : List Span}, AllRead xs →
    spansPairwiseDisjoint xs = true
  | [], _ => rfl
  | a :: xs, h => by
    unfold spansPairwiseDisjoint
    rw [disjointWith_of_read (h a (.head _)) (fun s hs => h s (.tail _ hs)),
      disjoint_of_read (fun s hs => h s (.tail _ hs))]
    rfl

/-- The spans of the arguments of a call, without the loans of the values behind
them (`byteViewSpansV2`). -/
@[expose] noncomputable def plainSpansList (m : MemoryState) (tys : List MirTy)
    (vs : List Val) : List Span :=
  if !tyListHasNestedHeapHandleV2 tys then refAccessSpansList tys vs
  else nestedOwnedAccessSpansList m tys vs ++ refAccessSpansList tys vs

/-- Only an argument like `&View`, where the view holds a byte slice, has such
loans. -/
theorem valueSpans_plain {tys : List MirTy}
    (h : tys.any isByteViewRefV2 = false) (m : MemoryState) (vs : List Val) :
    valueAccessSpansList m tys vs = plainSpansList m tys vs := by
  unfold valueAccessSpansList
  rw [h]
  rfl

/-! ## Memory owned behind a shared reference -/

/-- Walks from a shared reference read only. -/
@[expose] def ReadWalk
    (f : Bool → MirTy → Val → List Span) : Prop :=
  ∀ ty v, AllRead (f false ty v)

theorem collect_read {f : Val → List Span} (h : ∀ v, AllRead (f v)) :
    ∀ vs, AllRead (collectValSpansV2 f vs)
  | [] => allRead_nil
  | v :: vs => (h v).append (collect_read h vs)

theorem ownedBuf_read (elem : MirTy) (p : PtrVal) (cap : UInt64) :
    AllRead (ownedBufAccessSpansWithMut false elem p cap) := by
  unfold ownedBufAccessSpansWithMut
  induction layoutOfTyV2 elem with
  | none => exact allRead_nil
  | some lay =>
    induction p.allocId with
    | none => exact allRead_nil
    | some aid =>
      dsimp only
      induction Nat.beq (cap.toNat * lay.size) 0 with
      | true => exact allRead_nil
      | false => exact allRead_one rfl

/-- A shared reference reads its place. -/
theorem sharedRef_read (pt : MirTy) (v : Val) :
    AllRead (refAccessSpans (.ref .shared pt) v) := by
  have hSlice : ∀ (elem : MirTy) (p : PtrVal) (len : UInt64), AllRead
      (match layoutOfTyV2 elem, p.allocId with
      | some lay, some aid =>
        [(Mutability.beq .shared .mut, aid, p.offsetBytes.toNat,
          len.toNat * lay.size)]
      | _, _ => []) := by
    intro elem p len
    induction layoutOfTyV2 elem with
    | none => exact allRead_nil
    | some lay =>
      induction p.allocId with
      | none => exact allRead_nil
      | some aid => exact allRead_one rfl
  have hStr : ∀ (p : PtrVal) (len : UInt64), AllRead
      (match p.allocId with
      | some aid =>
        [(Mutability.beq .shared .mut, aid, p.offsetBytes.toNat, len.toNat)]
      | none => []) := by
    intro p len
    induction p.allocId with
    | none => exact allRead_nil
    | some aid => exact allRead_one rfl
  have hThin : ∀ p : PtrVal, AllRead
      (match layoutOfTyV2 pt, p.allocId with
      | some lay, some aid =>
        [(Mutability.beq .shared .mut, aid, p.offsetBytes.toNat, lay.size)]
      | _, _ => []) := by
    intro p
    induction layoutOfTyV2 pt with
    | none => exact allRead_nil
    | some lay =>
      induction p.allocId with
      | none => exact allRead_nil
      | some aid => exact allRead_one rfl
  cases v with
  | ptr p => cases pt <;> exact hThin p
  | slicePtr p len =>
    cases pt with
    | slice elem => exact hSlice elem p len
    | str => exact hStr p len
    | _ => exact allRead_nil
  | _ => cases pt <;> exact allRead_nil

/-- The fields of a variant that holds at most one shared reference. -/
theorem keyFields_read {l : StructLayout} {fs : List MirTy}
    (hf : fs = [] ∨ ∃ pt, fs = [.ref .shared pt]) (v : Val) :
    AllRead (refAccessSpans (.struct_ l fs) v) := by
  induction hf with
  | inl h =>
    subst h
    cases v with
    | tuple vs => cases vs <;> exact allRead_nil
    | _ => exact allRead_nil
  | inr h =>
    exact match h with
    | ⟨pt, h⟩ => by
      subst h
      cases v with
      | tuple vs =>
        cases vs with
        | nil => exact allRead_nil
        | cons v vs =>
          change AllRead (refAccessSpans (.ref .shared pt) v ++
            refAccessSpansList [] vs)
          exact (sharedRef_read pt v).append
            (by cases vs <;> exact allRead_nil)
      | _ => exact allRead_nil

theorem borrowedKey_eq {ty : MirTy} (h : isBorrowedKey ty = true) :
    ∃ pt, ty = .ref .shared pt := by
  cases ty with
  | ref mu pt =>
    cases mu with
    | shared => exact ⟨pt, rfl⟩
    | «mut» => injection h
  | _ => injection h

/-- The logical discriminants of a `Bound`. -/
theorem discriminants_eq {α : Type} {ds : List Nat} {x : Option α} {t : α}
    (h : (match ds with
      | [0, 1, 2] => x
      | _ => none) = some t) : x = some t := by
  cases ds with
  | nil => injection h
  | cons a ds =>
    cases a with
    | succ _ => injection h
    | zero =>
      cases ds with
      | nil => injection h
      | cons b ds =>
        cases b with
        | zero => injection h
        | succ b =>
          cases b with
          | succ _ => injection h
          | zero =>
            cases ds with
            | nil => injection h
            | cons c ds =>
              cases c with
              | zero => injection h
              | succ c =>
                cases c with
                | zero => injection h
                | succ c =>
                  cases c with
                  | succ _ => injection h
                  | zero =>
                    cases ds with
                    | nil => exact h
                    | cons _ _ => injection h

/-- A `Bound` has two variants with the same payload, and an empty one. -/
theorem boundPayload_eq {ty t : MirTy} (h : boundPayload ty = some t) :
    ∃ l l1 l2 l3, ty =
      .adtEnum l [.struct_ l1 [t], .struct_ l2 [t], .struct_ l3 []] := by
  cases ty with
  | adtEnum l vs =>
    cases vs with
    | nil => injection h
    | cons v1 vs =>
      cases v1 with
      | struct_ l1 fs =>
        cases fs with
        | nil => injection h
        | cons a fs =>
          cases fs with
          | cons _ _ => injection h
          | nil =>
            cases vs with
            | nil => injection h
            | cons v2 vs =>
              cases v2 with
              | struct_ l2 fs =>
                cases fs with
                | nil => injection h
                | cons b fs =>
                  cases fs with
                  | cons _ _ => injection h
                  | nil =>
                    cases vs with
                    | nil => injection h
                    | cons v3 vs =>
                      cases v3 with
                      | struct_ l3 fs =>
                        cases fs with
                        | cons _ _ => injection h
                        | nil =>
                          cases vs with
                          | cons _ _ => injection h
                          | nil =>
                            have h := discriminants_eq h
                            induction hb : MirTy.beq a b with
                            | false => rw [hb] at h; injection h
                            | true =>
                              rw [hb] at h
                              injection h with h
                              have hab := mirTy_beq_sound _ _ hb
                              subst h
                              subst hab
                              exact ⟨l, l1, l2, l3, rfl⟩
                      | _ => injection h
              | _ => injection h
      | _ => injection h
  | _ => injection h

/-- An enum only reads memory if the fields of all its variants do. -/
theorem enum_read {l : AdtEnumLayout} {vs : List MirTy}
    (h : ∀ i t p, Trusted.MirSemantics.getElem? vs i = some t →
      AllRead (refAccessSpans t p)) (v : Val) :
    AllRead (refAccessSpans (.adtEnum l vs) v) := by
  cases v with
  | adtVal i p =>
    change AllRead (match Trusted.MirSemantics.getElem? vs i with
      | some t => refAccessSpans t p
      | none => [])
    induction ht : Trusted.MirSemantics.getElem? vs i with
    | none => exact allRead_nil
    | some t => exact h i t p ht
  | _ => exact allRead_nil

/-- Behind a reference to a borrowed key, or to a `Bound` of one, memory is only
read. -/
theorem keySpans_read {pt : MirTy}
    (h : (isBorrowedKey pt || isBorrowedBound pt) = true) (v : Val) :
    AllRead (refAccessSpans pt v) := by
  induction (bool_or_eq_true_iff _ _).mp h with
  | inl h =>
    exact match borrowedKey_eq h with
    | ⟨pt, h⟩ => by subst h; exact sharedRef_read pt v
  | inr h =>
    unfold isBorrowedBound at h
    induction hp : boundPayload pt with
    | none => rw [hp] at h; injection h
    | some t =>
      rw [hp] at h
      exact match boundPayload_eq hp, borrowedKey_eq h with
      | ⟨l, l1, l2, l3, h1⟩, ⟨u, h2⟩ => by
        subst h1
        subst h2
        have hOne : [MirTy.ref .shared u] = [] ∨
            ∃ pt, [MirTy.ref .shared u] = [.ref .shared pt] := .inr ⟨u, rfl⟩
        refine enum_read (fun i t p ht => ?_) v
        exact match i, ht with
        | 0, ht | 1, ht => by
          injection ht with ht
          subst ht
          exact keyFields_read hOne p
        | 2, ht => by
          injection ht with ht
          subst ht
          exact keyFields_read (.inl rfl) p
        | _ + 3, ht => by injection ht

/-- The first variant of a `Cow<[u8]>` holds a shared reference. -/
theorem byteCow_eq {ty : MirTy} (h : isByteCow ty = true) :
    ∃ l l1 pt vs, ty = .adtEnum l (.struct_ l1 [.ref .shared pt] :: vs) := by
  cases ty with
  | adtEnum l vs =>
    cases vs with
    | nil => injection h
    | cons v vs =>
      cases v with
      | struct_ l1 fs =>
        cases fs with
        | nil => injection h
        | cons a fs =>
          cases a with
          | ref mu pt =>
            cases mu with
            | «mut» => injection h
            | shared =>
              cases pt with
              | slice e =>
                cases e with
                | int w s =>
                  cases w with
                  | i8 =>
                    cases s with
                    | true => injection h
                    | false =>
                      cases fs with
                      | nil => exact ⟨l, l1, _, vs, rfl⟩
                      | cons _ _ => injection h
                  | _ => injection h
                | _ => injection h
              | _ => injection h
          | _ => injection h
      | _ => injection h
  | _ => injection h

/-- A `Cow` that borrows its bytes. -/
theorem cowSpans_read {pt : MirTy} (h : isByteCow pt = true) (p : Val) :
    AllRead (refAccessSpans pt (.adtVal 0 p)) :=
  match byteCow_eq h with
  | ⟨_, l1, t, _, hE⟩ => by
    subst hE
    change AllRead (refAccessSpans (.struct_ l1 [.ref .shared t]) p)
    exact keyFields_read (.inr ⟨t, rfl⟩) p

/-- Fields that hold shared references. -/
theorem sharedFields_read : ∀ (pts : List MirTy) (vs : List Val),
    AllRead (refAccessSpansList (pts.map (.ref .shared)) vs)
  | [], [] | [], _ :: _ | _ :: _, [] => allRead_nil
  | pt :: pts, v :: vs =>
    (sharedRef_read pt v).append (sharedFields_read pts vs)

/-- A stored pair of byte slices holds two shared references. -/
theorem bytePair_eq {ty : MirTy} (h : isBytePairV2 ty = true) :
    ∃ (l : StructLayout) (pts : List MirTy),
      ty = .struct_ l (pts.map (.ref .shared)) := by
  induction ty using isBytePairV2.fun_cases with
  | case1 id offsets => exact ⟨_, [_, _], rfl⟩
  | case2 ty hNe => rw [isBytePairV2.eq_2 ty hNe] at h; injection h

/-- The bytes that the elements of a buffer borrow are only read. -/
theorem elemSpans_read (elem : MirTy) (vs : List Val) :
    AllRead (borrowedElementSpansV2 elem vs) := by
  unfold borrowedElementSpansV2
  induction hp : isBytePairV2 elem with
  | true =>
    exact match bytePair_eq hp with
    | ⟨l, pts, h⟩ => by
      subst h
      refine collect_read (fun v => ?_) vs
      cases v with
      | tuple vs => exact sharedFields_read pts vs
      | _ => exact allRead_nil
  | false =>
    induction hc : isByteCow elem with
    | false => exact allRead_nil
    | true =>
      refine collect_read (fun v => ?_) vs
      cases v with
      | adtVal i p =>
        exact match i with
        | 0 => cowSpans_read hc p
        | _ + 1 => allRead_nil
      | _ => exact allRead_nil

theorem enterBuf_read {m : MemoryState} {f : Bool → MirTy → Val → List Span}
    (hf : ReadWalk f) (inHeap : Bool) (elem : MirTy) (p : PtrVal)
    (cap len : UInt64) :
    AllRead (nestedOwnedEnterBufSpansV2 m f inHeap false elem p cap len) := by
  have hOwn : AllRead (if inHeap then
      ownedBufAccessSpansWithMut false elem p cap else []) := by
    induction inHeap with
    | true => exact ownedBuf_read elem p cap
    | false => exact allRead_nil
  unfold nestedOwnedEnterBufSpansV2
  dsimp only
  induction tyHasHeapHandleV2 elem with
  | false => exact hOwn
  | true =>
    induction heapElemsOfV2 m elem p len.toNat with
    | error k => exact hOwn
    | ok vs =>
      refine (hOwn.append ?_).append (collect_read (hf elem) vs)
      induction inHeap with
      | true => exact allRead_nil
      | false => exact elemSpans_read elem vs

/-- The two sentinel positions carry no key. Before and after a key,
the active variant borrows that key through a shared slice. -/
theorem positionSpans_read {pt : MirTy} (h : isCursorPosition pt = true) (v : Val) :
    AllRead (refAccessSpans pt v) := by
  have borrowed : isBorrowedRangeEnum pt = true := by
    induction pt using isCursorPosition.fun_cases with
    | case1 => exact h
    | case2 t other => rw [isCursorPosition.eq_2 _ other] at h; injection h
  induction pt using isBorrowedRangeEnum.fun_cases with
  | case1 =>
    refine enum_read (fun i t p ht => ?_) v
    exact match i, ht with
    | 0, ht | 1, ht => by
      injection ht with ht
      subst ht
      exact keyFields_read (.inl rfl) p
    | 2, ht | 3, ht => by
      injection ht with ht
      subst ht
      exact keyFields_read (.inr ⟨_, rfl⟩) p
    | _ + 4, ht => by injection ht
  | case2 _ _ _ payload =>
    exact match boundPayload_eq payload with
    | ⟨_, _, _, _, e⟩ => by subst e; injection h
  | case3 t other _ =>
    rw [isBorrowedRangeEnum.eq_2 _ other] at borrowed
    cases hp : boundPayload t with
    | none => rw [hp] at borrowed; injection borrowed
    | some =>
      -- A four-variant position cannot also be a three-variant Bound.
      exact match boundPayload_eq hp with
      | ⟨_, _, _, _, e⟩ => by subst e; injection h

/-- An optional cursor contains only a shared cursor reference. -/
theorem cursorSpans_read {pt : MirTy} (h : isCursorOption pt = true) (v : Val) :
    AllRead (refAccessSpans pt v) := by
  induction pt using cursorOptionTargetV2.fun_cases with
  | case1 | case2 =>
    refine enum_read (fun i t p ht => ?_) v
    exact match i, ht with
    | 0, ht => by
      injection ht with ht
      subst ht
      exact keyFields_read (.inl rfl) p
    | 1, ht => by
      injection ht with ht
      subst ht
      exact keyFields_read (.inr ⟨_, rfl⟩) p
    | _ + 2, ht => by injection ht
  | case3 t other =>
    rw [isCursorOption, cursorOptionTargetV2.eq_2 _ other] at h
    injection h

theorem borrowedSpans_read {pt : MirTy}
    (h : (isBorrowedKey pt || isBorrowedBound pt ||
      isCursorPosition pt || isCursorOption pt) = true) (v : Val) :
    AllRead (refAccessSpans pt v) := by
  induction (bool_or_eq_true_iff _ _).mp h with
  | inr h => exact cursorSpans_read h v
  | inl h =>
    induction (bool_or_eq_true_iff _ _).mp h with
    | inr h => exact positionSpans_read h v
    | inl h => exact keySpans_read h v

theorem refSpans_read {m : MemoryState} {f : Bool → MirTy → Val → List Span}
    (hf : ReadWalk f) {isMut : Bool} {mu : Mutability}
    (hmu : (isMut && Mutability.beq mu .mut) = false) (pt : MirTy) (v : Val) :
    AllRead (nestedOwnedRefSpansV2 m f isMut mu pt v) := by
  have hVal : ∀ u : Val, AllRead
      (if isBorrowedKey pt || isBorrowedBound pt ||
          isCursorPosition pt || isCursorOption pt then
        refAccessSpans pt u ++ f (isMut && Mutability.beq mu .mut) pt u
      else match isByteCow pt, u with
        | true, .adtVal 0 _ => refAccessSpans pt u
        | _, _ => f (isMut && Mutability.beq mu .mut) pt u) := by
    intro u
    rw [hmu]
    induction hk : (isBorrowedKey pt || isBorrowedBound pt ||
      isCursorPosition pt || isCursorOption pt) with
    | true => exact (borrowedSpans_read hk u).append (hf pt u)
    | false =>
      induction hc : isByteCow pt with
      | false => cases u <;> exact hf pt _
      | true =>
        cases u with
        | adtVal i p =>
          exact match i with
          | 0 => cowSpans_read hc p
          | _ + 1 => hf pt _
        | _ => exact hf pt _
  have hThin : ∀ p : PtrVal, AllRead
      (if !tyHasHeapHandleV2 pt && !isBorrowedKey pt && !isBorrowedBound pt &&
          !isCursorPosition pt && !isCursorOption pt then
        []
      else
        match layoutOfTyV2 pt, p.allocId with
        | some lay, some aid =>
          match findAllocation aid m.allocations with
          | none => []
          | some a =>
            match decodeValV2 profileV2TargetEndian pt
                ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
            | .ok (some decVal) =>
              if isBorrowedKey pt || isBorrowedBound pt ||
                  isCursorPosition pt || isCursorOption pt then
                refAccessSpans pt decVal ++
                  f (isMut && Mutability.beq mu .mut) pt decVal
              else match isByteCow pt, decVal with
                | true, .adtVal 0 _ => refAccessSpans pt decVal
                | _, _ => f (isMut && Mutability.beq mu .mut) pt decVal
            | _ => []
        | _, _ => []) := by
    intro p
    induction (!tyHasHeapHandleV2 pt && !isBorrowedKey pt &&
      !isBorrowedBound pt && !isCursorPosition pt && !isCursorOption pt) with
    | true => exact allRead_nil
    | false =>
      induction layoutOfTyV2 pt with
      | none => exact allRead_nil
      | some lay =>
        induction p.allocId with
        | none => exact allRead_nil
        | some aid =>
          dsimp only
          induction findAllocation aid m.allocations with
          | none => exact allRead_nil
          | some a =>
            dsimp only
            induction decodeValV2 profileV2TargetEndian pt
                ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
            | error k => exact allRead_nil
            | ok o =>
              induction o with
              | none => exact allRead_nil
              | some u => exact hVal u
  have hSlice : ∀ (elem : MirTy) (p : PtrVal) (len : UInt64), AllRead
      (if !tyHasHeapHandleV2 elem || Nat.beq len.toNat 0 then []
      else
        match layoutOfTyV2 elem, p.allocId with
        | some lay, some aid =>
          if Nat.beq lay.size 0 then []
          else
            match findAllocation aid m.allocations with
            | none => []
            | some a =>
              match decodeElemsV2 elem a.bytes lay.size
                  p.offsetBytes.toNat len.toNat with
              | .error _ => []
              | .ok vs =>
                borrowedElementSpansV2 elem vs ++ collectValSpansV2
                  (f (isMut && Mutability.beq mu .mut) elem) vs
        | _, _ => []) := by
    intro elem p len
    induction (!tyHasHeapHandleV2 elem || Nat.beq len.toNat 0) with
    | true => exact allRead_nil
    | false =>
      induction layoutOfTyV2 elem with
      | none => exact allRead_nil
      | some lay =>
        induction p.allocId with
        | none => exact allRead_nil
        | some aid =>
          dsimp only
          induction Nat.beq lay.size 0 with
          | true => exact allRead_nil
          | false =>
            induction findAllocation aid m.allocations with
            | none => exact allRead_nil
            | some a =>
              dsimp only
              induction decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
                  len.toNat with
              | error k => exact allRead_nil
              | ok vs =>
                dsimp only
                rw [hmu]
                exact (elemSpans_read elem vs).append
                  (collect_read (hf elem) vs)
  cases v with
  | ptr p => cases pt <;> exact hThin p
  | slicePtr p len =>
    cases pt with
    | slice elem => exact hSlice elem p len
    | _ => exact allRead_nil
  | _ => cases pt <;> exact allRead_nil

/-- Spans behind a reference that only gives shared access. -/
theorem allRead_narrowed :
    ∀ xs : List Span, AllRead (xs.map fun s => (false && s.1, s.2))
  | [] => allRead_nil
  | _ :: xs => (allRead_one rfl).append (allRead_narrowed xs)

section
variable {m : MemoryState} {f : Bool → MirTy → Val → List Span}

/-- The ownership walk from a reference that only gives shared access, if the
walks from the place behind it do. -/
theorem refWalk_read (hf : ReadWalk f) {isMut : Bool} {mu : Mutability}
    (hmu : (isMut && Mutability.beq mu .mut) = false) (inHeap : Bool)
    (self : Option (Nat × MirTy)) (pt : MirTy) (v : Val)
    (ih : ∀ v, AllRead (nestedOwnedWalkSpansV2 m f true false none pt v)) :
    AllRead (nestedOwnedWalkSpansV2 m f inHeap isMut self (.ref mu pt) v) := by
  have hEq : nestedOwnedWalkSpansV2 m f inHeap isMut self (.ref mu pt) v =
      if isRefHolderTyV2 pt && !isBorrowedKey pt then
        match v with
        | .ptr p =>
          match loadRefHolderV2 m false pt p with
          | .ok (_, pv) =>
            (refAccessSpans pt pv).map (fun s =>
                (isMut && Mutability.beq mu .mut && s.1, s.2)) ++
              nestedOwnedWalkSpansV2 m f true
                (isMut && Mutability.beq mu .mut) none pt pv
          | .error _ => []
        | _ => []
      else nestedOwnedRefSpansV2 m f isMut mu pt v := by cases v <;> rfl
  rw [hEq, hmu]
  induction isRefHolderTyV2 pt && !isBorrowedKey pt with
  | false => exact refSpans_read hf hmu pt v
  | true =>
    cases v with
    | ptr p =>
      dsimp only
      induction loadRefHolderV2 m false pt p with
      | error k => exact allRead_nil
      | ok q => exact (allRead_narrowed _).append (ih q.2)
    | _ => exact allRead_nil

mutual
  /-- The ownership walk below a shared reference reads only. -/
  theorem walk_read (hf : ReadWalk f) (inHeap : Bool)
      (self : Option (Nat × MirTy)) : ∀ (ty : MirTy) (v : Val),
      AllRead (nestedOwnedWalkSpansV2 m f inHeap false self ty v)
    | .recAdt j defn, v => by
      have h := walk_read hf inHeap (some (j, defn)) defn v
      cases v <;> exact h
    | .vec e, v => by
      cases v with
      | vec p cap len =>
        change AllRead (match recResolveV2 self e with
          | none => []
          | some e' =>
            nestedOwnedEnterBufSpansV2 m f inHeap false e' p cap len)
        induction recResolveV2 self e with
        | none => exact allRead_nil
        | some e' => exact enterBuf_read hf inHeap e' p cap len
      | _ => exact allRead_nil
    | .box pt, v => by
      have hOne : ∀ p, AllRead (match recResolveV2 self pt with
          | none => []
          | some pt' =>
            if isUnsizedTy pt' then []
            else nestedOwnedEnterBufSpansV2 m f inHeap false pt' p 1 1) := by
        intro p
        induction recResolveV2 self pt with
        | none => exact allRead_nil
        | some e' =>
          dsimp only
          induction isUnsizedTy e' with
          | true => exact allRead_nil
          | false => exact enterBuf_read hf inHeap e' p 1 1
      cases v with
      | boxPtr p l =>
        induction l with
        | none => cases pt <;> exact hOne p
        | some len =>
          cases pt with
          | slice e =>
            change AllRead (match recResolveV2 self e with
              | none => []
              | some e' =>
                nestedOwnedEnterBufSpansV2 m f inHeap false e' p len len)
            induction recResolveV2 self e with
            | none => exact allRead_nil
            | some e' => exact enterBuf_read hf inHeap e' p len len
          | _ => exact allRead_nil
      | _ => cases pt <;> exact allRead_nil
    | .ref mu pt, v =>
      refWalk_read hf (isMut := false) (mu := mu) rfl inHeap self pt v
        (walk_read hf true none pt)
    | .struct_ l fs, v => by
      cases v with
      | tuple vs => exact walkList_read hf inHeap self fs vs
      | _ => exact allRead_nil
    | .tuple fs, v => by
      cases v with
      | tuple vs => exact walkList_read hf inHeap self fs vs
      | _ => exact allRead_nil
    | .option ty, v => by
      cases v with
      | optionVal o =>
        induction o with
        | none => exact allRead_nil
        | some v => exact walk_read hf inHeap self ty v
      | _ => exact allRead_nil
    | .array ty n, v => by
      cases v with
      | array vs =>
        exact collect_read (fun v => walk_read hf inHeap self ty v) vs
      | _ => exact allRead_nil
    | .adtEnum l vs, v => by
      cases v with
      | adtVal i p => exact walkNth_read hf inHeap self p vs i
      | _ => exact allRead_nil
    | .bool, v | .int _ _, v | .unit, v | .never, v | .char, v | .ordering, v
    | .enum _, v | .rawPtr _ _, v | .slice _, v | .str, v | .rangeTo _, v
    | .rangeFrom _, v | .range _, v | .union_ _ _, v | .recSelf _, v
    | .nonZero _ _, v | .float _, v | .dynTrait _, v | .dynMetadata _, v
    | .fmtFormatter, v | .simd _ _ _, v | .fnDef _, v | .fnPtr _, v
    | .atomic _, v | .unsafeCell _, v | .opaqueBoxedError, v
    | .opaquePanicLocation, v | .opaqueHandle _, v | .unsupported, v => by
      cases v <;> exact allRead_nil

  /-- `walk_read` for the fields of a tuple or struct. -/
  theorem walkList_read (hf : ReadWalk f) (inHeap : Bool)
      (self : Option (Nat × MirTy)) : ∀ (tys : List MirTy) (vs : List Val),
      AllRead (nestedOwnedWalkSpansListV2 m f inHeap false self tys vs)
    | [], [] => allRead_nil
    | [], _ :: _ => allRead_nil
    | _ :: _, [] => allRead_nil
    | ty :: tys, v :: vs =>
      (walk_read hf inHeap self ty v).append
        (walkList_read hf inHeap self tys vs)

  /-- `walk_read` for the payload of an enum. -/
  theorem walkNth_read (hf : ReadWalk f) (inHeap : Bool)
      (self : Option (Nat × MirTy)) (p : Val) : ∀ (tys : List MirTy) (i : Nat),
      AllRead (nestedOwnedWalkSpansNthV2 m f inHeap false self p i tys)
    | [], 0 => allRead_nil
    | [], _ + 1 => allRead_nil
    | ty :: _, 0 => walk_read hf inHeap self ty p
    | _ :: tys, i + 1 => walkNth_read hf inHeap self p tys i
end

end

theorem spansAt_read (m : MemoryState) : ∀ (fuel : Nat) (inHeap : Bool),
    ReadWalk (nestedOwnedSpansAtV2 m fuel inHeap)
  | 0, _, _, _ => allRead_nil
  | fuel + 1, inHeap, ty, v =>
    walk_read (spansAt_read m fuel true) inHeap none ty v

/-! ## Shared arguments -/

/-- Types whose values reach memory only through shared references, up to
nesting depth `n`. -/
@[expose] noncomputable def sharedAt : Nat → MirTy → Bool
  | 0, _ => false
  | n + 1, ty =>
    match ty with
    | .bool | .int _ _ | .unit | .char | .ordering => true
    | .array (.int _ _) _ => true
    | .range (.int .isize false) => true
    | .ref .shared _ => true
    | .struct_ _ fs => fs.all (sharedAt n)
    | .tuple fs => fs.all (sharedAt n)
    | .option ty => sharedAt n ty
    | _ => false

/-- `sharedAt` for each type, at the depth that the checker supports. -/
@[expose] noncomputable def isSharedTys (tys : List MirTy) : Bool :=
  tys.all (sharedAt tyDepth)

theorem array_read (w : IntWidth) (s : Bool) : ∀ vs : List Val,
    AllRead (refAccessSpansArray (.int w s) vs)
  | [] => allRead_nil
  | v :: vs => by
    unfold refAccessSpansArray
    refine AllRead.append ?_ (array_read w s vs)
    cases v <;> exact allRead_nil

/-- `AllRead` for the references in a value and for what they own. -/
structure SharedRead (m : MemoryState) (k : Nat) (ty : MirTy) (v : Val) :
    Prop where
  refs : AllRead (refAccessSpans ty v)
  owned : AllRead (nestedOwnedWalkSpansV2 m (nestedOwnedSpansAtV2 m k true)
    false true none ty v)

/-- `SharedRead` for lists. -/
structure SharedReadList (m : MemoryState) (k : Nat) (tys : List MirTy)
    (vs : List Val) : Prop where
  refs : AllRead (refAccessSpansList tys vs)
  owned : AllRead (nestedOwnedWalkSpansListV2 m (nestedOwnedSpansAtV2 m k true)
    false true none tys vs)

theorem sharedList_read {m : MemoryState} {k : Nat} {p : MirTy → Bool}
    (hp : ∀ (ty : MirTy) (v : Val), p ty = true → SharedRead m k ty v) :
    ∀ (tys : List MirTy) (vs : List Val), tys.all p = true →
      SharedReadList m k tys vs
  | [], [], _ => ⟨allRead_nil, allRead_nil⟩
  | [], _ :: _, _ => ⟨allRead_nil, allRead_nil⟩
  | _ :: _, [], _ => ⟨allRead_nil, allRead_nil⟩
  | ty :: tys, v :: vs, h =>
    have h1 := hp ty v (bool_and_left h)
    have h2 := sharedList_read hp tys vs (bool_and_right h)
    ⟨h1.refs.append h2.refs, h1.owned.append h2.owned⟩

/-- Shared arguments are only read. -/
theorem shared_read (m : MemoryState) (k : Nat) : ∀ (n : Nat) (ty : MirTy)
    (v : Val), sharedAt n ty = true → SharedRead m k ty v := by
  intro n
  induction n with
  | zero => intro ty v h; injection h
  | succ n ih =>
    intro ty v h
    cases ty with
    | bool | int _ _ | unit | char | ordering | range _ =>
      cases v <;> exact ⟨allRead_nil, allRead_nil⟩
    | array e _ =>
      cases e with
      | int w s =>
        cases v with
        | array vs =>
          refine ⟨array_read w s vs, collect_read (fun v => ?_) vs⟩
          cases v <;> exact allRead_nil
        | _ => exact ⟨allRead_nil, allRead_nil⟩
      | _ => injection h
    | ref mu pt =>
      induction mu with
      | «mut» => injection h
      | shared =>
        exact ⟨sharedRef_read pt v, refWalk_read (spansAt_read m k true)
          (isMut := true) (mu := .shared) rfl false none pt v
          (walk_read (spansAt_read m k true) true none pt)⟩
    | struct_ l fs =>
      cases v with
      | tuple vs =>
        have h := sharedList_read ih fs vs h
        exact ⟨h.refs, h.owned⟩
      | _ => exact ⟨allRead_nil, allRead_nil⟩
    | tuple fs =>
      cases v with
      | tuple vs =>
        have h := sharedList_read ih fs vs h
        exact ⟨h.refs, h.owned⟩
      | _ => exact ⟨allRead_nil, allRead_nil⟩
    | option ty =>
      cases v with
      | optionVal o =>
        induction o with
        | none => exact ⟨allRead_nil, allRead_nil⟩
        | some v =>
          have h := ih ty v h
          exact ⟨h.refs, h.owned⟩
      | _ => exact ⟨allRead_nil, allRead_nil⟩
    | _ => injection h

private theorem editBorrow_read (m : MemoryState) (pt : MirTy) (p : PtrVal) :
    AllRead (editBorrowSpansV2 m false .shared pt p) := by
  induction pt using editBorrowSpansV2.fun_cases m false .shared p with
  | case1 l a b c d state e f g aid found t w h v work x y z _ load =>
    rw [editBorrowSpansV2.eq_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ found, load]
    exact spansAt_read m (m.allocations.length + 2) true state work
  | case2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ impossible
  | case3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ impossible =>
    exact False.elim (impossible rfl)
  | case4 l a b c d state e f g aid found _ =>
    rw [editBorrowSpansV2.eq_1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ found]
    cases loadNonemptySlotV2 m (.struct_ l [a, b, c, d, state, e, f, g])
        ⟨aid, p.offsetBytes.toNat⟩ with
    | error => exact allRead_nil
    | ok opt =>
      cases opt with
      | none => exact allRead_nil
      | some v =>
        cases v with
        | tuple vs =>
          exact match vs with
          | [_, _, _, _, work, _, _, _] =>
              spansAt_read m (m.allocations.length + 2) true state work
          | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
          | [_, _, _, _, _, _] | [_, _, _, _, _, _, _]
          | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => allRead_nil
        | _ => exact allRead_nil
  | case5 pt other =>
    rw [editBorrowSpansV2.eq_2 _ _ _ _ _ other]
    exact allRead_nil

/-- A shared borrow of an edit cursor contributes only read spans from
its owned state. A callback environment wrapping an exclusive cursor
cannot be a shared argument. -/
theorem edit_read (m : MemoryState) {ty : MirTy} (v : Val) {xs : List Span}
    (shared : sharedAt tyDepth ty = true) (ok : editSpansV2 m ty v = some xs) :
    AllRead xs := by
  induction ty, v using editSpansV2.fun_cases with
  | case1 mu pt p receiver =>
    cases mu with
    | «mut» => injection shared
    | shared =>
      rw [editSpansV2.eq_1, ite_eq_left receiver] at ok
      injection ok with eq
      subst eq
      exact editBorrow_read m pt p
  | case2 mu pt p other =>
    rw [editSpansV2.eq_1, ite_eq_right other] at ok
    injection ok
  | case3 | case4 => injection shared
  | case5 ty v h₁ h₂ =>
    rw [editSpansV2.eq_3 _ _ _ h₁ h₂] at ok
    injection ok

theorem sharedNested_read (m : MemoryState) : ∀ (tys : List MirTy)
    (vs : List Val), isSharedTys tys = true →
      AllRead (nestedOwnedAccessSpansList m tys vs)
  | [], [], _ => allRead_nil
  | [], _ :: _, _ => allRead_nil
  | _ :: _, [], _ => allRead_nil
  | ty :: tys, v :: vs, h => by
    refine AllRead.append ?_ (sharedNested_read m tys vs (bool_and_right h))
    unfold nestedOwnedAccessSpans
    induction tyHasNestedHeapHandleV2 ty with
    | false => exact allRead_nil
    | true =>
      induction he : editSpansV2 (entryMemoryWithCaller ⟨m.allocations⟩) ty v with
      | some _ => exact edit_read _ v (bool_and_left h) he
      | none =>
        exact (shared_read m (m.allocations.length + 1) tyDepth ty v
          (bool_and_left h)).owned

/-- Shared arguments do not conflict. -/
theorem shared_disjoint (m : MemoryState) {tys : List MirTy} (vs : List Val)
    (h : isSharedTys tys = true) (hNo : tys.any isByteViewRefV2 = false) :
    spansPairwiseDisjoint (valueAccessSpansList m tys vs) = true := by
  rw [valueSpans_plain hNo]
  refine disjoint_of_read ?_
  have h1 := (sharedList_read (shared_read m 0 tyDepth) tys vs h).refs
  unfold plainSpansList
  induction tyListHasNestedHeapHandleV2 tys with
  | false => exact h1
  | true => exact (sharedNested_read m tys vs h).append h1

end Anneal.AutoV2

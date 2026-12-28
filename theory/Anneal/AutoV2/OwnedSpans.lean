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
public import Anneal.AutoV2.Buffer
public import Anneal.AutoV2.Owned
public import Anneal.AutoV2.Spans

public section

/-!
# Access spans of owned memory (`Anneal.AutoV2.OwnedSpans`)

A call checks that the buffers which its arguments reach do not overlap.
`owned_spanned` shows this for the buffers of one value: they lie in the
allocations that the ownership walk enters, and it enters each only once.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

theorem disjoint_of_ne {a b : Span} (h : a.2.1 ≠ b.2.1) :
    spanDisjoint a b = true := by
  exact match a, b, h with
  | (m1, id1, s1, n1), (m2, id2, s2, n2), h => by
    have hb : Nat.beq id1 id2 = false := by
      cases hb : Nat.beq id1 id2 with
      | false => rfl
      | true => exact absurd (nat_eq_of_beq hb) h
    unfold spanDisjoint
    dsimp only
    rw [hb]
    cases (!(m1 || m2) || Nat.beq n1 0 || Nat.beq n2 0) <;> rfl

theorem disjointWith_of_ne {a : Span} : ∀ {xs : List Span},
    (∀ s, s ∈ xs → a.2.1 ≠ s.2.1) → spanDisjointWith a xs = true
  | [], _ => rfl
  | b :: xs, h => by
    unfold spanDisjointWith
    rw [disjoint_of_ne (h b (.head _)),
      disjointWith_of_ne (xs := xs) (fun s hs => h s (.tail _ hs))]
    rfl

theorem disjointWith_append {a : Span} : ∀ {xs ys : List Span},
    spanDisjointWith a xs = true → spanDisjointWith a ys = true →
      spanDisjointWith a (xs ++ ys) = true
  | [], _, _, h => h
  | b :: xs, ys, h1, h2 => by
    have h1' : (spanDisjoint a b && spanDisjointWith a xs) = true := h1
    change (spanDisjoint a b && spanDisjointWith a (xs ++ ys)) = true
    rw [bool_and_left h1', disjointWith_append (bool_and_right h1') h2]
    rfl

theorem disjoint_append : ∀ {xs ys : List Span},
    spansPairwiseDisjoint xs = true → spansPairwiseDisjoint ys = true →
      (∀ a b, a ∈ xs → b ∈ ys → a.2.1 ≠ b.2.1) →
      spansPairwiseDisjoint (xs ++ ys) = true
  | [], _, _, h, _ => h
  | a :: xs, ys, h1, h2, h => by
    have h1' : (spanDisjointWith a xs && spansPairwiseDisjoint xs) = true := h1
    change (spanDisjointWith a (xs ++ ys) &&
      spansPairwiseDisjoint (xs ++ ys)) = true
    rw [disjointWith_append (bool_and_left h1')
        (disjointWith_of_ne (fun b hb => h a b (.head _) hb)),
      disjoint_append (bool_and_right h1') h2
        (fun a b ha hb => h a b (.tail _ ha) hb)]
    rfl

/-- The spans `xs` lie in allocations that the walk `f` enters, and do not
overlap. -/
@[expose] def Spanned (f : Walk) (xs : List Span) : Prop :=
  ∀ vis r, f vis = .ok r → (∀ x, x ∈ vis → x ∈ r) ∧
    (∀ s, s ∈ xs → s.2.1 ∈ r ∧ ¬ s.2.1 ∈ vis) ∧
    spansPairwiseDisjoint xs = true

theorem Spanned.fail (k : FaultKind) (xs : List Span) :
    Spanned (fun _ => .error k) xs := fun _ _ h => by injection h

theorem Spanned.none {f : Walk}
    (h : ∀ {vis r : List AllocId}, f vis = .ok r → ∀ x, x ∈ vis → x ∈ r) :
    Spanned f [] := fun _ _ hf =>
  ⟨h hf, fun _ hs => (by cases hs), rfl⟩

theorem Spanned.skip : Spanned .ok [] :=
  .none (fun h x hx => by injection h with h; subst h; exact hx)

theorem Spanned.seq {f g : Walk} {xs ys : List Span} (hf : Spanned f xs)
    (hg : Spanned g ys) : Spanned
      (fun vis => match f vis with
        | .error k => .error k
        | .ok vis' => g vis') (xs ++ ys) := by
  intro vis r h
  dsimp only at h
  cases h1 : f vis with
  | error k => rw [h1] at h; injection h
  | ok r1 =>
    rw [h1] at h
    have hF := hf vis r1 h1
    have hG := hg r1 r h
    refine ⟨fun x hx => hG.1 x (hF.1 x hx), fun s hs => ?_,
      disjoint_append hF.2.2 hG.2.2 (fun a b ha hb he => ?_)⟩
    · induction mem_append_cases hs with
      | inl hs => exact ⟨hG.1 _ (hF.2.1 s hs).1, (hF.2.1 s hs).2⟩
      | inr hs =>
        exact ⟨(hG.2.1 s hs).1, fun hv => (hG.2.1 s hs).2 (hF.1 _ hv)⟩
    · exact (hG.2.1 b hb).2 (he ▸ (hF.2.1 a ha).1)

theorem Spanned.all {c : List AllocId → Val → Except FaultKind (List AllocId)}
    {g : Val → List Span} (h : ∀ v, Spanned (fun vis => c vis v) (g v)) :
    ∀ vs : List Val, Spanned (fun vis => recAllValsV2 c vis vs)
      (collectValSpansV2 g vs)
  | [] => .skip
  | v :: vs => (h v).seq (Spanned.all h vs)

/-- The span of a buffer lies in its allocation. -/
theorem ownedBuf_span {elem : MirTy} {p : PtrVal} {cap : UInt64} {s : Span}
    (h : s ∈ ownedBufAccessSpansWithMut true elem p cap) :
    p.allocId = some s.2.1 := by
  unfold ownedBufAccessSpansWithMut at h
  cases h1 : layoutOfTyV2 elem with
  | none => rw [h1] at h; cases h
  | some lay =>
    cases h2 : p.allocId with
    | none => rw [h1, h2] at h; cases h
    | some b =>
      rw [h1, h2] at h
      dsimp only at h
      cases h3 : Nat.beq (cap.toNat * lay.size) 0 with
      | true => rw [h3] at h; cases h
      | false =>
        rw [h3] at h
        cases h with
        | head => rfl
        | tail _ h => cases h

theorem ownedBuf_disjoint (elem : MirTy) (p : PtrVal) (cap : UInt64) :
    spansPairwiseDisjoint (ownedBufAccessSpansWithMut true elem p cap) =
      true := by
  unfold ownedBufAccessSpansWithMut
  cases layoutOfTyV2 elem with
  | none => rfl
  | some lay =>
    cases p.allocId with
    | none => rfl
    | some b =>
      dsimp only
      cases Nat.beq (cap.toNat * lay.size) 0 <;> rfl

/-- A buffer, and what its elements own. -/
theorem Spanned.enter {m : MemoryState} {mu : Bool}
    {hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    {hs : Bool → MirTy → Val → List Span} {elem : MirTy}
    (h : ∀ v, Spanned (fun vis => hr vis elem v) (hs true elem v))
    (p : PtrVal) (cap len : UInt64) :
    Spanned (fun vis => recEnterBufV2 m mu hr vis elem p cap len)
      (nestedOwnedEnterBufSpansV2 m hs true true elem p cap len) := by
  have hBuf : ∃ xs, nestedOwnedEnterBufSpansV2 m hs true true elem p cap len =
      ownedBufAccessSpansWithMut true elem p cap ++ xs ∧
      Spanned (walkBuf m mu hr elem p cap len) xs := by
    unfold nestedOwnedEnterBufSpansV2 walkBuf
    dsimp only
    cases tyHasHeapHandleV2 elem with
    | false =>
      refine ⟨[], (List.append_nil _).symm, ?_⟩
      cases ownedHeapBufValidInMem m mu elem p cap len with
      | error k => exact .fail k _
      | ok u => exact .skip
    | true =>
      cases heapElemsOfV2 m elem p len.toNat with
      | error k =>
        refine ⟨[], (List.append_nil _).symm, ?_⟩
        cases ownedHeapBufValidInMem m mu elem p cap len with
        | error k => exact .fail k _
        | ok u => exact .fail k _
      | ok vs =>
        refine ⟨_, congrArg (· ++ collectValSpansV2 (hs true elem) vs)
          (List.append_nil _), ?_⟩
        cases ownedHeapBufValidInMem m mu elem p cap len with
        | error k => exact .fail k _
        | ok u => exact .all h vs
  intro vis r hw
  dsimp only at hw
  rw [recEnterBuf_eq] at hw
  exact match hBuf with
  | ⟨xs, hE, hX⟩ => by
    rw [hE]
    unfold enterVis at hw
    cases hp : p.allocId with
    | none =>
      rw [hp] at hw
      have hX' := hX vis r hw
      have hNo : ∀ s, ¬ s ∈ ownedBufAccessSpansWithMut true elem p cap :=
        fun s hs => by
          have := ownedBuf_span hs
          rw [hp] at this
          injection this
      refine ⟨hX'.1, fun s hs => ?_, disjoint_append
        (ownedBuf_disjoint elem p cap) hX'.2.2
        (fun a _ ha _ => absurd ha (hNo a))⟩
      induction mem_append_cases hs with
      | inl hs => exact absurd hs (hNo s)
      | inr hs => exact hX'.2.1 s hs
    | some b =>
      rw [hp] at hw
      dsimp only at hw
      cases hc : allocIdListContains b vis with
      | true => rw [hc] at hw; injection hw
      | false =>
        rw [hc] at hw
        have hX' := hX (b :: vis) r hw
        have hOwn : ∀ s, s ∈ ownedBufAccessSpansWithMut true elem p cap →
            s.2.1 = b := fun s hs => by
          have := ownedBuf_span hs
          rw [hp] at this
          injection this with this
          exact this.symm
        refine ⟨fun x hx => hX'.1 x (.tail _ hx), fun s hs => ?_,
          disjoint_append (ownedBuf_disjoint elem p cap) hX'.2.2
            (fun a c ha hc he => (hX'.2.1 c hc).2
              (by rw [← he, hOwn a ha]; exact .head _))⟩
        induction mem_append_cases hs with
        | inl hs =>
          rw [hOwn s hs]
          exact ⟨hX'.1 b (.head _), not_mem_of_contains_false hc⟩
        | inr hs =>
          exact ⟨(hX'.2.1 s hs).1, fun hv => (hX'.2.1 s hs).2 (.tail _ hv)⟩

/-! ## The walk over a type -/

/-- Types that own memory only through `Vec` and `Box`, up to nesting depth `n`:
no references and no recursive types. -/
@[expose] noncomputable def ownedAt : Nat → MirTy → Bool
  | 0, _ => false
  | n + 1, ty =>
    match ty with
    | .bool | .int _ _ | .unit | .char | .ordering | .enum _ => true
    | .float _ | .nonZero _ _ => true
    | .vec e | .box (.slice e) | .box e | .option e | .array e _ => ownedAt n e
    | .struct_ _ fs | .tuple fs | .adtEnum _ fs => fs.all (ownedAt n)
    | _ => false

section
variable {m : MemoryState} {mu : Bool} {n : Nat}

/-- What `owned_spanned` states for one type. -/
@[expose] def SpanTy (m : MemoryState) (mu : Bool) (ty : MirTy) : Prop :=
  ∀ (j k : Nat) (v : Val), Spanned
    (fun vis => recOwnedWalkV2 m mu (recOwnedValidAtV2 m mu j) none vis ty v)
    (nestedOwnedWalkSpansV2 m (nestedOwnedSpansAtV2 m k true) true true none
      ty v)

/-- The elements of a buffer, with any fuel. -/
theorem SpanTy.elem {ty : MirTy} (h : SpanTy m mu ty) (j k : Nat) (v : Val) :
    Spanned (fun vis => recOwnedValidAtV2 m mu j vis ty v)
      (nestedOwnedSpansAtV2 m k true true ty v) := by
  cases j with
  | zero => exact .fail _ _
  | succ j =>
    cases k with
    | zero =>
      exact .none (validAt_follows (S := fun _ => True) (m := m) (m' := m)
        (mu := mu) (mu' := mu) (fun _ _ _ h => h) id (Nat.le_refl (j + 1))
        ty v (.inl rfl)).grows
    | succ k => exact h j k v

theorem spans_resolve {f : MirTy → Walk} {g : MirTy → List Span} {ty : MirTy}
    (h : Spanned (f ty) (g ty)) : Spanned
      (fun vis => match recResolveV2 none ty with
        | none => .error .unsupported
        | some t => f t vis)
      (match recResolveV2 none ty with
        | none => []
        | some t => g t) := by
  unfold recResolveV2
  dsimp only
  cases recTyWfV2 none ty with
  | false => exact .fail _ _
  | true => exact h

theorem spans_guard {f : Walk} {xs : List Span} (c : Bool) (k : FaultKind)
    (h : Spanned f xs) :
    Spanned (fun vis => if c then .error k else f vis) xs := by
  cases c with
  | true => exact .fail k xs
  | false => exact h

theorem spans_list {p : MirTy → Bool}
    (h : ∀ ty, p ty = true → SpanTy m mu ty) (j k : Nat) :
    ∀ (tys : List MirTy) (vs : List Val), tys.all p = true → Spanned
      (fun vis => recOwnedWalkListV2 m mu (recOwnedValidAtV2 m mu j) none vis
        tys vs)
      (nestedOwnedWalkSpansListV2 m (nestedOwnedSpansAtV2 m k true) true true
        none tys vs)
  | [], [], _ => .skip
  | [], _ :: _, _ => .fail _ _
  | _ :: _, [], _ => .fail _ _
  | ty :: tys, v :: vs, hp => (h ty (bool_and_left hp) j k v).seq
      (spans_list h j k tys vs (bool_and_right hp))

theorem spans_nth {p : MirTy → Bool}
    (h : ∀ ty, p ty = true → SpanTy m mu ty) (j k : Nat) (v : Val) :
    ∀ (i : Nat) (tys : List MirTy), tys.all p = true → Spanned
      (fun vis => recOwnedWalkNthV2 m mu (recOwnedValidAtV2 m mu j) none vis v
        i tys)
      (nestedOwnedWalkSpansNthV2 m (nestedOwnedSpansAtV2 m k true) true true
        none v i tys)
  | 0, [], _ => .fail _ _
  | _ + 1, [], _ => .fail _ _
  | 0, ty :: _, hp => h ty (bool_and_left hp) j k v
  | i + 1, _ :: tys, hp => spans_nth h j k v i tys (bool_and_right hp)

/-- The buffers that a value owns lie in the allocations that the ownership
walk enters, and do not overlap. -/
theorem owned_spanned : ∀ (n : Nat) (ty : MirTy), ownedAt n ty = true →
    SpanTy m mu ty := by
  intro n
  induction n with
  | zero => intro ty h; injection h
  | succ n ih =>
    intro ty h j k v
    cases ty with
    | bool | int _ _ | unit | char | ordering | enum _ | float _
    | nonZero _ _ => cases v <;> exact .skip
    | vec e =>
      cases v with
      | vec p cap len =>
        exact spans_resolve (f := fun t vis =>
            if !Nat.blt cap.toNat isizeMaxBytes then .error .undefined
            else recEnterBufV2 m mu (recOwnedValidAtV2 m mu j) vis t p cap len)
          (g := fun t => nestedOwnedEnterBufSpansV2 m
            (nestedOwnedSpansAtV2 m k true) true true t p cap len)
          (spans_guard _ _ (.enter ((ih e h).elem j k) p cap len))
      | _ => exact .fail _ _
    | box pt =>
      cases v with
      | boxPtr p l =>
        cases l with
        | none =>
          have hThin : ownedAt n pt = true → Spanned
              (fun vis => match recResolveV2 none pt with
                | none => .error .unsupported
                | some t =>
                  if isUnsizedTy t then .error .unsupported
                  else recEnterBufV2 m mu (recOwnedValidAtV2 m mu j) vis t p
                    1 1)
              (match recResolveV2 none pt with
                | none => []
                | some t =>
                  if isUnsizedTy t then []
                  else nestedOwnedEnterBufSpansV2 m
                    (nestedOwnedSpansAtV2 m k true) true true t p 1 1) := by
            intro hp
            refine spans_resolve (f := fun t vis =>
                if isUnsizedTy t then .error .unsupported
                else recEnterBufV2 m mu (recOwnedValidAtV2 m mu j) vis t p 1 1)
              (g := fun t => if isUnsizedTy t then []
                else nestedOwnedEnterBufSpansV2 m
                  (nestedOwnedSpansAtV2 m k true) true true t p 1 1) ?_
            cases isUnsizedTy pt with
            | true => exact .fail _ _
            | false => exact .enter ((ih pt hp).elem j k) p 1 1
          cases pt with
          | slice e =>
            change Spanned (fun vis => match recResolveV2 none (.slice e) with
              | none => .error .unsupported
              | some t =>
                if isUnsizedTy t then .error .unsupported
                else recEnterBufV2 m mu (recOwnedValidAtV2 m mu j) vis t p 1 1)
              _
            unfold recResolveV2
            dsimp only
            cases recTyWfV2 none (.slice e) <;> exact .fail _ _
          | _ => exact hThin h
        | some len =>
          cases pt with
          | slice e =>
            exact spans_resolve (f := fun t vis =>
                recEnterBufV2 m mu (recOwnedValidAtV2 m mu j) vis t p len len)
              (g := fun t => nestedOwnedEnterBufSpansV2 m
                (nestedOwnedSpansAtV2 m k true) true true t p len len)
              (.enter ((ih e h).elem j k) p len len)
          | _ => exact .fail _ _
      | _ => cases pt <;> exact .fail _ _
    | option e =>
      cases v with
      | optionVal o =>
        cases o with
        | none => exact .skip
        | some v => exact ih e h j k v
      | _ => exact .fail _ _
    | array e c =>
      cases v with
      | array vs =>
        change Spanned (fun vis => match recResolveV2 none e with
          | none => .error .unsupported
          | some _ =>
            if !Nat.beq vs.length c then .error .undefined
            else recAllValsV2 (fun vis' v => recOwnedWalkV2 m mu
              (recOwnedValidAtV2 m mu j) none vis' e v) vis vs) _
        cases recResolveV2 none e with
        | none => exact .fail _ _
        | some _ =>
          exact spans_guard _ _ (.all (fun v => ih e h j k v) vs)
      | _ => exact .fail _ _
    | struct_ l fs =>
      cases v with
      | tuple vs =>
        exact spans_guard (!stringFieldsValidV2 m l fs vs) .undefined
          (spans_list ih j k fs vs h)
      | _ => exact .fail _ _
    | tuple fs =>
      cases v with
      | tuple vs => exact spans_list ih j k fs vs h
      | _ => exact .fail _ _
    | adtEnum l fs =>
      cases v with
      | adtVal i p => exact spans_nth ih j k p i fs h
      | _ => exact .fail _ _
    | _ => injection h

end

/-- `ownedAt` for the depth that the checker supports. -/
@[expose] noncomputable def isOwnedTy (ty : MirTy) : Bool := ownedAt tyDepth ty

end Anneal.AutoV2

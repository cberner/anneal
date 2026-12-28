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
public import Anneal.AutoV2.Buffer

public section

/-!
# Walks over owned memory (`Anneal.AutoV2.Owned`)

A valid reference points to a value whose `Vec`s and `Box`es own valid buffers,
which may own buffers in turn. `recOwnedWalkV2` checks this. It records each
allocation that it enters, and enters none twice.

The checker has no description for most types that own memory. It only has to
know that such a value stays valid. `walk_follows` is the reason: the walk looks
at nothing but the allocations that it enters, so it succeeds in any memory that
still has them, for a shared reference if it does for a `&mut`, and from any
smaller list of entered allocations. The number that the walk gives to an opaque
boxed error is an exception, because it depends on every allocation. The checker
rejects types that own one (`NoErrors`).
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

theorem not_mem_of_contains_false {aid : AllocId} :
    ∀ {vis : List AllocId}, allocIdListContains aid vis = false → ¬ aid ∈ vis
  | [], _, h => by cases h
  | x :: xs, hc, h => by
    have h2 := (bool_or_eq_false_iff _ _).mp hc
    cases h with
    | head =>
      have := h2.1
      rw [nat_beq_refl] at this
      injection this
    | tail _ h => exact not_mem_of_contains_false (vis := xs) h2.2 h

theorem contains_false_of_not_mem {aid : AllocId} :
    ∀ {vis : List AllocId}, ¬ aid ∈ vis → allocIdListContains aid vis = false
  | [], _ => rfl
  | x :: xs, h => by
    refine (bool_or_eq_false_iff _ _).mpr ⟨?_, ?_⟩
    · induction hb : Nat.beq x aid with
      | false => rfl
      | true => exact absurd (nat_eq_of_beq hb ▸ .head _) h
    · exact contains_false_of_not_mem (vis := xs) (fun hm => h (.tail _ hm))

/-! ## Following a walk in another memory -/

/-- A part of the walk: it takes the allocations entered so far, and returns
them with those that it enters. -/
abbrev Walk := List AllocId → Except FaultKind (List AllocId)

/-- A walk from `vis0` to `r0` enters the same allocations as one from `vis` to
`r`. -/
structure SameRun (vis r vis0 r0 : List AllocId) : Prop where
  sub : ∀ x, x ∈ r0 → x ∈ r
  new : ∀ x, x ∈ r0 → x ∈ vis0 ∨ ¬ x ∈ vis
  keep : ∀ x, x ∈ vis0 → x ∈ r0
  all : ∀ x, x ∈ r → x ∈ vis ∨ x ∈ r0

/-- If `f` succeeds, and every allocation that it enters satisfies `S`, then
`f'` succeeds from any smaller list, and enters the same allocations. -/
structure Follows (S : AllocId → Prop) (f f' : Walk) : Prop where
  grows : ∀ {vis r : List AllocId}, f vis = .ok r → ∀ x, x ∈ vis → x ∈ r
  run : ∀ {vis vis0 r : List AllocId}, f vis = .ok r →
    (∀ x, x ∈ vis0 → x ∈ vis) → (∀ x, x ∈ r → x ∈ vis ∨ S x) →
    ∃ r0, f' vis0 = .ok r0 ∧ SameRun vis r vis0 r0

section
variable {S : AllocId → Prop}

theorem Follows.skip : Follows S .ok .ok where
  grows h x hx := by injection h with h; subst h; exact hx
  run {vis vis0 r} h hs _ := by
    injection h with h
    subst h
    exact ⟨vis0, rfl, hs, fun _ hx => .inl hx, fun _ hx => hx,
      fun _ hx => .inl hx⟩

theorem Follows.fail (k : FaultKind) (f' : Walk) :
    Follows S (fun _ => .error k) f' where
  grows h := by injection h
  run h := by injection h

/-- A part that enters one allocation, unless `b` holds. -/
theorem Follows.key {b : Bool} {x : AllocId} {f : Walk}
    (hE : ∀ vis, f vis = if b || allocIdListContains x vis then
      .error .undefined else .ok (x :: vis)) : Follows S f f where
  grows {vis r} h y hy := by
    rw [hE] at h
    revert h
    induction (b || allocIdListContains x vis) with
    | true => intro h; injection h
    | false => intro h; injection h with h; exact h ▸ .tail _ hy
  run {vis vis0 r} h hs _ := by
    rw [hE] at h
    rw [hE]
    revert h
    induction hc : (b || allocIdListContains x vis) with
    | true => intro h; injection h
    | false =>
      intro h
      injection h with h
      subst h
      have hc := (bool_or_eq_false_iff _ _).mp hc
      have hNot := not_mem_of_contains_false hc.2
      rw [hc.1, contains_false_of_not_mem (fun hm => hNot (hs x hm))]
      refine ⟨_, rfl, fun y hy => ?_, fun y hy => ?_,
        fun _ hy => .tail _ hy, fun y hy => ?_⟩
      · cases hy with
        | head => exact .head _
        | tail _ hy => exact .tail _ (hs y hy)
      · cases hy with
        | head => exact .inr hNot
        | tail _ hy => exact .inl hy
      · cases hy with
        | head => exact .inr (.head _)
        | tail _ hy => exact .inl hy

/-- One part after the other. -/
theorem Follows.seq {f f' g g' : Walk} (hf : Follows S f f')
    (hg : Follows S g g') : Follows S
      (fun vis => match f vis with
        | .error k => .error k
        | .ok vis' => g vis')
      (fun vis => match f' vis with
        | .error k => .error k
        | .ok vis' => g' vis') where
  grows {vis r} h x hx := by
    induction h1 : f vis with
    | error k => rw [h1] at h; injection h
    | ok r1 =>
      rw [h1] at h
      exact hg.grows h x (hf.grows h1 x hx)
  run {vis vis0 r} h hs hS := by
    induction h1 : f vis with
    | error k => rw [h1] at h; injection h
    | ok r1 =>
      rw [h1] at h
      exact match hf.run h1 hs (fun x hx => hS x (hg.grows h x hx)) with
      | ⟨r2, h2, hR⟩ => by
        have hS' : ∀ x, x ∈ r → x ∈ r1 ∨ S x := fun x hx => by
          induction hS x hx with
          | inl hx => exact .inl (hf.grows h1 x hx)
          | inr hx => exact .inr hx
        exact match hg.run h hR.sub hS' with
        | ⟨r3, h3, hR'⟩ => by
          refine ⟨r3, ?_, hR'.sub, fun x hx => ?_,
            fun x hx => hR'.keep x (hR.keep x hx), fun x hx => ?_⟩
          · rw [h2]
            exact h3
          · induction hR'.new x hx with
            | inl hx => exact hR.new x hx
            | inr hx => exact .inr (fun hv => hx (hf.grows h1 x hv))
          · induction hR'.all x hx with
            | inl hx =>
              induction hR.all x hx with
              | inl hx => exact .inl hx
              | inr hx => exact .inr (hR'.keep x hx)
            | inr hx => exact .inr hx

/-- One value after the other. -/
theorem Follows.all {c c' : List AllocId → Val →
      Except FaultKind (List AllocId)}
    (h : ∀ v, Follows S (fun vis => c vis v) (fun vis => c' vis v)) :
    ∀ vs : List Val, Follows S (fun vis => recAllValsV2 c vis vs)
      (fun vis => recAllValsV2 c' vis vs)
  | [] => .skip
  | v :: vs => (h v).seq (Follows.all h vs)

end

/-! ## Entering a buffer -/

/-- Allocation `aid` is the same in both memories. -/
@[expose] def SameAt (m m' : MemoryState) (aid : AllocId) : Prop :=
  ∀ a, look m aid = some a → look m' aid = some a

section
variable {m m' : MemoryState} {mu mu' : Bool} {elem : MirTy} {p : PtrVal}

theorem zeroCap_same {al : Nat}
    (hS : ∀ aid, p.allocId = some aid → SameAt m m' aid)
    (h : zeroCapPtrValidInMem m al p = .ok ()) :
    zeroCapPtrValidInMem m' al p = .ok () := by
  unfold zeroCapPtrValidInMem at h
  unfold zeroCapPtrValidInMem
  induction hp : p.allocId with
  | none => rw [hp] at h; exact h
  | some aid =>
    rw [hp] at h
    dsimp only at h
    dsimp only
    induction ha : findAllocation aid m.allocations with
    | none => rw [ha] at h; injection h
    | some a =>
      rw [ha] at h
      have hb : findAllocation aid m'.allocations = some a := hS aid hp a ha
      rw [hb]
      exact h

theorem heapBuf_same {cap len : UInt64}
    (hS : ∀ aid, p.allocId = some aid → SameAt m m' aid)
    (h : heapBufValidInMem m mu elem p cap len = .ok ()) :
    heapBufValidInMem m' mu elem p cap len = .ok () := by
  unfold heapBufValidInMem at h
  unfold heapBufValidInMem
  induction h1 : IntWidth.beq p.width .isize with
  | false => rw [h1] at h; injection h
  | true =>
    rw [h1] at h
    induction h2 : layoutOfTyV2 elem with
    | none => rw [h2] at h; injection h
    | some lay =>
      rw [h2] at h
      dsimp only at h
      dsimp only
      revert h
      induction (!Nat.beq lay.size 0 && !Nat.ble len.toNat cap.toNat) with
      | true => intro h; injection h
      | false =>
        induction (!Nat.blt (cap.toNat * lay.size) isizeMaxBytes) with
        | true => intro h; injection h
        | false =>
          induction Nat.beq lay.size 0 with
          | true =>
            intro h
            change (match zeroCapPtrValidInMem m lay.alignLog2 p with
              | .error k => Except.error k
              | .ok () => _) = _ at h
            change (match zeroCapPtrValidInMem m' lay.alignLog2 p with
              | .error k => Except.error k
              | .ok () => _) = _
            induction h3 : zeroCapPtrValidInMem m lay.alignLog2 p with
            | error k => rw [h3] at h; injection h
            | ok u =>
              rw [h3] at h
              rw [zeroCap_same hS h3]
              exact h
          | false =>
            induction Nat.beq cap.toNat 0 with
            | true => exact zeroCap_same hS
            | false =>
              intro h
              induction hp : p.allocId with
              | none => rw [hp] at h; injection h
              | some aid =>
                rw [hp] at h
                dsimp only at h
                dsimp only
                induction ha : findAllocation aid m.allocations with
                | none => rw [ha] at h; injection h
                | some a =>
                  rw [ha] at h
                  have hb : findAllocation aid m'.allocations = some a :=
                    hS aid hp a ha
                  rw [hb]
                  exact h

/-- A buffer that may be written may also be read. -/
theorem heapBuf_shared {cap len : UInt64}
    (h : heapBufValidInMem m true elem p cap len = .ok ()) :
    heapBufValidInMem m false elem p cap len = .ok () := by
  unfold heapBufValidInMem at h
  unfold heapBufValidInMem
  revert h
  induction (!IntWidth.beq p.width .isize) with
  | true => intro h; injection h
  | false =>
    induction layoutOfTyV2 elem with
    | none => intro h; injection h
    | some lay =>
      dsimp only
      induction (!Nat.beq lay.size 0 && !Nat.ble len.toNat cap.toNat) with
      | true => intro h; injection h
      | false =>
        induction (!Nat.blt (cap.toNat * lay.size) isizeMaxBytes) with
        | true => intro h; injection h
        | false =>
          induction Nat.beq lay.size 0 with
          | true => exact id
          | false =>
            induction Nat.beq cap.toNat 0 with
            | true => exact id
            | false =>
              induction p.allocId with
              | none => exact id
              | some aid =>
                dsimp only
                induction findAllocation aid m.allocations with
                | none => exact id
                | some a =>
                  dsimp only
                  induction (!a.live || !isInBounds a p.offsetBytes.toNat
                      (cap.toNat * lay.size) ||
                      !isAligned a p.offsetBytes.toNat lay.alignLog2) with
                  | true => exact id
                  | false =>
                    induction Mutability.beq a.mutability .mut with
                    | true => exact id
                    | false => intro h; injection h

theorem ownedBuf_same {cap len : UInt64} (hmu : mu' = true → mu = true)
    (hS : ∀ aid, p.allocId = some aid → SameAt m m' aid)
    (h : ownedHeapBufValidInMem m mu elem p cap len = .ok ()) :
    ownedHeapBufValidInMem m' mu' elem p cap len = .ok () := by
  unfold ownedHeapBufValidInMem at h
  unfold ownedHeapBufValidInMem
  induction h1 : heapBufValidInMem m mu elem p cap len with
  | error k => rw [h1] at h; injection h
  | ok u =>
    rw [h1] at h
    have h2 : heapBufValidInMem m' mu' elem p cap len = .ok () := by
      have h3 := heapBuf_same hS h1
      induction mu' with
      | true => rw [hmu rfl] at h3; exact h3
      | false =>
        induction mu with
        | true => exact heapBuf_shared h3
        | false => exact h3
    rw [h2]
    dsimp only at h
    dsimp only
    induction h4 : layoutOfTyV2 elem with
    | none => rw [h4] at h; injection h
    | some lay =>
      rw [h4] at h
      dsimp only at h
      dsimp only
      revert h
      induction (Nat.beq lay.size 0 || Nat.beq cap.toNat 0) with
      | true => exact id
      | false =>
        intro h
        induction hp : p.allocId with
        | none => rw [hp] at h; injection h
        | some aid =>
          rw [hp] at h
          dsimp only at h
          dsimp only
          induction ha : findAllocation aid m.allocations with
          | none => rw [ha] at h; injection h
          | some a =>
            rw [ha] at h
            have hb : findAllocation aid m'.allocations = some a :=
              hS aid hp a ha
            rw [hb]
            exact h

theorem heapElems_same {n : Nat} {vs : List Val}
    (hS : ∀ aid, p.allocId = some aid → SameAt m m' aid)
    (h : heapElemsOfV2 m elem p n = .ok vs) :
    heapElemsOfV2 m' elem p n = .ok vs := by
  unfold heapElemsOfV2 at h
  unfold heapElemsOfV2
  induction h1 : layoutOfTyV2 elem with
  | none => rw [h1] at h; injection h
  | some lay =>
    rw [h1] at h
    dsimp only at h
    dsimp only
    induction hp : p.allocId with
    | none => rw [hp] at h; exact h
    | some aid =>
      rw [hp] at h
      dsimp only at h
      dsimp only
      induction ha : findAllocation aid m.allocations with
      | none => rw [ha] at h; injection h
      | some a =>
        rw [ha] at h
        have hb : findAllocation aid m'.allocations = some a :=
          hS aid hp a ha
        rw [hb]
        exact h

end

/-! ## Types without opaque errors -/

/-- The walk over a value of type `ty` enters no opaque boxed error.
`opaqueErrorStorageOkV2` does not look into atomics. -/
@[expose] def NoErrors (ty : MirTy) : Prop :=
  opaqueErrorStorageOkV2 true ty = true ∧
    tyContainsUnsafeCellOrAtomic ty = false

/-- `NoErrors` for each of `tys`. -/
@[expose] def NoErrorsAll (tys : List MirTy) : Prop :=
  opaqueErrorStorageListOkV2 true tys = true ∧
    tyListContainsUnsafeCellOrAtomic tys = false

mutual
  theorem errors_subst {i : Nat} {r : MirTy}
      (hr : opaqueErrorStorageOkV2 true r = true) :
      ∀ t, opaqueErrorStorageOkV2 true t = true →
        opaqueErrorStorageOkV2 true (substRecSelfV2 i r t) = true
    | .recSelf j, h => by
      change opaqueErrorStorageOkV2 true
        (if Nat.beq j i then r else .recSelf j) = true
      induction Nat.beq j i with
      | true => exact hr
      | false => exact h
    | .ref _ t, h | .rawPtr _ t, h | .box t, h | .vec t, h | .slice t, h
    | .array t _, h | .option t, h | .unsafeCell t, h => errors_subst hr t h
    | .tuple fs, h | .struct_ _ fs, h | .union_ _ fs, h | .adtEnum _ fs, h =>
      errorsAll_subst hr fs h
    | .recAdt _ _, h | .opaqueBoxedError, h | .opaquePanicLocation, h => h
    | .atomic _, _ | .rangeTo _, _ | .rangeFrom _, _ | .range _, _ | .bool, _
    | .int _ _, _ | .nonZero _ _, _ | .float _, _ | .simd _ _ _, _ | .unit, _
    | .never, _ | .char, _ | .str, _ | .ordering, _ | .enum _, _
    | .dynTrait _, _ | .dynMetadata _, _ | .fmtFormatter, _ | .fnDef _, _
    | .fnPtr _, _ | .opaqueHandle _, _ | .unsupported, _ => rfl

  theorem errorsAll_subst {i : Nat} {r : MirTy}
      (hr : opaqueErrorStorageOkV2 true r = true) :
      ∀ ts, opaqueErrorStorageListOkV2 true ts = true →
        opaqueErrorStorageListOkV2 true (substRecSelfListV2 i r ts) = true
    | [], _ => rfl
    | t :: ts, h => (bool_and_iff _ _).mpr ⟨errors_subst hr t (bool_and_left h),
        errorsAll_subst hr ts (bool_and_right h)⟩
end

mutual
  theorem cells_subst {i : Nat} {r : MirTy}
      (hr : tyContainsUnsafeCellOrAtomic r = false) :
      ∀ t, tyContainsUnsafeCellOrAtomic t = false →
        tyContainsUnsafeCellOrAtomic (substRecSelfV2 i r t) = false
    | .recSelf j, h => by
      change tyContainsUnsafeCellOrAtomic
        (if Nat.beq j i then r else .recSelf j) = false
      induction Nat.beq j i with
      | true => exact hr
      | false => exact h
    | .box t, h | .vec t, h | .slice t, h | .array t _, h | .option t, h =>
      cells_subst hr t h
    | .tuple fs, h | .struct_ _ fs, h | .union_ _ fs, h | .adtEnum _ fs, h =>
      cellsAll_subst hr fs h
    | .recAdt _ _, h | .unsafeCell _, h | .atomic _, h => h
    | .ref _ _, _ | .rawPtr _ _, _ | .rangeTo _, _ | .rangeFrom _, _
    | .range _, _ | .bool, _ | .int _ _, _ | .nonZero _ _, _ | .float _, _
    | .simd _ _ _, _ | .unit, _ | .never, _ | .char, _ | .str, _ | .ordering, _
    | .enum _, _ | .dynTrait _, _ | .dynMetadata _, _ | .fmtFormatter, _
    | .fnDef _, _ | .fnPtr _, _ | .opaqueBoxedError, _
    | .opaquePanicLocation, _ | .opaqueHandle _, _ | .unsupported, _ => rfl

  theorem cellsAll_subst {i : Nat} {r : MirTy}
      (hr : tyContainsUnsafeCellOrAtomic r = false) :
      ∀ ts, tyListContainsUnsafeCellOrAtomic ts = false →
        tyListContainsUnsafeCellOrAtomic (substRecSelfListV2 i r ts) = false
    | [], _ => rfl
    | t :: ts, h => by
      have h := (bool_or_eq_false_iff _ _).mp h
      exact (bool_or_eq_false_iff _ _).mpr
        ⟨cells_subst hr t h.1, cellsAll_subst hr ts h.2⟩
end

/-- The innermost recursive type owns no opaque boxed error. -/
@[expose] def SelfOk (self : Option (Nat × MirTy)) : Prop :=
  ∀ i d, self = some (i, d) → NoErrors d

theorem noErrors_resolve {self : Option (Nat × MirTy)} (hs : SelfOk self)
    {t t' : MirTy} (h : recResolveV2 self t = some t') (ht : NoErrors t) :
    NoErrors t' := by
  unfold recResolveV2 at h
  dsimp only at h
  cases self with
  | none =>
    dsimp only at h
    induction hw : recTyWfV2 none t with
    | false => rw [hw] at h; injection h
    | true => rw [hw] at h; injection h with h; exact h ▸ ht
  | some q =>
    cases q with
    | mk i d =>
      dsimp only at h
      induction hw : recTyWfV2 none (substRecSelfV2 i (.recAdt i d) t) with
      | false => rw [hw] at h; injection h
      | true =>
        rw [hw] at h
        injection h with h
        exact h ▸ ⟨errors_subst (r := .recAdt i d) (hs i d rfl).1 t ht.1,
          cells_subst (r := .recAdt i d) (hs i d rfl).2 t ht.2⟩

/-- `recEnterBufV2` after its allocation was recorded. -/
@[expose] noncomputable def walkBuf (m : MemoryState) (mu : Bool)
    (hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (elem : MirTy) (p : PtrVal) (cap len : UInt64) : Walk := fun vis =>
  match ownedHeapBufValidInMem m mu elem p cap len with
  | .error k => .error k
  | .ok () =>
    if !tyHasHeapHandleV2 elem then .ok vis
    else
      match heapElemsOfV2 m elem p len.toNat with
      | .error k => .error k
      | .ok vs => recAllValsV2 (fun vis' v => hr vis' elem v) vis vs

theorem recEnterBuf_eq (m : MemoryState) (mu : Bool)
    (hr : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (vis : List AllocId) (elem : MirTy) (p : PtrVal) (cap len : UInt64) :
    recEnterBufV2 m mu hr vis elem p cap len =
      match enterVis vis p with
      | none => .error .undefined
      | some vis' => walkBuf m mu hr elem p cap len vis' := rfl

section
variable {S : AllocId → Prop} {m m' : MemoryState} {mu mu' : Bool}
  {hr hr' : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}

theorem walkBuf_follows (hmu : mu' = true → mu = true) {elem : MirTy}
    (hf : ∀ v, Follows S (fun vis => hr vis elem v) (fun vis => hr' vis elem v))
    {p : PtrVal} (hS : ∀ aid, p.allocId = some aid → SameAt m m' aid)
    (cap len : UInt64) :
    Follows S (walkBuf m mu hr elem p cap len)
      (walkBuf m' mu' hr' elem p cap len) := by
  unfold walkBuf
  induction h1 : ownedHeapBufValidInMem m mu elem p cap len with
  | error k => exact .fail k _
  | ok u =>
    rw [ownedBuf_same hmu hS h1]
    dsimp only
    induction tyHasHeapHandleV2 elem with
    | false => exact .skip
    | true =>
      induction h2 : heapElemsOfV2 m elem p len.toNat with
      | error k => exact .fail k _
      | ok vs =>
        rw [heapElems_same hS h2]
        exact .all hf vs

/-- The walk enters a buffer. -/
theorem Follows.enter (hS : ∀ aid, S aid → SameAt m m' aid)
    (hmu : mu' = true → mu = true) {elem : MirTy}
    (hf : ∀ v, Follows S (fun vis => hr vis elem v)
      (fun vis => hr' vis elem v)) (p : PtrVal) (cap len : UInt64) :
    Follows S (fun vis => recEnterBufV2 m mu hr vis elem p cap len)
      (fun vis => recEnterBufV2 m' mu' hr' vis elem p cap len) where
  grows {vis r} h x hx := by
    rw [recEnterBuf_eq] at h
    have hG := walkBuf_follows (S := S) (m := m) (m' := m) (mu := mu)
      (mu' := mu) (hr' := hr') id hf (p := p) (fun _ _ _ h => h) cap len
    induction h1 : enterVis vis p with
    | none => rw [h1] at h; injection h
    | some vis' =>
      rw [h1] at h
      refine hG.grows h x ?_
      unfold enterVis at h1
      induction hp : p.allocId with
      | none =>
        rw [hp] at h1
        injection h1 with h1
        subst h1
        exact hx
      | some aid =>
        rw [hp] at h1
        dsimp only at h1
        induction hc : allocIdListContains aid vis with
        | true => rw [hc] at h1; injection h1
        | false =>
          rw [hc] at h1
          injection h1 with h1
          subst h1
          exact .tail _ hx
  run {vis vis0 r} h hs hR := by
    rw [recEnterBuf_eq] at h
    rw [recEnterBuf_eq]
    unfold enterVis at h
    unfold enterVis
    induction hp : p.allocId with
    | none =>
      rw [hp] at h
      exact (walkBuf_follows hmu hf (fun aid ha => by rw [hp] at ha; cases ha)
        cap len).run h hs hR
    | some aid =>
      rw [hp] at h
      dsimp only at h
      dsimp only
      induction hc : allocIdListContains aid vis with
      | true => rw [hc] at h; injection h
      | false =>
        rw [hc] at h
        have hNot := not_mem_of_contains_false hc
        have hW := fun hP => walkBuf_follows (m := m) (m' := m') hmu hf
          (p := p) hP cap len
        have hIn : aid ∈ r :=
          (walkBuf_follows (S := S) (m := m) (m' := m) (mu := mu) (mu' := mu)
            (hr' := hr') id hf (p := p) (fun _ _ _ h => h) cap len).grows
            h aid (.head _)
        have hSa : S aid := by
          induction hR aid hIn with
          | inl h => exact absurd h hNot
          | inr h => exact h
        have hP : ∀ b, p.allocId = some b → SameAt m m' b := by
          intro b hb
          rw [hp] at hb
          injection hb with hb
          subst hb
          exact hS aid hSa
        rw [contains_false_of_not_mem (fun hm => hNot (hs aid hm))]
        exact match (hW hP).run h (vis0 := aid :: vis0)
            (fun x hx => by
              cases hx with
              | head => exact .head _
              | tail _ hx => exact .tail _ (hs x hx))
            (fun x hx => by
              induction hR x hx with
              | inl h => exact .inl (.tail _ h)
              | inr h => exact .inr h) with
        | ⟨r0, h1, hR'⟩ => by
          refine ⟨r0, h1, hR'.sub, fun x hx => ?_,
            fun x hx => hR'.keep x (.tail _ hx), fun x hx => ?_⟩
          · induction hR'.new x hx with
            | inl h =>
              cases h with
              | head => exact .inr hNot
              | tail _ h => exact .inl h
            | inr h => exact .inr (fun hv => h (.tail _ hv))
          · induction hR'.all x hx with
            | inl h =>
              cases h with
              | head => exact .inr (hR'.keep aid (.head _))
              | tail _ h => exact .inl h
            | inr h => exact .inr h

/-! ## The walk -/

theorem resolve_follows {f f' : MirTy → Walk} (o : Option MirTy) :
    (∀ t, o = some t → Follows S (f t) (f' t)) → Follows S
      (fun vis => match o with
        | none => .error .unsupported
        | some t => f t vis)
      (fun vis => match o with
        | none => .error .unsupported
        | some t => f' t vis) := by
  intro h
  cases o with
  | none => exact .fail _ _
  | some t => exact h t rfl

theorem guard_follows {f f' : Walk} (c : Bool) (k : FaultKind)
    (h : Follows S f f') : Follows S
      (fun vis => if c then .error k else f vis)
      (fun vis => if c then .error k else f' vis) := by
  induction c with
  | true => exact .fail k _
  | false => exact h

/-- The number that the walk gives to an opaque boxed error is the same in both
memories, or the walk over a value of type `ty` needs none. `self` is the
innermost recursive type around `ty`. -/
@[expose] def SameErrors (m m' : MemoryState) (self : Option (Nat × MirTy))
    (ty : MirTy) : Prop :=
  m.allocations = m'.allocations ∨ SelfOk self ∧ NoErrors ty

/-- `SameErrors` for each of `tys`. -/
@[expose] def SameErrorsAll (m m' : MemoryState) (self : Option (Nat × MirTy))
    (tys : List MirTy) : Prop :=
  m.allocations = m'.allocations ∨ SelfOk self ∧ NoErrorsAll tys

theorem SameErrorsAll.head {self : Option (Nat × MirTy)} {t : MirTy}
    {ts : List MirTy} (h : SameErrorsAll m m' self (t :: ts)) :
    SameErrors m m' self t := by
  induction h with
  | inl h => exact .inl h
  | inr h =>
    exact .inr ⟨h.1, bool_and_left h.2.1,
      ((bool_or_eq_false_iff _ _).mp h.2.2).1⟩

theorem SameErrorsAll.tail {self : Option (Nat × MirTy)} {t : MirTy}
    {ts : List MirTy} (h : SameErrorsAll m m' self (t :: ts)) :
    SameErrorsAll m m' self ts := by
  induction h with
  | inl h => exact .inl h
  | inr h =>
    exact .inr ⟨h.1, bool_and_right h.2.1,
      ((bool_or_eq_false_iff _ _).mp h.2.2).2⟩

theorem SameErrors.resolve {self : Option (Nat × MirTy)} {t t' : MirTy}
    (h : SameErrors m m' self t) (hr : recResolveV2 self t = some t') :
    SameErrors m m' none t' := by
  induction h with
  | inl h => exact .inl h
  | inr h =>
    exact .inr ⟨fun _ _ h => by injection h, noErrors_resolve h.1 hr h.2⟩

/-- An opaque boxed error gets the same number from equal allocations. -/
theorem box_follows (as : List Allocation) (v : Val) : Follows S
    (fun vis => opaqueBoxFootprintV2 as vis v)
    (fun vis => opaqueBoxFootprintV2 as vis v) := by
  cases v with
  | dynPtr p i =>
    exact .key (b := !checkValV2 (.dynPtr p i) .opaqueBoxedError)
      (fun _ => rfl)
  | _ => exact .fail _ _

theorem strSlice_same {p : PtrVal} {n : UInt64}
    (hS : ∀ aid, p.allocId = some aid → SameAt m m' aid)
    (h : strSliceUtf8InMem m p n = true) :
    strSliceUtf8InMem m' p n = true := by
  unfold strSliceUtf8InMem at h
  unfold strSliceUtf8InMem
  induction hz : Nat.beq n.toNat 0 with
  | true => rfl
  | false =>
    rw [hz] at h
    induction hp : p.allocId with
    | none => rw [hp] at h; injection h
    | some aid =>
      rw [hp] at h
      dsimp only at h
      induction ha : findAllocation aid m.allocations with
      | none => rw [ha] at h; injection h
      | some a =>
        rw [ha] at h
        dsimp only
        rw [show findAllocation aid m'.allocations = some a from hS aid hp a ha]
        exact h

/-- The fields of a `String`. -/
@[expose] noncomputable def isBytesField : List MirTy → Bool
  | [] => false
  | t :: ts => MirTy.beq t (.vec (.int .i8 false)) && ts.isEmpty

/-- The layout of a `String`, whose bytes must be UTF-8. -/
@[expose] def isString (l : StructLayout) : Bool := Nat.beq l.id 8589934592

/-- What `stringFieldsValidV2` checks of the memory that a `String` owns. -/
@[expose] noncomputable def stringBytes (m : MemoryState) : List Val → Bool
  | [.vec p _ n] => strSliceUtf8InMem m p n
  | _ => false

/-- Only the fields of a `String` have a condition on memory. -/
theorem stringFields_eq (m : MemoryState) (l : StructLayout) (fs : List MirTy)
    (vs : List Val) : stringFieldsValidV2 m l fs vs =
      if isString l && isBytesField fs then
        isOwnedStringV2 (.struct_ l fs) && stringBytes m vs
      else true := by
  have hF : ∀ b : Bool, (if (b && false) = true then
      isOwnedStringV2 (.struct_ l fs) && stringBytes m vs else true) = true :=
    fun b => by cases b <;> rfl
  cases fs with
  | nil => exact (hF _).symm
  | cons t ts =>
    cases t with
    | vec e =>
      cases e with
      | int w s =>
        cases w with
        | i8 =>
          cases s with
          | true => exact (hF _).symm
          | false =>
            cases ts with
            | cons _ _ => exact (hF _).symm
            | nil =>
              change (if !isString l then true else
                isOwnedStringV2 (.struct_ l [.vec (.int .i8 false)]) &&
                  stringBytes m vs) = _
              induction isString l <;> rfl
        | _ => exact (hF _).symm
      | _ => exact (hF _).symm
    | _ => exact (hF _).symm

theorem stringFields_other {m : MemoryState} {l : StructLayout}
    {fs : List MirTy} {vs : List Val} (h : isString l = false) :
    stringFieldsValidV2 m l fs vs = true := by
  rw [stringFields_eq, h]
  rfl

theorem isBytesField_eq {fs : List MirTy} (h : isBytesField fs = true) :
    fs = [.vec (.int .i8 false)] := by
  cases fs with
  | nil => injection h
  | cons t ts =>
    cases ts with
    | cons _ _ => injection bool_and_right h
    | nil => rw [mirTy_beq_sound _ _ (bool_and_left h)]

theorem stringFields_same {l : StructLayout} {fs : List MirTy} {vs : List Val}
    (hS : ∀ p cap n, fs = [.vec (.int .i8 false)] → vs = [.vec p cap n] →
      strSliceUtf8InMem m p n = true → strSliceUtf8InMem m' p n = true)
    (h : stringFieldsValidV2 m l fs vs = true) :
    stringFieldsValidV2 m' l fs vs = true := by
  rw [stringFields_eq] at h
  rw [stringFields_eq]
  induction hc : (isString l && isBytesField fs) with
  | false => rfl
  | true =>
    rw [hc] at h
    refine (bool_and_iff _ _).mpr ⟨bool_and_left h, ?_⟩
    have h := bool_and_right h
    cases vs with
    | nil => injection h
    | cons v vs =>
      cases vs with
      | cons _ _ => cases v <;> injection h
      | nil =>
        cases v with
        | vec p cap n =>
          exact hS p cap n (isBytesField_eq (bool_and_right hc)) rfl h
        | _ => injection h

/-- The walk over the buffer of a `String` enters it. -/
theorem string_entered {self : Option (Nat × MirTy)} {vis r : List AllocId}
    {p : PtrVal} {cap n : UInt64} {aid : AllocId}
    (h : recOwnedWalkListV2 m mu hr self vis [.vec (.int .i8 false)]
      [.vec p cap n] = .ok r) (hp : p.allocId = some aid) :
    aid ∈ r ∧ ¬ aid ∈ vis := by
  have hr1 : recResolveV2 self (.int .i8 false) = some (.int .i8 false) := by
    cases self <;> rfl
  change (match (match recResolveV2 self (.int .i8 false) with
      | none => Except.error FaultKind.unsupported
      | some e' =>
        if !Nat.blt cap.toNat isizeMaxBytes then Except.error .undefined
        else recEnterBufV2 m mu hr vis e' p cap n) with
    | .error k => .error k
    | .ok vis' => Except.ok vis') = Except.ok r at h
  rw [hr1] at h
  dsimp only at h
  revert h
  induction (!Nat.blt cap.toNat isizeMaxBytes) with
  | true => intro h; injection h
  | false =>
    intro h
    change (match recEnterBufV2 m mu hr vis (.int .i8 false) p cap n with
      | .error k => .error k
      | .ok vis' => Except.ok vis') = Except.ok r at h
    rw [recEnterBuf_eq] at h
    unfold enterVis at h
    rw [hp] at h
    dsimp only at h
    induction hc : allocIdListContains aid vis with
    | true => rw [hc] at h; injection h
    | false =>
      rw [hc] at h
      refine ⟨?_, not_mem_of_contains_false hc⟩
      change (match walkBuf m mu hr (.int .i8 false) p cap n (aid :: vis) with
        | .error k => .error k
        | .ok vis' => Except.ok vis') = Except.ok r at h
      unfold walkBuf at h
      induction ho : ownedHeapBufValidInMem m mu (.int .i8 false) p cap n with
      | error k => rw [ho] at h; injection h
      | ok u =>
        rw [ho] at h
        injection h with h
        exact h ▸ .head _

/-- The walk over a struct, which may be a `String`. -/
theorem struct_follows (hS : ∀ aid, S aid → SameAt m m' aid)
    (self : Option (Nat × MirTy)) (l : StructLayout) (fs : List MirTy)
    (vs : List Val) (h : Follows S
      (fun vis => recOwnedWalkListV2 m mu hr self vis fs vs)
      (fun vis => recOwnedWalkListV2 m' mu' hr' self vis fs vs)) :
    Follows S
      (fun vis => recOwnedWalkV2 m mu hr self vis (.struct_ l fs) (.tuple vs))
      (fun vis => recOwnedWalkV2 m' mu' hr' self vis (.struct_ l fs)
        (.tuple vs)) := by
  change Follows S
    (fun vis => if !stringFieldsValidV2 m l fs vs then .error .undefined
      else recOwnedWalkListV2 m mu hr self vis fs vs)
    (fun vis => if !stringFieldsValidV2 m' l fs vs then .error .undefined
      else recOwnedWalkListV2 m' mu' hr' self vis fs vs)
  induction hc : stringFieldsValidV2 m l fs vs with
  | false => exact .fail _ _
  | true =>
    refine ⟨h.grows, fun {vis vis0 r} hr1 hs hR => ?_⟩
    have hc' : stringFieldsValidV2 m' l fs vs = true :=
      stringFields_same (fun p cap n hf hv => strSlice_same (fun aid hp => by
        subst hf
        subst hv
        have hIn := string_entered hr1 hp
        induction hR aid hIn.1 with
        | inl h => exact absurd h hIn.2
        | inr h => exact hS aid h)) hc
    rw [hc']
    exact h.run hr1 hs hR

mutual
  /-- The walk succeeds in every memory that still has the allocations that it
  enters. -/
  theorem walk_follows (hS : ∀ aid, S aid → SameAt m m' aid)
      (hmu : mu' = true → mu = true)
      (hf : ∀ e v, SameErrors m m' none e →
        Follows S (fun vis => hr vis e v) (fun vis => hr' vis e v)) :
      ∀ (self : Option (Nat × MirTy)) (ty : MirTy) (v : Val),
        SameErrors m m' self ty →
        Follows S (fun vis => recOwnedWalkV2 m mu hr self vis ty v)
          (fun vis => recOwnedWalkV2 m' mu' hr' self vis ty v)
    | _, .recAdt j defn, v, h =>
      walk_follows hS hmu hf (some (j, defn)) defn v (by
        induction h with
        | inl h => exact .inl h
        | inr h =>
          refine .inr ⟨fun i d he => ?_, h.2⟩
          injection he with he
          injection he with _ hd
          exact hd ▸ h.2)
    | self, .vec e, v, h => by
      cases v with
      | vec p cap len =>
        exact resolve_follows (recResolveV2 self e) (fun t ht =>
          guard_follows (!Nat.blt cap.toNat isizeMaxBytes) .undefined
            (.enter hS hmu (fun v => hf t v (SameErrors.resolve (t := e) h ht))
              p cap len))
      | _ => exact .fail _ _
    | self, .box pt, v, h => by
      cases v with
      | boxPtr p l =>
        have hThin : Follows S
            (fun vis => match recResolveV2 self pt with
              | none => .error .unsupported
              | some t =>
                if isUnsizedTy t then .error .unsupported
                else recEnterBufV2 m mu hr vis t p 1 1)
            (fun vis => match recResolveV2 self pt with
              | none => .error .unsupported
              | some t =>
                if isUnsizedTy t then .error .unsupported
                else recEnterBufV2 m' mu' hr' vis t p 1 1) :=
          resolve_follows (recResolveV2 self pt) (fun t ht =>
            guard_follows (isUnsizedTy t) .unsupported
              (.enter hS hmu
                (fun v => hf t v (SameErrors.resolve (t := pt) h ht)) p 1 1))
        induction l with
        | none => cases pt <;> exact hThin
        | some len =>
          cases pt with
          | slice e =>
            exact resolve_follows (recResolveV2 self e) (fun t ht =>
              .enter hS hmu
                (fun v => hf t v (SameErrors.resolve (t := e) h ht)) p len len)
          | _ => exact .fail _ _
      | _ => cases pt <;> exact .fail _ _
    | self, .struct_ l fs, v, h => by
      cases v with
      | tuple vs =>
        exact struct_follows hS self l fs vs
          (walkList_follows hS hmu hf self fs vs h)
      | _ => exact .fail _ _
    | self, .tuple fs, v, h => by
      cases v with
      | tuple vs => exact walkList_follows hS hmu hf self fs vs h
      | _ => exact .fail _ _
    | self, .option inner, v, h => by
      cases v with
      | optionVal o =>
        induction o with
        | none => exact .skip
        | some v => exact walk_follows hS hmu hf self inner v h
      | _ => exact .fail _ _
    | self, .array elem n, v, h => by
      cases v with
      | array vs =>
        exact resolve_follows (recResolveV2 self elem) (fun _ _ =>
          guard_follows (!Nat.beq vs.length n) .undefined
            (.all (fun v => walk_follows hS hmu hf self elem v h) vs))
      | _ => exact .fail _ _
    | self, .adtEnum _ vs, v, h => by
      cases v with
      | adtVal i p => exact walkNth_follows hS hmu hf self p i vs h
      | _ => exact .fail _ _
    | self, .unsafeCell inner, v, h | self, .atomic inner, v, h =>
      walk_follows hS hmu hf self inner v (by
        induction h with
        | inl h => exact .inl h
        | inr h => injection h.2.2)
    | _, .recSelf _, v, _ => by cases v <;> exact .fail _ _
    | _, .opaqueBoxedError, v, h => by
      induction h with
      | inl h =>
        change Follows S (fun vis => opaqueBoxFootprintV2 m.allocations vis v)
          (fun vis => opaqueBoxFootprintV2 m'.allocations vis v)
        rw [h]
        exact box_follows _ v
      | inr h => injection h.2.1
    | _, .opaquePanicLocation, v, _ => by
      change Follows S
        (fun vis => if checkValV2 v .opaquePanicLocation then .ok vis
          else .error .undefined)
        (fun vis => if checkValV2 v .opaquePanicLocation then .ok vis
          else .error .undefined)
      induction checkValV2 v .opaquePanicLocation with
      | true => exact .skip
      | false => exact .fail _ _
    | _, .opaqueHandle l, v, _ => by
      change Follows S
        (fun vis => if checkValV2 v (.opaqueHandle l) then .ok vis
          else .error .undefined)
        (fun vis => if checkValV2 v (.opaqueHandle l) then .ok vis
          else .error .undefined)
      induction checkValV2 v (.opaqueHandle l) with
      | true => exact .skip
      | false => exact .fail _ _
    | _, .bool, v, _ | _, .int _ _, v, _ | _, .unit, v, _ | _, .never, v, _
    | _, .char, v, _ | _, .ordering, v, _ | _, .enum _, v, _
    | _, .rawPtr _ _, v, _ | _, .ref _ _, v, _ | _, .slice _, v, _
    | _, .str, v, _ | _, .rangeTo _, v, _ | _, .rangeFrom _, v, _
    | _, .range _, v, _ | _, .union_ _ _, v, _ | _, .nonZero _ _, v, _
    | _, .float _, v, _ | _, .dynTrait _, v, _ | _, .dynMetadata _, v, _
    | _, .fmtFormatter, v, _ | _, .simd _ _ _, v, _ | _, .fnDef _, v, _
    | _, .fnPtr _, v, _ | _, .unsupported, v, _ => by
      cases v <;> exact .skip

  /-- `walk_follows` for fields. -/
  theorem walkList_follows (hS : ∀ aid, S aid → SameAt m m' aid)
      (hmu : mu' = true → mu = true)
      (hf : ∀ e v, SameErrors m m' none e →
        Follows S (fun vis => hr vis e v) (fun vis => hr' vis e v)) :
      ∀ (self : Option (Nat × MirTy)) (ts : List MirTy) (vs : List Val),
        SameErrorsAll m m' self ts →
        Follows S (fun vis => recOwnedWalkListV2 m mu hr self vis ts vs)
          (fun vis => recOwnedWalkListV2 m' mu' hr' self vis ts vs)
    | _, [], [], _ => .skip
    | _, [], _ :: _, _ => .fail _ _
    | _, _ :: _, [], _ => .fail _ _
    | self, t :: ts, v :: vs, h => (walk_follows hS hmu hf self t v h.head).seq
        (walkList_follows hS hmu hf self ts vs h.tail)

  /-- `walk_follows` for the payload of an enum. -/
  theorem walkNth_follows (hS : ∀ aid, S aid → SameAt m m' aid)
      (hmu : mu' = true → mu = true)
      (hf : ∀ e v, SameErrors m m' none e →
        Follows S (fun vis => hr vis e v) (fun vis => hr' vis e v)) :
      ∀ (self : Option (Nat × MirTy)) (p : Val) (i : Nat) (ts : List MirTy),
        SameErrorsAll m m' self ts →
        Follows S (fun vis => recOwnedWalkNthV2 m mu hr self vis p i ts)
          (fun vis => recOwnedWalkNthV2 m' mu' hr' self vis p i ts)
    | _, _, 0, [], _ => .fail _ _
    | _, _, _ + 1, [], _ => .fail _ _
    | self, p, 0, t :: _, h => walk_follows hS hmu hf self t p h.head
    | self, p, i + 1, _ :: ts, h => walkNth_follows hS hmu hf self p i ts h.tail
end

end

/-- The walk below the first level of buffers follows if it has no less fuel. -/
theorem validAt_follows {S : AllocId → Prop} {m m' : MemoryState}
    {mu mu' : Bool} (hS : ∀ aid, S aid → SameAt m m' aid)
    (hmu : mu' = true → mu = true) : ∀ {n n' : Nat}, n ≤ n' →
      ∀ (ty : MirTy) (v : Val), SameErrors m m' none ty →
        Follows S (fun vis => recOwnedValidAtV2 m mu n vis ty v)
          (fun vis => recOwnedValidAtV2 m' mu' n' vis ty v)
  | 0, _, _, _, _, _ => .fail _ _
  | n + 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero n)
  | _ + 1, _ + 1, h, ty, v, hE =>
    walk_follows hS hmu (validAt_follows hS hmu (Nat.le_of_succ_le_succ h))
      none ty v hE

/-- The walk below the first level of buffers, as `recOwnedValidFromV2` runs
it. -/
@[expose] noncomputable def elemWalk (m : MemoryState) (mu : Bool) :
    List AllocId → MirTy → Val → Except FaultKind (List AllocId) :=
  recOwnedValidAtV2 m mu (m.allocations.length + 1)

/-- The walk over what a value of type `ty` owns. -/
@[expose] noncomputable def ownWalk (m : MemoryState) (mu : Bool) (ty : MirTy)
    (v : Val) : Walk := fun vis =>
  recOwnedWalkV2 m mu (elemWalk m mu) none vis ty v

theorem ownWalk_follows {S : AllocId → Prop} {m m' : MemoryState}
    {mu mu' : Bool} (hS : ∀ aid, S aid → SameAt m m' aid)
    (hmu : mu' = true → mu = true)
    (hLen : m.allocations.length ≤ m'.allocations.length) (ty : MirTy)
    (v : Val) (hE : SameErrors m m' none ty) :
    Follows S (ownWalk m mu ty v) (ownWalk m' mu' ty v) :=
  walk_follows hS hmu
    (validAt_follows hS hmu (Nat.succ_le_succ hLen)) none ty v hE

/-- The walk enters the same allocations from every list. -/
theorem ownWalk_same {m : MemoryState} {mu : Bool} {ty : MirTy} {v : Val}
    {vis vis0 r : List AllocId} (h : ownWalk m mu ty v vis = .ok r)
    (hs : ∀ x, x ∈ vis0 → x ∈ vis) :
    ∃ r0, ownWalk m mu ty v vis0 = .ok r0 ∧ SameRun vis r vis0 r0 :=
  (ownWalk_follows (S := fun _ => True) (fun _ _ _ h => h) id (Nat.le_refl _)
    ty v (.inl rfl)).run h hs (fun _ _ => .inr True.intro)

end Anneal.AutoV2

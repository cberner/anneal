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
public import Anneal.MirWp.Scalars
public import Anneal.AutoV2.Lists
public import Anneal.AutoV2.Memory
public import Anneal.AutoV2.Region
public import Anneal.AutoV2.Leaves
public import Anneal.AutoV2.Pointee
public import Anneal.AutoV2.Values
public import Anneal.AutoV2.Frame
public import Anneal.AutoV2.CellRef
public import Anneal.AutoV2.Load
public import Anneal.AutoV2.Shape
public import Anneal.AutoV2.Item

public section

/-!
# Operands (`Anneal.AutoV2.Operand`)

`absPlace` computes the type and description of the value that a copy reads,
and `absOperand` does the same for an operand together with the abstract frame
that remains. Each returns `none` for a shape it does not know, and the checker
then rejects the body. `absOperand_ok` proves that the semantics evaluates every
accepted operand, to a value that the result describes.
-/

namespace Anneal.AutoV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- Local `l` holds an index below `n`. -/
@[expose] noncomputable def isIndexBelow (tys : List MirTy) (st : List AS)
    (l : LocalId) (n : Nat) : Bool :=
  match Trusted.MirSemantics.getElem? tys l,
      Trusted.MirSemantics.getElem? st l with
  | some ty, some (.val (.range _ hi)) => isUsize ty && Nat.blt hi n
  | _, _ => false

/-- Every projection is a field. -/
@[expose] def allFields : List ProjectionElem → Bool
  | [] => true
  | .field _ _ :: ps => allFields ps
  | _ => false

/-- `f` holds below `n`. -/
@[expose] def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

/-- Splits projections into fields and an index at the end. -/
@[expose] def splitIndex : List ProjectionElem →
    Option (List ProjectionElem × LocalId)
  | [] => none
  | p :: ps =>
    match p with
    | .index l =>
      match ps with
      | [] => some ([], l)
      | _ :: _ => none
    | .field i ty =>
      match splitIndex ps with
      | some (fs, l) => some (.field i ty :: fs, l)
      | none => none
    | .deref | .constantIndex _ _ _ | .subslice _ _ _ | .downcast _
    | .unsupported => none

/-- Element `i` of the array at displacement `d` of `pt`, which the fields `fs`
lead to, is an aligned integer. -/
@[expose] noncomputable def elemFits (ptr pt : MirTy)
    (fs : List ProjectionElem) (d : Nat) (w : IntWidth) (s : Bool) (i : Nat) :
    Bool :=
  (underAlignedPlaceAlignV2 ptr
    (.deref :: (fs ++ [.constantIndex i (i + 1) false]))).isNone &&
  match projectMemoryLayoutV2 pt (fs ++ [.constantIndex i (i + 1) false]) with
  | .ok (ty, d') => MirTy.beq ty (.int w s) &&
      Nat.beq d' (d + i * (intLayout w).size)
  | .error _ => false

/-- The integer type of an array element of the pointee `pt` that a pointer of
type `ptr` refers to, if the projections `rest` select one with an index in
bounds. -/
@[expose] noncomputable def arrayElem (tys : List MirTy) (st : List AS)
    (ptr pt : MirTy) (rest : List ProjectionElem) :
    Option (IntWidth × Bool) :=
  match splitIndex rest with
  | none => none
  | some (fs, l) =>
    match projectMemoryLayoutV2 pt fs with
    | .error _ => none
    | .ok (arr, d) =>
      match asIntArray arr with
      | none => none
      | some (w, s, n) =>
        if isPart pt d arr && isIndexBelow tys st l n &&
            allBelow (elemFits ptr pt fs d w s) n then some (w, s)
        else none

/-- Type and description of the value read by copying a projection of the
pointee `pt` of a valid reference. -/
@[expose] noncomputable def absDeref (tys : List MirTy) (st : List AS)
    (pt : MirTy) (rest : List ProjectionElem) : Option (MirTy × AV) :=
  match rest with
  | [] =>
    if isCopyData pt && (pointeeLeaves pt).isSome then some (pt, .any) else none
  | p :: ps =>
    if allFields (p :: ps) then
      match projectMemoryLayoutV2 pt (p :: ps) with
      | .ok (leafTy, d) =>
        if isPart pt d leafTy && isCopyData leafTy &&
            (underAlignedPlaceAlignV2 (.rawPtr .shared pt)
              (.deref :: p :: ps)).isNone then
          some (leafTy, .any)
        else none
      | .error _ => none
    else
      match arrayElem tys st (.rawPtr .shared pt) pt (p :: ps) with
      | some (w, s) => some (.int w s, .any)
      | none => none

/-- Description of a field that `field?` found, if it has type `fty`. -/
@[expose] noncomputable def absKnownField (field? : Option MirTy) (a : AV)
    (fty : MirTy) : Option (MirTy × AV) :=
  match field? with
  | some t => if MirTy.beq t fty then some (t, a) else none
  | none => none

/-- Description of a bound of a `Range<usize>` value: 0 is the start, and 1 is
the end. -/
@[expose] noncomputable def absBound (ty : MirTy) (a : AV) (i : Nat)
    (fty : MirTy) : Option (MirTy × AV) :=
  match a with
  | .any =>
    if isRangeTy ty && isUsize fty && Nat.blt i 2 then
      some (.int .isize false, .any)
    else none
  | _ => none

/-- Description of field `i` of a tuple or struct value, or of a range. -/
@[expose] noncomputable def absField (ty : MirTy) (a : AV) (i : Nat)
    (fty : MirTy) : Option (MirTy × AV) :=
  match asStruct ty with
  | some (_, fs) =>
    match a with
    | .any => absKnownField (Trusted.MirSemantics.getElem? fs i) .any fty
    | _ => none
  | none =>
    match asTuple ty with
    | some fs =>
      match a with
      | .any => absKnownField (Trusted.MirSemantics.getElem? fs i) .any fty
      | .pair a1 a2 =>
        match i with
        | 0 => absKnownField (Trusted.MirSemantics.getElem? fs 0) a1 fty
        | 1 => absKnownField (Trusted.MirSemantics.getElem? fs 1) a2 fty
        | _ => none
      | _ => none
    | none => absBound ty a i fty

/-- Description of a field of a local that lives in memory. -/
@[expose] noncomputable def absCellField (ty : MirTy) (i : Nat)
    (fty : MirTy) : Option (MirTy × AV) :=
  match pointeeLeaves ty, projectMemoryLayoutV2 ty [.field i fty] with
  | some (_, lv), .ok (leafTy, d) =>
    if flatLeaves lv && isPart ty d leafTy && isCopyData leafTy &&
        (underAlignedPlaceAlignV2 ty [.field i fty]).isNone then
      some (leafTy, .any)
    else none
  | _, _ => none

/-- Any element of an array local that lives in memory can be read. -/
@[expose] noncomputable def cellIndexOk (ty : MirTy) (n : Nat) : Bool :=
  match pointeeLeaves ty with
  | some (_, lv) =>
    flatLeaves lv && allBelow (fun i => (underAlignedPlaceAlignV2 ty
      [.constantIndex i (i + 1) false]).isNone) n
  | none => false

/-- Type and description of the value read by copying projection `proj` of a
local of type `ty` whose slot is `s`. -/
@[expose] noncomputable def absProj (tys : List MirTy) (st : List AS)
    (ty : MirTy) (s : AS) : List ProjectionElem → Option (MirTy × AV)
  | [] =>
    match s with
    | .val a => some (ty, a)
    | .cell a => some (ty, a)
    | _ => none
  | .deref :: rest =>
    match asRef ty with
    | none => none
    | some (_, pt) =>
      match s with
      | .val .any => absDeref tys st pt rest
      | .val (.own j) =>
        match rest, Trusted.MirSemantics.getElem? st j with
        | [], some (.cell a) =>
          if (pointeeLeaves pt).isSome then some (pt, a) else none
        | _, _ => none
      | _ => none
  | [.field i fty] =>
    match s with
    | .val a => absField ty a i fty
    | .cell _ => absCellField ty i fty
    | _ => none
  | [.downcast vi, .field fi fty] =>
    match asOption ty with
    | none => none
    | some t =>
      match s with
      | .val (.variant 1) =>
        if Nat.beq vi 1 && Nat.beq fi 0 && MirTy.beq t fty then some (t, .any)
        else none
      | _ => none
  | [.downcast vi, .field fi pty, .field i fty] =>
    match absItem ty s vi fi i pty fty with
    | some t => some (t, .any)
    | none => none
  | [.index l] =>
    match asIntArray ty with
    | none => none
    | some (w, g, n) =>
      match s with
      | .val .any =>
        if isIndexBelow tys st l n then some (.int w g, .any) else none
      | .cell _ =>
        if isIndexBelow tys st l n && cellIndexOk ty n then
          some (.int w g, .any)
        else none
      | _ => none
  | _ => none

/-- Mutability and element type of the slice element `(*k)[l]`, where local `k`
has type `ty` and slot `s`, and local `l` holds an index into the slice. -/
@[expose] noncomputable def sliceElem (tys : List MirTy) (st : List AS)
    (k : LocalId) (ty : MirTy) (s : AS) : List ProjectionElem →
      Option (Mutability × IntWidth × Bool)
  | [.deref, .index l] =>
    match s, asSliceRef ty, Trusted.MirSemantics.getElem? tys l,
        Trusted.MirSemantics.getElem? st l with
    | .val .any, some r, some _, some (.val (.rel (.idx j))) =>
      if Nat.beq j k then some r else none
    | _, _, _, _ => none
  | _ => none

/-- Width and bounds of an integer that is read from a constant table through a
local of type `ty` whose slot is `s`. -/
@[expose] noncomputable def tableElem (tys : List MirTy) (st : List AS)
    (ty : MirTy) (s : AS) : List ProjectionElem → Option (IntWidth × Nat × Nat)
  | [.deref] =>
    match s, asRef ty with
    | .val (.table lo hi _), some (_, pt) =>
      match asInt pt with
      | some (w, false) => some (w, lo, hi)
      | _ => none
    | _, _ => none
  | [.deref, .index l] =>
    match s, asRef ty with
    | .val (.table lo hi _), some (_, pt) =>
      match asIntArray pt with
      | some (w, false, n) =>
        if isIndexBelow tys st l n &&
            allBelow (elemFits (.rawPtr .shared pt) pt [] 0 w false) n then
          some (w, lo, hi)
        else none
      | _ => none
    | _, _ => none
  | _ => none

/-- Type and description of the value read by copying `place`. -/
@[expose] noncomputable def absPlace (tys : List MirTy) (st : List AS)
    (place : Place) : Option (MirTy × AV) :=
  match Trusted.MirSemantics.getElem? tys place.localId,
      Trusted.MirSemantics.getElem? st place.localId with
  | some ty, some s =>
    match absProj tys st ty s place.projection with
    | some r => some r
    | none =>
      match sliceElem tys st place.localId ty s place.projection with
      | some (_, w, g) => some (.int w g, .any)
      | none =>
        match tableElem tys st ty s place.projection with
        | some (w, lo, hi) => some (.int w false, .range lo hi)
        | none => none
  | _, _ => none

/-- Every local has a type that the semantics supports. -/
@[expose] def LocalsSupported (tys : List MirTy) : Prop :=
  ∀ k ty, Trusted.MirSemantics.getElem? tys k = some ty →
    isSupportedV2LocalTy ty = true

/-- A local of a supported type can be read as a whole. -/
theorem localRead_ok {ty : MirTy} (h : isSupportedV2LocalTy ty = true)
    (isMove : Bool) : unsupportedLocalReadV2 isMove ty = false := by
  unfold unsupportedLocalReadV2
  rw [h]
  rfl

/-! ## Soundness of reads -/

section
variable {W : WriteSet} {B : MemoryState} {tys : List MirTy} {st : List AS}
  {ls : List LocalSlot} {m : MemoryState}

theorem FrameOk.slot (h : FrameOk W B tys st ls m) {k : LocalId} {ty : MirTy}
    {s : AS} (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hst : Trusted.MirSemantics.getElem? st k = some s) :
    ∃ sl, Trusted.MirSemantics.getElem? ls k = some sl ∧
      SlotOk W B tys ls m ty s sl := by
  exact match h.slots k ty hty with
  | ⟨s', sl, hs', hl, hOk⟩ => by
    rw [hst] at hs'
    injection hs' with hs'
    subst hs'
    exact ⟨sl, hl, hOk⟩

/-- An index local evaluates to its recorded value. -/
theorem readIndex_ok (h : FrameOk W B tys st ls m) {l : LocalId} {n : Nat}
    (hi : isIndexBelow tys st l n = true) :
    ∃ i, i < n ∧ readIndexLocalV2 tys ls m l = .ok i := by
  unfold isIndexBelow at hi
  induction ht : Trusted.MirSemantics.getElem? tys l with
  | none => rw [ht] at hi; injection hi
  | some ty =>
    rw [ht] at hi
    induction hs : Trusted.MirSemantics.getElem? st l with
    | none => rw [hs] at hi; injection hi
    | some s =>
      rw [hs] at hi
      induction s with
      | val a =>
        induction a with
        | range lo hi' =>
          have hu := isUsize_eq (bool_and_left hi)
          subst hu
          exact match h.slot ht hs with
          | ⟨sl, hl, v, hv, w, bits, hty, hv', _, _, hle⟩ => by
            injection hty with hw _
            subst hw
            subst hv
            subst hv'
            refine ⟨bits.toNat, Nat.lt_of_le_of_lt hle
              ((nat_blt_iff _ _).mp (bool_and_right hi)), ?_⟩
            unfold readIndexLocalV2
            rw [ht, hl]
            rfl
        | _ => injection hi
      | _ => injection hi

/-- Field projections do not depend on index locals. -/
theorem resolve_allFields : ∀ (ps : List ProjectionElem),
    allFields ps = true → resolveIndexProjsV2 tys ls m ps = .ok ps
  | [], _ => rfl
  | .field i ty :: ps, h => by
    unfold resolveIndexProjsV2
    rw [resolve_allFields ps h]
    rfl
  | .deref :: _, h => by injection h
  | .constantIndex _ _ _ :: _, h => by injection h
  | .subslice _ _ _ :: _, h => by injection h
  | .downcast _ :: _, h => by injection h
  | .index _ :: _, h => by injection h
  | .unsupported :: _, h => by injection h

theorem isUnsized_of_leaves {ty : MirTy} {lay : LayoutData}
    {lv : List (Nat × Leaf)} (h : pointeeLeaves ty = some (lay, lv)) :
    isUnsizedTy ty = false :=
  pointee_ind (P := fun ty => isUnsizedTy ty = false) h (fun _ _ => rfl) rfl
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)

theorem allBelow_spec {f : Nat → Bool} :
    ∀ {n : Nat}, allBelow f n = true → ∀ i, i < n → f i = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    induction Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact allBelow_spec (bool_and_right h) i hlt
    | inr he => subst he; exact bool_and_left h

theorem splitIndex_spec : ∀ {ps fs : List ProjectionElem} {l : LocalId},
    splitIndex ps = some (fs, l) → ps = fs ++ [.index l] ∧ allFields fs = true
  | [], _, _, h => by injection h
  | [.index _], _, _, h => by
    injection h with h
    injection h with h1 h2
    subst h1
    subst h2
    exact ⟨rfl, rfl⟩
  | .index _ :: _ :: _, _, _, h => by injection h
  | .field i ty :: ps, fs, l, h => by
    unfold splitIndex at h
    induction h1 : splitIndex ps with
    | none => rw [h1] at h; injection h
    | some r =>
      exact match r, h1 with
      | (fs', l'), h1 => by
        rw [h1] at h
        injection h with h
        injection h with h2 h3
        subst h2
        subst h3
        have ih := splitIndex_spec h1
        exact ⟨congrArg (List.cons _) ih.1, ih.2⟩
  | .deref :: _, _, _, h => by injection h
  | .constantIndex _ _ _ :: _, _, _, h => by injection h
  | .subslice _ _ _ :: _, _, _, h => by injection h
  | .downcast _ :: _, _, _, h => by injection h
  | .unsupported :: _, _, _, h => by injection h

theorem resolve_fields_index {l : LocalId} {i : Nat}
    (hr : readIndexLocalV2 tys ls m l = .ok i) :
    ∀ fs : List ProjectionElem, allFields fs = true →
      resolveIndexProjsV2 tys ls m (fs ++ [.index l]) =
        .ok (fs ++ [.constantIndex i (i + 1) false])
  | [], _ => by
    change (match readIndexLocalV2 tys ls m l with
      | .error k => Except.error k
      | .ok i => _) = _
    rw [hr]
    rfl
  | .field j ty :: fs, h => by
    change consResolvedProjV2 (.field j ty)
      (resolveIndexProjsV2 tys ls m (fs ++ [.index l])) = _
    rw [resolve_fields_index hr fs h]
    rfl
  | .deref :: _, h => by injection h
  | .constantIndex _ _ _ :: _, h => by injection h
  | .subslice _ _ _ :: _, h => by injection h
  | .downcast _ :: _, h => by injection h
  | .index _ :: _, h => by injection h
  | .unsupported :: _, h => by injection h

theorem eq_none_of_isNone {α : Type} {o : Option α} (h : o.isNone = true) :
    o = none := by
  induction o with
  | none => rfl
  | some _ => injection h

/-- A loadable type is no reference type, so no load of it has the fault `k`
of an invalid reference. -/
theorem isRefTy_of_leaves {ty : MirTy} {lay : LayoutData}
    {lv : List (Nat × Leaf)} (h : pointeeLeaves ty = some (lay, lv))
    (v : Option Val) (ls : List LocalSlot) (m : MemoryState)
    (k : Val → FaultKind) :
    (match ty, v with
      | .ref _ _, some v =>
        if !refsValidInMem m ty v then Except.error (k v)
        else Except.ok (ty, some v, ls, m)
      | _, _ => Except.ok (ty, v, ls, m)) =
      Except.ok (ty, v, ls, m) := by
  have hs := pointeeLeaves_shape h
  cases ty with
  | int w s => rfl
  | bool => rfl
  | char => rfl
  | array e n => rfl
  | vec e => rfl
  | struct_ l fs => rfl
  | _ => injection hs

/-- Reading `*k` when local `k` holds a pointer whose pointee can be
loaded. -/
theorem read_deref {k : LocalId} {mu : Mutability} {pt : MirTy}
    {aid : AllocId} {o : UInt64} {w : IntWidth} {v : Val} {lay : LayoutData}
    {lv : List (Nat × Leaf)} (hp : pointeeLeaves pt = some (lay, lv))
    (hty : Trusted.MirSemantics.getElem? tys k = some (.ref mu pt))
    (hl : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.ptr ⟨some aid, o, w⟩))))
    (hv : loadIndirectV2 m pt ⟨aid, o.toNat⟩ = .ok (some v)) :
    readPlaceV2 tys ls m false ⟨k, [.deref]⟩ = .ok (pt, some v, ls, m) := by
  unfold readPlaceV2
  rw [hty, hl]
  dsimp only
  rw [isUnsized_of_leaves hp, (pointeeLeaves_inv hp).1]
  dsimp only
  change (match loadIndirectV2 m pt ⟨aid, o.toNat⟩ with
    | .error k => Except.error k
    | .ok optVal => _) = _
  rw [hv]
  exact isRefTy_of_leaves hp (some v) ls m _

/-- Reading a projection of the pointee of a valid reference. -/
theorem read_derefProj {mu : Bool} {pt leafTy : MirTy} {aid : AllocId}
    {o : UInt64} {w : IntWidth} {d : Nat} {v : Val}
    {rest : List ProjectionElem} {leafLay : LayoutData}
    (hP : PointsTo m W mu pt aid o.toNat)
    (hLayout : projectMemoryLayoutV2 pt rest = .ok (leafTy, d))
    (hLeaf : layoutOfTyV2 leafTy = some leafLay)
    (hAl : underAlignedPlaceAlignV2 (.rawPtr .shared pt) (.deref :: rest) =
      none)
    (hLt : o.toNat + d < Nat.pow 2 64)
    (hv : loadIndirectV2 m leafTy ⟨aid, o.toNat + d⟩ = .ok (some v)) :
    readDerefProjectedV2 ls m true pt
        (.immediate (some (.ptr ⟨some aid, o, w⟩))) rest =
      .ok (leafTy, some v, ls, m) := by
  exact match hP.supported, hP.alloc with
  | ⟨_, _, hp⟩, ⟨a, lay, hLay, _, ha, hl, _, hal, hb⟩ => by
    have hf : findAllocation aid m.allocations = some a := ha
    have hIB : isInBounds a o.toNat lay.size = true := nat_ble_true hb
    unfold readDerefProjectedV2
    rw [isUnsized_of_leaves hp, hLay]
    dsimp only
    rw [hLayout]
    dsimp only
    rw [hLeaf]
    dsimp only
    rw [hf]
    dsimp only
    rw [hal, hl, hIB, nat_blt_true hLt]
    unfold loadPlaceLeafAtV2
    rw [hAl]
    dsimp only
    rw [hv]
    rfl

theorem PointsTo.toNat_lt (hWf : MemWf m) {mu : Bool} {ty : MirTy}
    {aid : AllocId} {off : Nat} (h : PointsTo m W mu ty aid off) :
    off < Nat.pow 2 64 := by
  exact match h.alloc with
  | ⟨a, lay, _, _, ha, _, _, _, hb⟩ => by
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hb)
      (Nat.lt_trans (hWf aid a ha).2 (by decide))

theorem pointsTo_layout {m : MemoryState} {mu : Bool} {ty : MirTy}
    {aid : AllocId} {off : Nat} (h : PointsTo m W mu ty aid off) :
    ∃ lay, layoutOfTyV2 ty = some lay := by
  exact match h.alloc with
  | ⟨_, lay, hLay, _⟩ => by exact ⟨lay, hLay⟩

/-- The place of an array element that `arrayElem` accepts. -/
theorem arrayElem_ok (h : FrameOk W B tys st ls m) {ptr pt : MirTy}
    {rest : List ProjectionElem} {w : IntWidth} {s : Bool}
    (ha : arrayElem tys st ptr pt rest = some (w, s)) :
    ∃ rest' d, resolveIndexProjsV2 tys ls m rest = .ok rest' ∧
      rest'.isEmpty = false ∧
      projectMemoryLayoutV2 pt rest' = .ok (.int w s, d) ∧
      underAlignedPlaceAlignV2 ptr (.deref :: rest') = none ∧
      ∀ {m' : MemoryState} {mu : Bool} {aid : AllocId} {off : Nat},
        PointsTo m' W mu pt aid off →
        PointsTo m' W mu (.int w s) aid (off + d) := by
  unfold arrayElem at ha
  induction h1 : splitIndex rest with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (fs, l), h1 => by
      rw [h1] at ha
      dsimp only at ha
      induction h2 : projectMemoryLayoutV2 pt fs with
      | error k => rw [h2] at ha; injection ha
      | ok q =>
        exact match q, h2 with
        | (arr, d), h2 => by
          rw [h2] at ha
          dsimp only at ha
          induction h3 : asIntArray arr with
          | none => rw [h3] at ha; injection ha
          | some z =>
            exact match z, h3 with
            | (w', s', n), h3 => by
              rw [h3] at ha
              dsimp only at ha
              induction h4 : (isPart pt d arr && isIndexBelow tys st l n &&
                  allBelow (elemFits ptr pt fs d w' s') n) with
              | false => rw [h4] at ha; injection ha
              | true =>
                rw [h4] at ha
                injection ha with ha
                injection ha with e1 e2
                subst e1
                subst e2
                have hArr := asIntArray_eq h3
                subst hArr
                have h5 := bool_and_left h4
                have hSp := splitIndex_spec h1
                exact match readIndex_ok h (bool_and_right h5) with
                | ⟨i, hi, hr⟩ => by
                  have hFit := allBelow_spec (bool_and_right h4) i hi
                  unfold elemFits at hFit
                  have hRes := resolve_fields_index hr fs hSp.2
                  rw [← hSp.1] at hRes
                  induction h6 : projectMemoryLayoutV2 pt
                      (fs ++ [.constantIndex i (i + 1) false]) with
                  | error k => rw [h6] at hFit; injection bool_and_right hFit
                  | ok z =>
                    exact match z, h6 with
                    | (ty, d'), h6 => by
                      rw [h6] at hFit
                      have h7 := bool_and_right hFit
                      have hT := mirTy_beq_sound _ _ (bool_and_left h7)
                      have hD := nat_eq_of_beq (bool_and_right h7)
                      subst hT
                      subst hD
                      refine ⟨_, _, hRes, ?_, h6,
                        eq_none_of_isNone (bool_and_left hFit), ?_⟩
                      · induction fs <;> rfl
                      · intro m' mu aid off hP
                        have hE := (hP.part (bool_and_left h5)).elem hi
                        rw [Nat.add_assoc] at hE
                        exact hE

/-- A copy of a projection of `*k` when local `k` holds a pointer. -/
theorem readPlace_derefProj {k : LocalId} {mu : Mutability} {pt : MirTy}
    {q : PtrVal} {p : ProjectionElem} {ps rest : List ProjectionElem}
    (hty : Trusted.MirSemantics.getElem? tys k = some (.ref mu pt))
    (hl : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.ptr q))))
    (hr : resolveIndexProjsV2 tys ls m (p :: ps) = .ok rest) :
    readPlaceV2 tys ls m false ⟨k, .deref :: p :: ps⟩ =
      readDerefProjectedV2 ls m true pt (.immediate (some (.ptr q)))
        rest := by
  unfold readPlaceV2
  rw [hty, hl]
  dsimp only
  rw [show (!(p :: ps).isEmpty) = true from rfl]
  change (match resolveIndexProjsV2 tys ls m (p :: ps) with
    | .error k => Except.error k
    | .ok rest' => _) = _
  rw [hr]

/-- `absDeref` is sound. -/
theorem absDeref_ok (h : FrameOk W B tys st ls m) {k : LocalId}
    {mu : Mutability} {pt ty : MirTy} {rest : List ProjectionElem} {a : AV}
    {aid : AllocId} {o : UInt64}
    (hty : Trusted.MirSemantics.getElem? tys k = some (.ref mu pt))
    (hl : Trusted.MirSemantics.getElem? ls k =
      some (.immediate (some (.ptr ⟨some aid, o, .isize⟩))))
    (hP : PointsTo m W (Mutability.beq mu .mut) pt aid o.toNat)
    (ha : absDeref tys st pt rest = some (ty, a)) :
    ∃ v, readPlaceV2 tys ls m false ⟨k, .deref :: rest⟩ =
        .ok (ty, some v, ls, m) ∧ AVOk W B tys ls ty a v := by
  exact match hP.supported with
  | ⟨lay, lv, hp⟩ => by
    have hFields : ∀ (p : ProjectionElem) (ps : List ProjectionElem),
        (if allFields (p :: ps) then
          match projectMemoryLayoutV2 pt (p :: ps) with
          | .ok (leafTy, d) =>
            if isPart pt d leafTy && isCopyData leafTy &&
                (underAlignedPlaceAlignV2 (.rawPtr .shared pt)
                  (.deref :: p :: ps)).isNone then
              some (leafTy, AV.any)
            else none
          | .error _ => none
        else
          match arrayElem tys st (.rawPtr .shared pt) pt (p :: ps) with
          | some (w, s) => some (.int w s, .any)
          | none => none) = some (ty, a) →
        ∃ v, readPlaceV2 tys ls m false ⟨k, .deref :: p :: ps⟩ =
          .ok (ty, some v, ls, m) ∧ AVOk W B tys ls ty a v := by
      intro p ps ha
      induction h1 : allFields (p :: ps) with
      | false =>
        rw [h1] at ha
        induction h2 : arrayElem tys st (.rawPtr .shared pt) pt (p :: ps) with
        | none => rw [h2] at ha; injection ha
        | some r =>
          exact match r, h2 with
          | (w, s), h2 => by
            rw [h2] at ha
            injection ha with ha
            injection ha with h4 h5
            subst h4
            subst h5
            exact match arrayElem_ok h h2 with
            | ⟨rest', d, hRes, _, hL, hUA, hTo⟩ => by
              have hE := hTo hP
              exact match hE.load rfl with
              | ⟨v, hv, hc⟩ => by
                refine ⟨v, ?_, valOk_of_copyData B W rfl hc⟩
                rw [readPlace_derefProj hty hl hRes]
                exact read_derefProj hP hL rfl hUA (hE.toNat_lt h.wf) hv
      | true =>
        rw [h1] at ha
        induction h2 : projectMemoryLayoutV2 pt (p :: ps) with
        | error e => rw [h2] at ha; injection ha
        | ok r =>
          induction r with
          | mk leafTy d =>
            rw [h2] at ha
            dsimp only at ha
            induction h3 : (isPart pt d leafTy && isCopyData leafTy &&
                (underAlignedPlaceAlignV2 (.rawPtr .shared pt)
                  (.deref :: p :: ps)).isNone) with
            | false => rw [h3] at ha; injection ha
            | true =>
              rw [h3] at ha
              injection ha with ha
              injection ha with h4 h5
              subst h4
              subst h5
              have h6 := bool_and_left h3
              have hPart := hP.part (bool_and_left h6)
              exact match hPart.load (bool_and_right h6),
                pointsTo_layout hPart with
              | ⟨v, hv, hc⟩, ⟨ll, hll⟩ => by
                refine ⟨v, ?_, valOk_of_copyData B W (bool_and_right h6) hc⟩
                rw [readPlace_derefProj hty hl (resolve_allFields _ h1)]
                exact read_derefProj hP h2 hll
                  (eq_none_of_isNone (bool_and_right h3))
                  (hPart.toNat_lt h.wf) hv
    unfold absDeref at ha
    exact match rest, ha with
    | [], ha => by
      dsimp only at ha
      induction h1 : isCopyData pt with
      | false => rw [h1] at ha; injection ha
      | true =>
        rw [h1, hp] at ha
        injection ha with ha
        injection ha with h2 h3
        subst h2
        subst h3
        exact match hP.load h1 with
        | ⟨v, hv, hc⟩ => by
          exact ⟨v, read_deref hp hty hl hv, valOk_of_copyData B W h1 hc⟩
    | p :: ps, ha => by exact hFields p ps ha

/-- The memory of a local loads as its value. -/
theorem cell_load {ty : MirTy} {a : AV} {sl : LocalSlot}
    (h : SlotOk W B tys ls m ty (.cell a) sl) :
    ∃ aid v, sl = .indirect ⟨aid, 0⟩ ∧ a.isSimple = true ∧
      loadIndirectV2 m ty ⟨aid, 0⟩ = .ok (some v) ∧
      AVOk W B tys ls ty a v := by
  exact match h with
  | ⟨hs, aid, al, lay, v, hsl, hal, hl, _, hLay, hA, hLen, hDec, hv⟩ => by
    refine ⟨aid, v, hsl, hs, ?_, hv⟩
    unfold loadIndirectV2
    rw [hLay]
    dsimp only
    rw [readBytes_ok hal hl (isAligned_zero hA)
      (by rw [Nat.zero_add, hLen]; exact Nat.le_refl _)]
    have hAll : (al.bytes.drop 0).take lay.size = al.bytes := by
      rw [← hLen]
      exact take_length al.bytes
    rw [hAll]
    exact hDec

theorem absKnownField_inv {f : Option MirTy} {a a' : AV} {fty ty : MirTy}
    (h : absKnownField f a fty = some (ty, a')) :
    f = some ty ∧ a' = a ∧ MirTy.beq ty fty = true := by
  unfold absKnownField at h
  induction f with
  | none => injection h
  | some t =>
    dsimp only at h
    induction hb : MirTy.beq t fty with
    | false => rw [hb] at h; injection h
    | true =>
      rw [hb] at h
      injection h with h
      injection h with h1 h2
      subst h1
      exact ⟨rfl, h2.symm, hb⟩

/-- Projecting one step that is not a downcast. -/
theorem projectVal_one {ty t : MirTy} {v w : Val} {p : ProjectionElem}
    (hp : (∃ i f, p = .field i f) ∨ ∃ i j e, p = .constantIndex i j e)
    (h : projectOneElemV2 ty v p = .ok (t, w)) :
    projectValFieldV2 ty v [p] = .ok (t, w) := by
  have hE : projectValFieldV2 ty v [p] =
      match projectOneElemV2 ty v p with
      | .error k => .error k
      | .ok (t, w) => .ok (t, w) := by
    exact match hp with
    | .inl ⟨_, _, hp⟩ => by subst hp; rfl
    | .inr ⟨_, _, _, hp⟩ => by subst hp; rfl
  rw [hE, h]

/-- Projecting the payload out of an `Option` that holds one. -/
theorem project_payload {t fty : MirTy} {x : Val}
    (h : MirTy.beq t fty = true) :
    projectValFieldV2 (.option t) (.optionVal (some x))
      [.downcast 1, .field 0 fty] = .ok (t, x) := by
  change (if !Nat.beq 1 1 || !Nat.beq 0 0 || !MirTy.beq t fty then
    Except.error FaultKind.unsupported else .ok (t, x)) = _
  rw [h]
  rfl

/-- Projecting one field of a struct value. -/
theorem projectVal_struct {l : StructLayout} {fs : List MirTy} {vs : List Val}
    {i : Nat} {t fty : MirTy} {v : Val}
    (ht : Trusted.MirSemantics.getElem? fs i = some t)
    (hv : Trusted.MirSemantics.getElem? vs i = some v)
    (hb : MirTy.beq t fty = true) :
    projectValFieldV2 (.struct_ l fs) (.tuple vs) [.field i fty] =
      .ok (t, v) := by
  have h1 : projectOneElemV2 (.struct_ l fs) (.tuple vs) (.field i fty) =
      .ok (t, v) := by
    unfold projectOneElemV2
    dsimp only
    rw [ht, hv]
    dsimp only
    rw [hb]
    rfl
  exact projectVal_one (.inl ⟨_, _, rfl⟩) h1

/-- Projecting one field of a tuple value. -/
theorem projectVal_tuple {fs : List MirTy} {vs : List Val} {i : Nat}
    {t fty : MirTy} {v : Val}
    (ht : Trusted.MirSemantics.getElem? fs i = some t)
    (hv : Trusted.MirSemantics.getElem? vs i = some v)
    (hb : MirTy.beq t fty = true) :
    projectValFieldV2 (.tuple fs) (.tuple vs) [.field i fty] =
      .ok (t, v) := by
  have h1 : projectOneElemV2 (.tuple fs) (.tuple vs) (.field i fty) =
      .ok (t, v) := by
    unfold projectOneElemV2
    dsimp only
    rw [ht, hv]
    dsimp only
    rw [hb]
    rfl
  exact projectVal_one (.inl ⟨_, _, rfl⟩) h1

/-- A value of type `Range<usize>`. -/
theorem range_val_inv {v : Val}
    (h : checkValV2 v (.range (.int .isize false)) = true) :
    ∃ s e, v = .range s e := by
  cases v with
  | range s e => exact ⟨s, e, rfl⟩
  | boxPtr p l => induction l <;> injection h
  | optionVal o => induction o <;> injection h
  | _ => injection h

/-- `absBound` is sound. -/
theorem absBound_ok {ty fty ty' : MirTy} {a a' : AV} {i : Nat} {v : Val}
    (hv : AVOk W B tys ls ty a v)
    (h : absBound ty a i fty = some (ty', a')) :
    ∃ v', projectValFieldV2 ty v [.field i fty] = .ok (ty', v') ∧
      AVOk W B tys ls ty' a' v' := by
  unfold absBound at h
  induction a with
  | any =>
    dsimp only at h
    induction hg : (isRangeTy ty && isUsize fty && Nat.blt i 2) with
    | false => rw [hg] at h; injection h
    | true =>
      rw [hg] at h
      injection h with h
      injection h with h1 h2
      subst h1
      subst h2
      have hTy := isRangeTy_eq (bool_and_left (bool_and_left hg))
      have hFty := isUsize_eq (bool_and_right (bool_and_left hg))
      subst hTy
      subst hFty
      have hW : ∀ n : Nat, checkValV2 (.scalar ⟨.isize, false,
          truncateBits .isize (BitVec.ofNat 128 n)⟩) (.int .isize false) =
            true := fun n =>
        checkValV2_int rfl rfl (Anneal.MirWp.scalarWf_truncateBits _ _ _)
      exact match range_val_inv hv.check, i, bool_and_right hg with
      | ⟨s, e, he⟩, 0, _ => by
        subst he
        exact ⟨_, rfl, .plain rfl (hW s.toNat)⟩
      | ⟨s, e, he⟩, 1, _ => by
        subst he
        exact ⟨_, rfl, .plain rfl (hW e.toNat)⟩
      | _, _ + 2, hi => by injection hi
  | _ => injection h

/-- `absField` is sound. -/
theorem absField_ok {ty fty ty' : MirTy} {a a' : AV} {i : Nat} {v : Val}
    (hv : AVOk W B tys ls ty a v)
    (h : absField ty a i fty = some (ty', a')) :
    ∃ v', projectValFieldV2 ty v [.field i fty] = .ok (ty', v') ∧
      AVOk W B tys ls ty' a' v' := by
  unfold absField at h
  induction h1 : asStruct ty with
  | some r =>
    induction r with
    | mk l fs =>
      have h2 := asStruct_eq h1
      subst h2
      rw [h1] at h
      induction a with
      | any =>
        dsimp only at h
        exact match absKnownField_inv h with
        | ⟨h3, h4, h5⟩ => by
          subst h4
          exact match ValOk.struct_inv hv with
          | ⟨vs, hvs, hok⟩ => by
            subst hvs
            exact match hok.get h3 with
            | ⟨v', hv', hok'⟩ => by
              exact ⟨v', projectVal_struct h3 hv' h5, hok'⟩
      | _ => injection h
  | none =>
    rw [h1] at h
    dsimp only at h
    induction h2 : asTuple ty with
    | none => rw [h2] at h; exact absBound_ok hv h
    | some fs =>
      have h3 := asTuple_eq h2
      subst h3
      rw [h2] at h
      induction a with
      | any =>
        dsimp only at h
        exact match absKnownField_inv h with
        | ⟨h3, h4, h5⟩ => by
          subst h4
          exact match ValOk.tuple_inv hv with
          | ⟨vs, hvs, hok⟩ => by
            subst hvs
            exact match hok.get h3 with
            | ⟨v', hv', hok'⟩ => by exact ⟨v', projectVal_tuple h3 hv' h5, hok'⟩
      | pair a1 a2 =>
        exact match hv with
        | ⟨t1, t2, v1, v2, hty, hval, hA, hB⟩ => by
          injection hty with hty
          subst hty
          subst hval
          dsimp only at h
          exact match i, h with
          | 0, h => by
            exact match absKnownField_inv h with
            | ⟨h3, h4, h5⟩ => by
              subst h4
              injection h3 with h3
              subst h3
              exact ⟨v1, projectVal_tuple rfl rfl h5, hA⟩
          | 1, h => by
            exact match absKnownField_inv h with
            | ⟨h3, h4, h5⟩ => by
              subst h4
              injection h3 with h3
              subst h3
              exact ⟨v2, projectVal_tuple rfl rfl h5, hB⟩
          | _ + 2, h => by injection h
      | _ => injection h

theorem uniform_get {f : Val → Bool} :
    ∀ {vs : List Val} {i : Nat}, checkValUniformV2 f vs = true →
      i < vs.length →
      ∃ v, Trusted.MirSemantics.getElem? vs i = some v ∧ f v = true
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | v :: _, 0, h, _ => ⟨v, rfl, bool_and_left h⟩
  | _ :: vs, i + 1, h, hi =>
    uniform_get (vs := vs) (i := i) (bool_and_right h)
      (Nat.lt_of_succ_lt_succ hi)

/-- Projecting an element of an array value. -/
theorem projectVal_index {w : IntWidth} {g : Bool} {n i : Nat} {v : Val}
    (hc : checkValV2 v (.array (.int w g) n) = true) (hi : i < n) :
    ∃ v', projectValFieldV2 (.array (.int w g) n) v
        [.constantIndex i (i + 1) false] = .ok (.int w g, v') ∧
      checkValV2 v' (.int w g) = true := by
  exact match array_val_inv hc with
  | ⟨vs, hv⟩ => by
    subst hv
    have hLen : vs.length = n := nat_eq_of_beq (bool_and_left hc)
    exact match uniform_get (bool_and_right hc) (hLen ▸ hi) with
    | ⟨v', hv', hc'⟩ => by
      refine ⟨v', ?_, hc'⟩
      have h1 : projectOneElemV2 (.array (.int w g) n) (.array vs)
          (.constantIndex i (i + 1) false) = .ok (.int w g, v') := by
        unfold projectOneElemV2 constantIndexOffset
        dsimp only
        rw [hLen, nat_beq_refl, nat_ble_true (Nat.succ_le_of_lt hi),
          nat_blt_true hi]
        change (match Trusted.MirSemantics.getElem? vs i with
          | some elemVal => Except.ok (MirTy.int w g, elemVal)
          | none => Except.error FaultKind.undefined) = _
        rw [hv']
      exact projectVal_one (.inr ⟨_, _, _, rfl⟩) h1

/-- `arrayElem` does not index slices. -/
theorem arrayElem_slice {w : IntWidth} {g : Bool} (ptr : MirTy)
    (rest : List ProjectionElem) :
    arrayElem tys st ptr (.slice (.int w g)) rest = none := by
  unfold arrayElem
  induction splitIndex rest with
  | none => rfl
  | some r =>
    exact match r with
    | ([], _) => rfl
    | (.field _ _ :: _, _) => rfl
    | (.index _ :: _, _) => rfl
    | (.deref :: _, _) => rfl
    | (.constantIndex _ _ _ :: _, _) => rfl
    | (.subslice _ _ _ :: _, _) => rfl
    | (.downcast _ :: _, _) => rfl
    | (.unsupported :: _, _) => rfl

/-- A slice behind a reference is never read as a whole. -/
theorem absDeref_slice {w : IntWidth} {g : Bool} :
    ∀ (rest : List ProjectionElem),
      absDeref tys st (.slice (.int w g)) rest = none
  | [] => rfl
  | p :: ps => by
    unfold absDeref
    dsimp only
    rw [arrayElem_slice]
    induction hF : allFields (p :: ps) with
    | false => rfl
    | true =>
      induction p with
      | field i t => rfl
      | _ => injection hF

/-- What `absPlace` proves about a place with projections `projs`. -/
@[expose] def ReadOk (W : WriteSet) (B : MemoryState) (tys : List MirTy)
    (ls : List LocalSlot) (m : MemoryState) (place : Place) (ty : MirTy)
    (a : AV) : Prop :=
  ∃ v, readPlaceV2 tys ls m false place = .ok (ty, some v, ls, m) ∧
    AVOk W B tys ls ty a v

theorem absProj_nil_ok (hSup : LocalsSupported tys)
    {k : LocalId} {tk ty : MirTy} {s : AS} {sl : LocalSlot} {a : AV}
    (hty : Trusted.MirSemantics.getElem? tys k = some tk)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m tk s sl)
    (ha : absProj tys st tk s [] = some (ty, a)) :
    ReadOk W B tys ls m ⟨k, []⟩ ty a := by
  unfold absProj at ha
  induction s with
  | val a' =>
    injection ha with ha
    injection ha with h1 h2
    subst h1
    subst h2
    exact match hOk with
    | ⟨v, hv, hAV⟩ => by
      subst hv
      refine ⟨v, ?_, hAV⟩
      unfold readPlaceV2
      rw [hty, hl]
      dsimp only
      rw [localRead_ok (hSup k _ hty)]
      rfl
  | cell a' =>
    injection ha with ha
    injection ha with h1 h2
    subst h1
    subst h2
    exact match cell_load hOk with
    | ⟨aid, v, hsl, _, hLoad, hAV⟩ => by
      subst hsl
      refine ⟨v, ?_, hAV⟩
      unfold readPlaceV2
      rw [hty, hl]
      dsimp only
      rw [localRead_ok (hSup k _ hty), hLoad]
      rfl
  | _ => injection ha

theorem absProj_deref_eq (tk : MirTy) (s : AS) (rest : List ProjectionElem) :
    absProj tys st tk s (.deref :: rest) =
      match asRef tk with
      | none => none
      | some (_, pt) =>
        match s with
        | .val .any => absDeref tys st pt rest
        | .val (.own j) =>
          match rest, Trusted.MirSemantics.getElem? st j with
          | [], some (.cell a) =>
            if (pointeeLeaves pt).isSome then some (pt, a) else none
          | _, _ => none
        | _ => none := rfl

theorem absProj_deref_ok (h : FrameOk W B tys st ls m)
    {k : LocalId} {tk ty : MirTy} {s : AS} {sl : LocalSlot} {a : AV}
    {rest : List ProjectionElem}
    (hty : Trusted.MirSemantics.getElem? tys k = some tk)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m tk s sl)
    (ha : absProj tys st tk s (.deref :: rest) = some (ty, a)) :
    ReadOk W B tys ls m ⟨k, .deref :: rest⟩ ty a := by
  rw [absProj_deref_eq] at ha
  induction h1 : asRef tk with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (mu, pt), h1 => by
      rw [h1] at ha
      have h2 := asRef_eq h1
      subst h2
      induction s with
      | val a' =>
        exact match hOk with
        | ⟨v, hv, hAV⟩ => by
          subst hv
          induction a' with
          | any =>
            dsimp only at ha
            induction (show ValOk B W (.ref mu pt) v from hAV).ref_inv with
            | inl hS =>
              exact match hS with
              | ⟨w, g, p, len, hpt, _, _⟩ => by
                subst hpt
                rw [absDeref_slice] at ha
                injection ha
            | inr hP =>
              exact match hP with
              | ⟨p, aid, hpv, hw, hpa, hPt⟩ => by
                subst hpv
                induction p with
                | mk pa o pw =>
                  dsimp only at hw hpa hPt
                  subst hw
                  subst hpa
                  exact absDeref_ok h hty hl (hPt.ext h.ext) ha
          | own j =>
            exact match hAV with
            | ⟨mu', pt', aid, hRef, _, htj, hlj, hv⟩ => by
              injection hRef with hm hp'
              subst hm
              subst hp'
              subst hv
              cases rest with
              | cons r rs => injection ha
              | nil =>
                dsimp only at ha
                induction hsj : Trusted.MirSemantics.getElem? st j with
                | none => rw [hsj] at ha; injection ha
                | some sj =>
                  rw [hsj] at ha
                  induction sj with
                  | cell b =>
                    dsimp only at ha
                    induction hp : pointeeLeaves pt with
                    | none => rw [hp] at ha; injection ha
                    | some q =>
                      rw [hp] at ha
                      injection ha with ha
                      injection ha with h3 h4
                      subst h3
                      subst h4
                      exact match h.slot htj hsj with
                      | ⟨slj, hlj', hOkj⟩ => by
                        exact match cell_load hOkj with
                        | ⟨aid', v', hsl, _, hLoad, hAVj⟩ => by
                          subst hsl
                          rw [hlj] at hlj'
                          injection hlj' with hlj'
                          injection hlj' with hlj'
                          injection hlj' with hlj' _
                          subst hlj'
                          exact ⟨v', read_deref (lay := q.1) (lv := q.2) hp
                            hty hl hLoad, hAVj⟩
                  | _ => injection ha
          | _ => injection ha
      | _ => injection ha

/-- Reading a field of a local that lives in memory. -/
theorem read_cellField {k : LocalId} {tk leafTy fty : MirTy} {i d : Nat}
    {aid : AllocId} {v : Val}
    (hty : Trusted.MirSemantics.getElem? tys k = some tk)
    (hl : Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, 0⟩))
    (hLayout : projectMemoryLayoutV2 tk [.field i fty] = .ok (leafTy, d))
    (hAl : underAlignedPlaceAlignV2 tk [.field i fty] = none)
    (hv : loadIndirectV2 m leafTy ⟨aid, 0 + d⟩ = .ok (some v)) :
    readPlaceV2 tys ls m false ⟨k, [.field i fty]⟩ =
      .ok (leafTy, some v, ls, m) := by
  have hPlace : projectMemoryPlaceV2 m aid 0 tk [] [.field i fty] =
      .ok (leafTy, 0 + d) := by
    change (match projectMemoryLayoutV2 tk [.field i fty] with
      | .error k => Except.error k
      | .ok (leafTy, off) => .ok (leafTy, 0 + off)) = _
    rw [hLayout]
  unfold readPlaceV2
  rw [hty, hl]
  dsimp only
  rw [resolve_allFields [.field i fty] rfl]
  dsimp only
  rw [hPlace]
  dsimp only
  unfold loadPlaceLeafAtV2
  rw [hAl]
  dsimp only
  rw [hv]
  rfl

/-- Reading an element of an array local that lives in memory. -/
theorem read_cellIndex {k l : LocalId} {tk leafTy : MirTy} {i d : Nat}
    {aid : AllocId} {v : Val}
    (hty : Trusted.MirSemantics.getElem? tys k = some tk)
    (hl : Trusted.MirSemantics.getElem? ls k = some (.indirect ⟨aid, 0⟩))
    (hr : readIndexLocalV2 tys ls m l = .ok i)
    (hLayout : projectMemoryLayoutV2 tk [.constantIndex i (i + 1) false] =
      .ok (leafTy, d))
    (hAl : underAlignedPlaceAlignV2 tk [.constantIndex i (i + 1) false] =
      none)
    (hv : loadIndirectV2 m leafTy ⟨aid, 0 + d⟩ = .ok (some v)) :
    readPlaceV2 tys ls m false ⟨k, [.index l]⟩ =
      .ok (leafTy, some v, ls, m) := by
  have hPlace : projectMemoryPlaceV2 m aid 0 tk []
      [.constantIndex i (i + 1) false] = .ok (leafTy, 0 + d) := by
    change (match projectMemoryLayoutV2 tk [.constantIndex i (i + 1) false] with
      | .error k => Except.error k
      | .ok (leafTy, off) => .ok (leafTy, 0 + off)) = _
    rw [hLayout]
  have hres : resolveIndexProjsV2 tys ls m [.index l] =
      .ok [.constantIndex i (i + 1) false] := by
    unfold resolveIndexProjsV2
    rw [hr]
    rfl
  unfold readPlaceV2
  rw [hty, hl]
  dsimp only
  rw [hres]
  dsimp only
  rw [hPlace]
  dsimp only
  unfold loadPlaceLeafAtV2
  rw [hAl]
  dsimp only
  rw [hv]
  rfl

theorem absProj_field_ok {k : LocalId} {tk ty fty : MirTy} {i : Nat} {s : AS}
    {sl : LocalSlot} {a : AV}
    (hty : Trusted.MirSemantics.getElem? tys k = some tk)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m tk s sl)
    (ha : absProj tys st tk s [.field i fty] = some (ty, a)) :
    ReadOk W B tys ls m ⟨k, [.field i fty]⟩ ty a := by
  induction s with
  | val a' =>
    exact match hOk with
    | ⟨v, hv, hAV⟩ => by
      subst hv
      exact match absField_ok hAV (show absField tk a' i fty = _ from ha) with
      | ⟨v', hv', hAV'⟩ => by
        refine ⟨v', ?_, hAV'⟩
        unfold readPlaceV2
        rw [hty, hl]
        dsimp only
        rw [resolve_allFields [.field i fty] rfl]
        dsimp only
        change (match projectValFieldV2 tk v [.field i fty] with
          | .error k => _
          | .ok (fty, fv) => Except.ok (fty, some fv, ls, m)) = _
        rw [hv']
  | cell a' =>
    have ha : absCellField tk i fty = some (ty, a) := ha
    unfold absCellField at ha
    induction h1 : pointeeLeaves tk with
    | none => rw [h1] at ha; injection ha
    | some q =>
      exact match q, h1 with
      | (lay, lv), h1 => by
        rw [h1] at ha
        induction h2 : projectMemoryLayoutV2 tk [.field i fty] with
        | error e => rw [h2] at ha; injection ha
        | ok r =>
          exact match r, h2 with
          | (leafTy, d), h2 => by
            rw [h2] at ha
            dsimp only at ha
            induction h3 : (flatLeaves lv && isPart tk d leafTy &&
                isCopyData leafTy &&
                (underAlignedPlaceAlignV2 tk [.field i fty]).isNone) with
            | false => rw [h3] at ha; injection ha
            | true =>
              rw [h3] at ha
              injection ha with ha
              injection ha with h4 h5
              subst h4
              subst h5
              have h6 := bool_and_left h3
              have h7 := bool_and_left h6
              exact match cell_pointsTo (W' := W) h1 (bool_and_left h7) hOk with
              | ⟨aid, hsl, hP⟩ => by
                subst hsl
                exact match (hP.part (bool_and_right h7)).load
                    (bool_and_right h6) with
                | ⟨v, hv, hc⟩ => by
                  exact ⟨v, read_cellField hty hl h2
                    (eq_none_of_isNone (bool_and_right h3)) hv,
                    valOk_of_copyData B W (bool_and_right h6) hc⟩
  | _ => injection ha

theorem absProj_downcast_eq (tk fty : MirTy) (s : AS) (vi fi : Nat) :
    absProj tys st tk s [.downcast vi, .field fi fty] =
      match asOption tk with
      | none => none
      | some t =>
        match s with
        | .val (.variant 1) =>
          if Nat.beq vi 1 && Nat.beq fi 0 && MirTy.beq t fty then
            some (t, .any)
          else none
        | _ => none := rfl

theorem absProj_downcast_ok {k : LocalId} {tk ty fty : MirTy} {vi fi : Nat}
    {s : AS} {sl : LocalSlot} {a : AV}
    (hty : Trusted.MirSemantics.getElem? tys k = some tk)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m tk s sl)
    (ha : absProj tys st tk s [.downcast vi, .field fi fty] =
      some (ty, a)) :
    ReadOk W B tys ls m ⟨k, [.downcast vi, .field fi fty]⟩ ty a := by
  rw [absProj_downcast_eq] at ha
  induction h1 : asOption tk with
  | none => rw [h1] at ha; injection ha
  | some t =>
    rw [h1] at ha
    have h2 := asOption_eq h1
    subst h2
    induction s with
    | val a' =>
      induction a' with
      | variant i =>
        exact match i, ha, hOk with
        | 1, ha, hOk => by
          dsimp only at ha
          induction h3 : (Nat.beq vi 1 && Nat.beq fi 0 && MirTy.beq t fty) with
          | false => rw [h3] at ha; injection ha
          | true =>
            rw [h3] at ha
            injection ha with ha
            injection ha with h4 h5
            subst h4
            subst h5
            have h6 := bool_and_left h3
            have h7 := nat_eq_of_beq (bool_and_left h6)
            have h8 := nat_eq_of_beq (bool_and_right h6)
            subst h7
            subst h8
            exact match hOk with
            | ⟨v, hv, hAV, hVar⟩ => by
              subst hv
              exact match ValOk.option_inv hAV with
              | .inl hv => by subst hv; injection hVar with hVar; injection hVar
              | .inr ⟨x, hv, hx⟩ => by
                  subst hv
                  refine ⟨x, ?_, hx⟩
                  have hItem : optionTupleFieldV2 1 [.field 0 fty] = none := by
                    cases fty <;> rfl
                  have hp := project_payload (x := x) (bool_and_right h3)
                  unfold readPlaceV2
                  rw [hty, hl]
                  dsimp only
                  rw [hItem]
                  dsimp only
                  rw [show resolveIndexProjsV2 tys ls m
                    [.downcast 1, .field 0 fty] =
                      .ok [.downcast 1, .field 0 fty] from rfl]
                  dsimp only
                  rw [hp]
                  rfl
        | 0, ha, _ => by injection ha
        | _ + 2, ha, _ => by injection ha
      | _ => injection ha
    | _ => injection ha

theorem absProj_item_ok {k : LocalId} {tk ty pty fty : MirTy}
    {vi fi i : Nat} {s : AS} {sl : LocalSlot} {a : AV}
    (hty : Trusted.MirSemantics.getElem? tys k = some tk)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m tk s sl)
    (ha : absProj tys st tk s [.downcast vi, .field fi pty, .field i fty] =
      some (ty, a)) :
    ReadOk W B tys ls m ⟨k, [.downcast vi, .field fi pty, .field i fty]⟩ ty
      a := by
  have ha : (match absItem tk s vi fi i pty fty with
    | some t => some (t, AV.any)
    | none => none) = some (ty, a) := ha
  induction h1 : absItem tk s vi fi i pty fty with
  | none => rw [h1] at ha; injection ha
  | some t =>
    rw [h1] at ha
    injection ha with ha
    injection ha with h2 h3
    subst h2
    subst h3
    exact match absItem_ok hOk h1 with
    | ⟨t1, t2, fs, v, _, e1, e2, e3, e4, e5, hd, hf, hi, hv, hV, _, _⟩ => by
      subst e1
      subst e2
      subst e3
      subst e4
      subst e5
      exact ⟨v, read_item false hty hl hd hf hi hv, hV⟩

theorem absProj_index_eq (tk : MirTy) (s : AS) (l : LocalId) :
    absProj tys st tk s [.index l] =
      match asIntArray tk with
      | none => none
      | some (w, g, n) =>
        match s with
        | .val .any =>
          if isIndexBelow tys st l n then some (.int w g, .any) else none
        | .cell _ =>
          if isIndexBelow tys st l n && cellIndexOk tk n then
            some (.int w g, .any)
          else none
        | _ => none := rfl

theorem absProj_index_ok (h : FrameOk W B tys st ls m) {k l : LocalId}
    {tk ty : MirTy} {s : AS} {sl : LocalSlot} {a : AV}
    (hty : Trusted.MirSemantics.getElem? tys k = some tk)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m tk s sl)
    (ha : absProj tys st tk s [.index l] = some (ty, a)) :
    ReadOk W B tys ls m ⟨k, [.index l]⟩ ty a := by
  rw [absProj_index_eq] at ha
  induction h1 : asIntArray tk with
  | none => rw [h1] at ha; injection ha
  | some r =>
    exact match r, h1 with
    | (w, g, n), h1 => by
      rw [h1] at ha
      have h2 := asIntArray_eq h1
      subst h2
      induction s with
      | val a' =>
        induction a' with
        | any =>
          dsimp only at ha
          induction h3 : isIndexBelow tys st l n with
          | false => rw [h3] at ha; injection ha
          | true =>
            rw [h3] at ha
            injection ha with ha
            injection ha with h4 h5
            subst h4
            subst h5
            exact match hOk, readIndex_ok h h3 with
            | ⟨v, hv, hAV⟩, ⟨i, hi, hr⟩ => by
              subst hv
              have hc : checkValV2 v (.array (.int w g) n) = true :=
                ValOk.check hAV
              exact match projectVal_index hc hi with
              | ⟨v', hv', hc'⟩ => by
                refine ⟨v', ?_, valOk_of_copyData B W rfl hc'⟩
                have hres : resolveIndexProjsV2 tys ls m [.index l] =
                    .ok [.constantIndex i (i + 1) false] := by
                  unfold resolveIndexProjsV2
                  rw [hr]
                  rfl
                unfold readPlaceV2
                rw [hty, hl]
                dsimp only
                rw [hres]
                dsimp only
                rw [hv']
                rfl
        | _ => injection ha
      | cell a' =>
        dsimp only at ha
        induction h3 : (isIndexBelow tys st l n &&
            cellIndexOk (.array (.int w g) n) n) with
        | false => rw [h3] at ha; injection ha
        | true =>
          rw [h3] at ha
          injection ha with ha
          injection ha with h4 h5
          subst h4
          subst h5
          have hk := bool_and_right h3
          unfold cellIndexOk at hk
          induction hp : pointeeLeaves (.array (.int w g) n) with
          | none => rw [hp] at hk; injection hk
          | some q =>
            exact match q, hp with
            | (lay, lv), hp => by
              rw [hp] at hk
              exact match cell_pointsTo (W' := W) hp (bool_and_left hk) hOk,
                readIndex_ok h (bool_and_left h3) with
              | ⟨aid, hsl, hP⟩, ⟨i, hi, hr⟩ => by
                subst hsl
                exact match (hP.elem hi).load rfl with
                | ⟨v, hv, hc⟩ => by
                  refine ⟨v, read_cellIndex hty hl hr ?_
                    (eq_none_of_isNone
                      (allBelow_spec (bool_and_right hk) i hi)) hv,
                    valOk_of_copyData B W rfl hc⟩
                  change (match constantIndexOffset n i (i + 1) false with
                    | .error k => Except.error k
                    | .ok idx => _) = _
                  unfold constantIndexOffset
                  rw [nat_ble_true (Nat.succ_le_of_lt hi), nat_blt_true hi]
                  rfl
      | _ => injection ha

/-- The address of a slice element that `sliceElem` accepts. -/
theorem sliceElem_addr (h : FrameOk W B tys st ls m) {k : LocalId}
    {ty : MirTy} {s : AS} {sl : LocalSlot} {l : LocalId} {mu : Mutability}
    {w : IntWidth} {g : Bool}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m ty s sl)
    (ha : sliceElem tys st k ty s [.deref, .index l] = some (mu, w, g)) :
    ∃ q len aid i, ty = .ref mu (.slice (.int w g)) ∧
      sl = .immediate (some (.slicePtr q len)) ∧
      resolveIndexProjsV2 tys ls m [.index l] =
        .ok [.constantIndex i (i + 1) false] ∧
      PointsTo B W (Mutability.beq mu .mut) (.int w g) aid
        (q.offsetBytes.toNat + i * (intLayout w).size) ∧
      sliceElemAddrV2 m (.int w g) q len.toNat
        [.constantIndex i (i + 1) false] =
          .ok (.int w g, aid,
            q.offsetBytes.toNat + i * (intLayout w).size) := by
  unfold sliceElem at ha
  dsimp only at ha
  induction s with
  | val a =>
    induction a with
    | any =>
      induction hr : asSliceRef ty with
      | none => rw [hr] at ha; injection ha
      | some r =>
        induction htl : Trusted.MirSemantics.getElem? tys l with
        | none => rw [hr, htl] at ha; injection ha
        | some tl =>
          induction hst : Trusted.MirSemantics.getElem? st l with
          | none => rw [hr, htl, hst] at ha; injection ha
          | some sj =>
            rw [hr, htl, hst] at ha
            induction sj with
            | val aj =>
              induction aj with
              | rel rj =>
                induction rj with
                | idx j =>
                  dsimp only at ha
                  induction hb : Nat.beq j k with
                  | false => rw [hb] at ha; injection ha
                  | true =>
                    rw [hb] at ha
                    injection ha with ha
                    subst ha
                    have hj := nat_eq_of_beq hb
                    subst hj
                    have hT := asSliceRef_eq hr
                    subst hT
                    exact match h.slot htl hst, hOk with
                    | ⟨slj, hlj, vj, hsj, bits, n, ht, hv, _,
                        ⟨mu', w', g', p', len', ht', hl', hn⟩, hLt⟩,
                      ⟨v, hsl, hV⟩ => by
                      subst hsl
                      subst hsj
                      subst ht
                      subst hv
                      rw [hl] at hl'
                      injection hl' with hl'
                      injection hl' with hl'
                      injection hl' with hl'
                      subst hl'
                      subst hn
                      have hV' : ValOk B W (.ref mu (.slice (.int w g)))
                        (.slicePtr p' len') := hV
                      induction hV'.ref_inv with
                      | inr hP =>
                        exact match hP with
                        | ⟨_, _, hc, _⟩ => by injection hc
                      | inl hS =>
                        exact match hS with
                        | ⟨w2, g2, p2, len2, he, hv2, hSl⟩ => by
                          injection he with he
                          injection he with e1 e2
                          subst e1
                          subst e2
                          injection hv2 with e1 e2
                          subst e1
                          subst e2
                          exact match hSl.elem hLt g with
                          | ⟨aid, hq, hP⟩ => by
                            refine ⟨p', len', aid, bits.toNat, rfl, rfl, ?_, hP,
                              ?_⟩
                            · unfold resolveIndexProjsV2 readIndexLocalV2
                              rw [htl, hlj]
                              rfl
                            · exact match (hP.ext h.ext).alloc with
                              | ⟨a, lay, hLay, _, ha, hLive, _, hAl, hIn⟩ => by
                                injection hLay with hLay
                                subst hLay
                                have hf : findAllocation aid m.allocations =
                                  some a := ha
                                have hIB : isInBounds a (p'.offsetBytes.toNat +
                                    bits.toNat * (intLayout w).size)
                                    (intLayout w).size = true :=
                                  nat_ble_true hIn
                                change (match layoutOfTyV2 (.int w g) with
                                  | none => Except.error FaultKind.unsupported
                                  | some lay =>
                                    match constantIndexOffset len'.toNat
                                        bits.toNat (bits.toNat + 1) false with
                                    | .error k => .error k
                                    | .ok i =>
                                      match projectMemoryLayoutV2 (.int w g) []
                                          with
                                      | .error k => .error k
                                      | .ok (ty, off) =>
                                        match p'.allocId with
                                        | none => .error .unsupported
                                        | some aid =>
                                          match findAllocation aid
                                              m.allocations with
                                          | none =>
                                            .error (spanFaultV2 none
                                              (p'.offsetBytes.toNat +
                                                i * lay.size) lay.size)
                                          | some a =>
                                            if !a.live ||
                                                !isInBounds a (p'.offsetBytes.toNat +
                                                  i * lay.size) lay.size ||
                                                !isAligned a (p'.offsetBytes.toNat +
                                                  i * lay.size) lay.alignLog2 then
                                              .error (spanFaultV2 (some a)
                                                (p'.offsetBytes.toNat +
                                                  i * lay.size) lay.size)
                                            else .ok (ty, aid, p'.offsetBytes.toNat +
                                              i * lay.size + off)) = _
                                rw [show layoutOfTyV2 (.int w g) =
                                  some (intLayout w) from rfl]
                                dsimp only
                                rw [show constantIndexOffset len'.toNat
                                    bits.toNat (bits.toNat + 1) false =
                                    .ok bits.toNat from by
                                  unfold constantIndexOffset
                                  rw [nat_ble_true (Nat.succ_le_of_lt hLt),
                                    nat_blt_true hLt]
                                  rfl]
                                dsimp only
                                rw [show projectMemoryLayoutV2 (.int w g) [] =
                                  .ok (.int w g, 0) from rfl]
                                dsimp only
                                rw [hq]
                                dsimp only
                                rw [hf]
                                dsimp only
                                rw [hLive, hIB, hAl]
                                rfl
                | _ => injection ha
              | _ => injection ha
            | _ => injection ha
    | _ => injection ha
  | _ => injection ha

/-- Reading a slice element. -/
theorem sliceElem_ok (h : FrameOk W B tys st ls m) {k : LocalId}
    {ty : MirTy} {s : AS} {sl : LocalSlot} {projs : List ProjectionElem}
    {mu : Mutability} {w : IntWidth} {g : Bool}
    (hty : Trusted.MirSemantics.getElem? tys k = some ty)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m ty s sl)
    (ha : sliceElem tys st k ty s projs = some (mu, w, g)) :
    ReadOk W B tys ls m ⟨k, projs⟩ (.int w g) .any := by
  exact match projs, ha with
  | [], ha => by injection ha
  | .field _ _ :: _, ha => by injection ha
  | .index _ :: _, ha => by injection ha
  | .constantIndex _ _ _ :: _, ha => by injection ha
  | .subslice _ _ _ :: _, ha => by injection ha
  | .downcast _ :: _, ha => by injection ha
  | .unsupported :: _, ha => by injection ha
  | [.deref], ha => by injection ha
  | .deref :: .field _ _ :: _, ha => by injection ha
  | .deref :: .deref :: _, ha => by injection ha
  | .deref :: .constantIndex _ _ _ :: _, ha => by injection ha
  | .deref :: .subslice _ _ _ :: _, ha => by injection ha
  | .deref :: .downcast _ :: _, ha => by injection ha
  | .deref :: .unsupported :: _, ha => by injection ha
  | .deref :: .index _ :: _ :: _, ha => by injection ha
  | [.deref, .index l], ha => by
    exact match sliceElem_addr h hty hl hOk ha with
    | ⟨q, len, aid, i, hT, hsl, hRes, hP, hAddr⟩ => by
      subst hT
      subst hsl
      exact match (hP.ext h.ext).load rfl with
      | ⟨v, hv, hc⟩ => by
        refine ⟨v, ?_, valOk_of_copyData B W rfl hc⟩
        unfold readPlaceV2
        rw [hty, hl]
        dsimp only
        change (match resolveIndexProjsV2 tys ls m [.index l] with
          | .error k => Except.error k
          | .ok rest' => readDerefProjectedV2 ls m true
              (.slice (.int w g))
              (.immediate (some (.slicePtr q len))) rest') = _
        rw [hRes]
        dsimp only
        unfold readDerefProjectedV2
        change readDerefSliceV2 ls m (.slice (.int w g))
          (.immediate (some (.slicePtr q len)))
          [.constantIndex i (i + 1) false] = _
        unfold readDerefSliceV2
        dsimp only
        rw [hAddr]
        dsimp only
        rw [hv]

/-- `tableElem` is sound. -/
theorem tableElem_ok (h : FrameOk W B tys st ls m) {k : LocalId} {tk : MirTy}
    {s : AS} {sl : LocalSlot} {projs : List ProjectionElem} {w : IntWidth}
    {lo hi : Nat} (hty : Trusted.MirSemantics.getElem? tys k = some tk)
    (hl : Trusted.MirSemantics.getElem? ls k = some sl)
    (hOk : SlotOk W B tys ls m tk s sl)
    (ha : tableElem tys st tk s projs = some (w, lo, hi)) :
    ReadOk W B tys ls m ⟨k, projs⟩ (.int w false) (.range lo hi) := by
  have hTable : ∀ {l u n : Nat} {mu : Mutability} {pt : MirTy},
      SlotOk W B tys ls m (.ref mu pt) (.val (.table l u n)) sl →
        (∀ e, pt ≠ .slice e) →
        ∃ aid o, sl = .immediate (some (.ptr ⟨some aid, o, .isize⟩)) ∧
          PointsTo m W (Mutability.beq mu .mut) pt aid o.toNat ∧
          Table W B l u (.ref mu pt) (.ptr ⟨some aid, o, .isize⟩) n := by
    intro l u n mu pt hOk hNs
    exact match hOk with
    | ⟨v, hv, hAV⟩ => by
      induction ValOk.ref_inv hAV.1 with
      | inl hS => exact match hS with | ⟨_, _, _, _, hT, _⟩ => absurd hT (hNs _)
      | inr hP =>
        exact match hP with
        | ⟨⟨a0, o, w0⟩, aid, hv', hw, hId, hPt⟩ => by
          have hw : w0 = .isize := hw
          have hId : a0 = some aid := hId
          subst hv'
          subst hw
          subst hId
          exact ⟨aid, o, hv, hPt.ext h.ext, hAV.2⟩
  exact match projs, ha with
  | [.deref], ha => by
    unfold tableElem at ha
    dsimp only at ha
    induction s with
    | val a =>
      induction a with
      | table l u n =>
        induction hr : asRef tk with
        | none => rw [hr] at ha; injection ha
        | some r =>
          exact match r, hr with
          | (mu, pt), hr => by
            rw [hr] at ha
            dsimp only at ha
            induction hi : asInt pt with
            | none => rw [hi] at ha; injection ha
            | some q =>
              exact match q, hi with
              | (_, true), hi => by rw [hi] at ha; injection ha
              | (w', false), hi => by
                rw [hi] at ha
                injection ha with ha
                injection ha with h1 h2
                injection h2 with h2 h3
                subst h1
                subst h2
                subst h3
                have hp := asInt_eq hi
                subst hp
                have ht := asRef_eq hr
                subst ht
                exact match hTable hOk (fun e he => by injection he) with
                | ⟨aid, o, hsl, hP, hT⟩ => by
                  subst hsl
                  cases hT with
                  | one hT =>
                    have hZ : o.toNat + 0 * (intLayout w').size = o.toNat := by
                      rw [Nat.zero_mul]
                      rfl
                    exact match hT.load h.ext Nat.zero_lt_one rfl
                      (show PointsTo m W _ (.int w' false) aid
                        (o.toNat + 0 * (intLayout w').size) from by
                          rw [hZ]
                          exact hP) with
                    | ⟨bits, hv, hc, h1, h2⟩ => by
                      have hv : loadIndirectV2 m (.int w' false)
                        ⟨aid, o.toNat + 0 * (intLayout w').size⟩ = _ := hv
                      rw [hZ] at hv
                      exact ⟨_, read_deref (pointeeLeaves_int w' false) hty hl
                        hv, w', bits, rfl, rfl, hc, h1, h2⟩
      | _ => injection ha
    | _ => injection ha
  | [.deref, .index i], ha => by
    unfold tableElem at ha
    dsimp only at ha
    induction s with
    | val a =>
      induction a with
      | table l u n =>
        induction hr : asRef tk with
        | none => rw [hr] at ha; injection ha
        | some r =>
          exact match r, hr with
          | (mu, pt), hr => by
            rw [hr] at ha
            dsimp only at ha
            induction hi : asIntArray pt with
            | none => rw [hi] at ha; injection ha
            | some q =>
              exact match q, hi with
              | (_, true, _), hi => by rw [hi] at ha; injection ha
              | (w', false, n'), hi => by
                rw [hi] at ha
                dsimp only at ha
                induction hg : (isIndexBelow tys st i n' && allBelow
                    (elemFits (.rawPtr .shared pt) pt [] 0 w' false) n') with
                | false => rw [hg] at ha; injection ha
                | true =>
                  rw [hg] at ha
                  injection ha with ha
                  injection ha with h1 h2
                  injection h2 with h2 h3
                  subst h1
                  subst h2
                  subst h3
                  have hp := asIntArray_eq hi
                  subst hp
                  have ht := asRef_eq hr
                  subst ht
                  exact match hTable hOk (fun e he => by injection he),
                      readIndex_ok h (bool_and_left hg) with
                  | ⟨aid, o, hsl, hP, hT⟩, ⟨j, hj, hrj⟩ => by
                    subst hsl
                    cases hT with
                    | array hT =>
                      have hE := hP.elem hj
                      have hFit := allBelow_spec (bool_and_right hg) j hj
                      unfold elemFits at hFit
                      induction h6 : projectMemoryLayoutV2 (.array (.int w' false)
                          n) ([] ++ [.constantIndex j (j + 1) false]) with
                      | error k => rw [h6] at hFit; cases bool_and_right hFit
                      | ok z =>
                        exact match z, h6 with
                        | (ty, d'), h6 => by
                          rw [h6] at hFit
                          have h7 := bool_and_right hFit
                          have hT' := mirTy_beq_sound _ _ (bool_and_left h7)
                          have hD := nat_eq_of_beq (bool_and_right h7)
                          subst hT'
                          subst hD
                          exact match hT.load h.ext hj rfl hE with
                          | ⟨bits, hv, hc, h1, h2⟩ => by
                            refine ⟨_, ?_, w', bits, rfl, rfl, hc, h1, h2⟩
                            unfold readPlaceV2
                            rw [hty, hl]
                            change (match resolveIndexProjsV2 tys ls m
                                ([] ++ [.index i]) with
                              | .error k => Except.error k
                              | .ok rest' => readDerefProjectedV2 ls m true
                                (.array (.int w' false) n)
                                (.immediate
                                  (some (.ptr ⟨some aid, o, .isize⟩)))
                                rest') = _
                            rw [resolve_fields_index hrj [] rfl]
                            dsimp only
                            refine read_derefProj hP h6 rfl
                              (eq_none_of_isNone (bool_and_left hFit)) ?_ ?_
                            · rw [Nat.zero_add]
                              exact hE.toNat_lt h.wf
                            · rw [Nat.zero_add]
                              exact hv
      | _ => injection ha
    | _ => injection ha

/-- `absPlace` is sound. -/
theorem absPlace_ok (hSup : LocalsSupported tys)
    (h : FrameOk W B tys st ls m) {place : Place} {ty : MirTy} {a : AV}
    (ha : absPlace tys st place = some (ty, a)) :
    ReadOk W B tys ls m place ty a := by
  exact match place, ha with
  | ⟨k, projs⟩, ha => by
    unfold absPlace at ha
    dsimp only at ha
    induction hty : Trusted.MirSemantics.getElem? tys k with
    | none => rw [hty] at ha; injection ha
    | some tk =>
      induction hst : Trusted.MirSemantics.getElem? st k with
      | none => rw [hty, hst] at ha; injection ha
      | some s =>
        rw [hty, hst] at ha
        dsimp only at ha
        exact match h.slot hty hst with
        | ⟨sl, hl, hOk⟩ => by
          induction hp : absProj tys st tk s projs with
          | none =>
            rw [hp] at ha
            dsimp only at ha
            induction he : sliceElem tys st k tk s projs with
            | none =>
              rw [he] at ha
              dsimp only at ha
              induction ht : tableElem tys st tk s projs with
              | none => rw [ht] at ha; injection ha
              | some r =>
                exact match r, ht with
                | (w, lo, hi), ht => by
                  rw [ht] at ha
                  injection ha with ha
                  injection ha with h1 h2
                  subst h1
                  subst h2
                  exact tableElem_ok h hty hl hOk ht
            | some r =>
              exact match r, he with
              | (_, w, g), he => by
                rw [he] at ha
                injection ha with ha
                injection ha with h1 h2
                subst h1
                subst h2
                exact sliceElem_ok h hty hl hOk he
          | some r =>
          rw [hp] at ha
          injection ha with ha
          subst ha
          exact match projs, hp with
          | [], ha => by exact absProj_nil_ok hSup hty hl hOk ha
          | .deref :: rest, ha => by exact absProj_deref_ok h hty hl hOk ha
          | [.field i fty], ha => by exact absProj_field_ok hty hl hOk ha
          | [.downcast vi, .field fi fty], ha => by
            exact absProj_downcast_ok hty hl hOk ha
          | [.index l], ha => by exact absProj_index_ok h hty hl hOk ha
          | .field _ _ :: _ :: _, ha => by injection ha
          | .index _ :: _ :: _, ha => by injection ha
          | [.downcast _], ha => by injection ha
          | [.downcast _, .field _ _, .field _ _], ha => by
            exact absProj_item_ok hty hl hOk ha
          | .downcast _ :: .field _ _ :: .field _ _ :: _ :: _, ha => by cases ha
          | .downcast _ :: .field _ _ :: .deref :: _, ha => by injection ha
          | .downcast _ :: .field _ _ :: .index _ :: _, ha => by injection ha
          | .downcast _ :: .field _ _ :: .downcast _ :: _, ha => by injection ha
          | .downcast _ :: .field _ _ :: .constantIndex _ _ _ :: _, ha => by
            injection ha
          | .downcast _ :: .field _ _ :: .subslice _ _ _ :: _, ha => by cases ha
          | .downcast _ :: .field _ _ :: .unsupported :: _, ha => by cases ha
          | .downcast _ :: .deref :: _, ha => by injection ha
          | .downcast _ :: .index _ :: _, ha => by injection ha
          | .downcast _ :: .downcast _ :: _, ha => by injection ha
          | .downcast _ :: .constantIndex _ _ _ :: _, ha => by injection ha
          | .downcast _ :: .subslice _ _ _ :: _, ha => by injection ha
          | .downcast _ :: .unsupported :: _, ha => by injection ha
          | .constantIndex _ _ _ :: _, ha => by injection ha
          | .subslice _ _ _ :: _, ha => by injection ha
          | .unsupported :: _, ha => by injection ha

end

end Anneal.AutoV2

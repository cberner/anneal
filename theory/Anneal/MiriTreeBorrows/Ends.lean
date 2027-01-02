-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.LeBytesBridge
public import Anneal.MirWp.V2Memory.RefValidCore
public import Anneal.MiriTreeBorrows.Steps

public section

/-!
The references that a run leaves to its caller.

At its end, a run that uses raw pointers must leave every reference valid that
its caller passed. That holds if the caller's memory has not changed. References
to integers also stay valid if the run only writes initialized bytes (`Keeps`).
-/

namespace Anneal.MiriTreeBorrows.Ends

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MirWp Anneal.MirWp.V2Memory.Internal
open Anneal.MiriTreeBorrows.Steps

/-- What a run has done is fine for the caller if the run used each pointer of
the caller only for what its type permits, got no vector that has cells, wrote
to nothing that the caller shares, and got no trait object. `Runs.onlyOwn` leads
to the first hypothesis, and `rfl` proves the others if no argument leads to a
vector or a stored reference. If it cannot compute where the arguments lead,
`shared_kept` proves the one about writes. -/
theorem uses_kept {vtables : List VTableDesc} {st : StateTb}
    (hpointers : tbPointersKept vtables st = true)
    (hcells : st.run.tmeta.cellVecs = false)
    (hshared : (tbPlacesBefore vtables st st.run.argTys).all
      (tbReadOnlyKept st) = true := by rfl)
    (hobjects : tyListHasDynV2 st.run.argTys = false := by rfl) :
    tbUsesKept vtables st = true := by
  unfold tbUsesKept
  rw [hpointers, hcells, hobjects, hshared]
  cases st.run.mayBreakRefs <;> cases st.run.rawPtrsUsed <;> rfl

/-- The caller of a run can go on if that is so (`uses_kept`), if its references
are still valid (`args_valid`), if it can use what it got together with what it
has (`places_kept`), if each function pointer that it finds points to a
function, and if it can use its vectors. `rfl` proves the last two if there is
no function pointer in the types of the arguments and of the result, and no
argument leads to a vector. -/
theorem caller_safe {vtables : List VTableDesc} {st : StateTb}
    {ret : Option (MirTy × Val × TbTagVal)} {after : CallerMemory}
    (huses : tbUsesKept vtables st = true)
    (hargs : tbArgsValidAfter vtables st ret after = true)
    (hplaces : tbPlacesKept vtables st ret after = true)
    (hpromises : tbPromisesKept vtables st ret after = true)
    (hhandles : tbHandlesUsable vtables st ret after = true) :
    tbCallerSafe vtables st ret after = true := by
  unfold tbCallerSafe
  rw [huses, hargs, hplaces, hpromises, hhandles]
  cases st.run.mayBreakRefs <;> cases st.run.rawPtrsUsed <;> rfl

/-- What a run used a pointer for depends only on the borrow tree of the
allocation. -/
theorem only_used_congr {st st' : StateTb} {aid : AllocId} {off size tag : Nat}
    (h : miriFindAllocTree? aid st'.tbState.allocTrees =
      miriFindAllocTree? aid st.tbState.allocTrees) :
    tbOnlyUsed st' aid off size tag = tbOnlyUsed st aid off size tag := by
  unfold tbOnlyUsed
  rw [h]

/-- A run without raw pointers that makes no reference with `transmute` passes
the check, whatever its arguments and its result are. -/
theorem caller_safe_of_checked {vtables : List VTableDesc} {st : StateTb}
    {ret : Option (MirTy × Val × TbTagVal)} {after : CallerMemory}
    (h : st.run.mayBreakRefs = false) :
    tbCallerSafe vtables st ret after = true := by
  unfold tbCallerSafe tbUsesKept
  rw [h]
  rfl

/-- The end of a run checks the references like its start, if no type has an
`UnsafeCell`. `tbKeptTyList` does not change the types of a function without a
`Vec` or `Box`. -/
theorem args_valid {vtables : List VTableDesc} {st : StateTb}
    {ret : Option (MirTy × Val × TbTagVal)} {after : CallerMemory}
    (hlocals : st.run.tmeta.localFacts = [])
    (hfields : st.run.tmeta.structFieldFacts = [])
    (h : entryRefsValidTb st.run.tmeta
      (entryMemoryForArgsV2 after st.run.argTys st.run.args) 1
      (tbKeptTyList st.run.argTys) st.run.args vtables = true) :
    tbArgsValidAfter vtables st ret after = true := by
  unfold tbArgsValidAfter tbCallerRefsValid
  dsimp only
  rw [h, hlocals, hfields]
  rfl

/-! ## The places of the caller -/

section Places

variable {vtables : List VTableDesc}
  {sff : List ((Nat × Nat) × MiriTypeFacts)}
  {behind : TbPlace → Val → List TbPlace} {path : TbPath} {tagsAt : TbTagsAt}

private theorem list_no_ref {t : MirTy} {ts : List MirTy}
    (h : tyListHasRefV2 (t :: ts) = false) :
    tyHasRefV2 t = false ∧ tyListHasRefV2 ts = false := by
  change (tyHasRefV2 t || tyListHasRefV2 ts) = false at h
  cases ht : tyHasRefV2 t with
  | true => rw [ht] at h; cases h
  | false => rw [ht] at h; exact ⟨rfl, h⟩

private theorem nth_no_ref : ∀ {ts : List MirTy} {i : Nat} {t : MirTy},
    tyListHasRefV2 ts = false → Trusted.MirSemantics.getElem? ts i = some t →
      tyHasRefV2 t = false
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, _, h, rfl => (list_no_ref h).1
  | _ :: _, _ + 1, _, h, hi => nth_no_ref (list_no_ref h).2 hi

private theorem map_no_ref {t : MirTy} (h : tyHasRefV2 t = false) :
    ∀ vs : List Val, tyListHasRefV2 (vs.map fun _ => t) = false
  | [] => rfl
  | _ :: vs => by
    change (tyHasRefV2 t || tyListHasRefV2 (vs.map fun _ => t)) = false
    rw [h, map_no_ref h vs]
    rfl

private theorem other_places {ty : MirTy} (h : tyHasRefV2 ty = false) :
    (if tyHasRefV2 ty then [.unknown path ty] else [] : List TbPlace) =
      [] := by
  rw [h]
  rfl

/-- Whether a value has no other values as parts. -/
private def isAtom : Val → Bool
  | .tuple _ | .array _ | .optionVal _ | .adtVal _ _ => false
  | .scalar _ | .ptr _ | .slicePtr _ _ | .dynPtr _ _ | .dynMeta _ | .vec _ _ _
  | .boxPtr _ _ | .rangeTo _ | .rangeFrom _ | .range _ _ | .bool _ | .char _
  | .ordering _ | .unit | .enumVal _ _ | .bytes _ => true

private theorem atom_places {v : Val} {ty : MirTy} {tag : TbTagVal}
    {cells : Nat → Bool} {facts : MiriTypeFacts} {size : Option Nat}
    (hv : isAtom v = true) (h : tyHasRefV2 ty = false) :
    tbValuePlaces vtables sff behind path v ty tag cells facts size = [] := by
  cases v with
  | tuple => cases hv
  | array => cases hv
  | optionVal => cases hv
  | adtVal => cases hv
  | _ => cases ty <;> first | exact other_places h | cases h

mutual
  /-- A value without references leads to no place. -/
  theorem no_places : ∀ (v : Val) {ty : MirTy} {tag : TbTagVal}
      {cells : Nat → Bool} {facts : MiriTypeFacts} {size : Option Nat},
      tyHasRefV2 ty = false →
        tbValuePlaces vtables sff behind path v ty tag cells facts size = []
    | .tuple vs, ty, _, _, _, _, h => by
      cases ty with
      | tuple => exact no_field_places vs h
      | struct_ => exact no_field_places vs h
      | _ => first | exact other_places h | cases h
    | .array vs, ty, _, _, _, _, h => by
      cases ty with
      | array t => exact no_field_places vs (map_no_ref (t := t) h vs)
      | _ => first | exact other_places h | cases h
    | .optionVal none, ty, _, _, _, _, h => by
      cases ty <;> first | rfl | exact other_places h | cases h
    | .optionVal (some v), ty, _, _, _, _, h => by
      cases ty with
      | option => exact no_places v h
      | _ => first | exact other_places h | cases h
    | .adtVal i v, ty, tag, cells, _, _, h => by
      cases ty with
      | adtEnum l ts =>
        change (match Trusted.MirSemantics.getElem? ts i with
          | some t => tbValuePlaces vtables sff behind path v t
            _ cells
              { isFreeze := true } none
          | none =>
            if tyListHasRefV2 ts then [.unknown path (.adtEnum l ts)]
            else []) = []
        cases hi : Trusted.MirSemantics.getElem? ts i with
        | some t => exact no_places v (nth_no_ref h hi)
        | none => exact other_places (ty := .adtEnum l ts) h
      | _ => first | exact other_places h | cases h
    | .scalar _, _, _, _, _, _, h => atom_places rfl h
    | .ptr _, _, _, _, _, _, h => atom_places rfl h
    | .slicePtr _ _, _, _, _, _, _, h => atom_places rfl h
    | .dynPtr _ _, _, _, _, _, _, h => atom_places rfl h
    | .dynMeta _, _, _, _, _, _, h => atom_places rfl h
    | .vec _ _ _, _, _, _, _, _, h => atom_places rfl h
    | .boxPtr _ _, _, _, _, _, _, h => atom_places rfl h
    | .rangeTo _, _, _, _, _, _, h => atom_places rfl h
    | .rangeFrom _, _, _, _, _, _, h => atom_places rfl h
    | .range _ _, _, _, _, _, _, h => atom_places rfl h
    | .bool _, _, _, _, _, _, h => atom_places rfl h
    | .char _, _, _, _, _, _, h => atom_places rfl h
    | .ordering _, _, _, _, _, _, h => atom_places rfl h
    | .unit, _, _, _, _, _, h => atom_places rfl h
    | .enumVal _ _, _, _, _, _, _, h => atom_places rfl h
    | .bytes _, _, _, _, _, _, h => atom_places rfl h

  theorem no_field_places {facts : Nat → MiriTypeFacts}
      {cells : Nat → Nat → Bool} : ∀ (vs : List Val) {i : Nat}
      {ts : List MirTy} {tags : List TbTagVal}, tyListHasRefV2 ts = false →
        tbFieldPlaces vtables sff behind path facts cells i vs ts tags = []
    | [], _, _, _, _ => rfl
    | _ :: _, _, [], _, _ => rfl
    | v :: vs, i, t :: ts, tags, h => by
      let ⟨ht, hts⟩ := list_no_ref h
      change tbValuePlaces vtables sff behind path v t (tags.headD .none)
          (cells i) (facts i) none ++
        tbFieldPlaces vtables sff behind path facts cells (i + 1) vs ts
          tags.tail = []
      rw [no_places v ht, no_field_places vs hts]
      rfl
end

/-- A reference leads to the place that it points to and to those behind it. A
trait object is not one of the references here. -/
theorem ref_places (v : Val) (k : Mutability) {pt : MirTy} (tag : TbTagVal)
    (cells : Nat → Bool) (facts : MiriTypeFacts) (size : Option Nat)
    (hdyn : ∀ id, pt ≠ .dynTrait id) :
    let to := { path with
      unique := path.unique && Mutability.beq k .mut, borrowed := true,
      owned := false, empty := false, stored := !path.via.isEmpty,
      cell := cells 0 && Mutability.beq k .mut }
    tbValuePlaces vtables sff behind path v (.ref k pt) tag cells facts size =
      (tbPlaceBehind to pt v tag facts size).flatMap
        (tbPlaceAndBehind behind v) := by
  cases pt with
  | dynTrait id => exact absurd rfl (hdyn id)
  | _ => cases v <;> rfl

/-- Whether a value of type `ty` has no reference, or is one to a type that has
none. -/
@[expose] noncomputable def flat (ty : MirTy) : Bool :=
  match ty with
  | .ref _ pt =>
    match pt with
    | .dynTrait _ => false
    | .slice t => !tyHasRefV2 t
    | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
    | .tuple _ | .ref _ _ | .rawPtr _ _ | .str | .array _ _ | .vec _ | .box _
    | .rangeTo _ | .rangeFrom _ | .range _ | .option _ | .struct_ _ _
    | .union_ _ _ | .recAdt _ _ | .recSelf _ | .adtEnum _ _ | .nonZero _ _
    | .float _ | .dynMetadata _ | .fmtFormatter | .opaqueBoxedError
    | .opaquePanicLocation | .opaqueHandle _ | .simd _ _ _ | .fnDef _
    | .fnPtr _ | .unsafeCell _ | .atomic _ | .unsupported => !tyHasRefV2 pt
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _ | .tuple _
  | .rawPtr _ _ | .slice _ | .str | .array _ _ | .vec _ | .box _ | .rangeTo _
  | .rangeFrom _ | .range _ | .option _ | .struct_ _ _ | .union_ _ _
  | .recAdt _ _ | .recSelf _ | .adtEnum _ _ | .nonZero _ _ | .float _
  | .dynTrait _ | .dynMetadata _ | .fmtFormatter | .opaqueBoxedError
  | .opaquePanicLocation | .opaqueHandle _ | .simd _ _ _ | .fnDef _
  | .fnPtr _ | .unsafeCell _ | .atomic _ | .unsupported => !tyHasRefV2 ty

private theorem not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b with
  | true => cases h
  | false => rfl

/-- Nothing is behind a place that stores no reference. -/
theorem flat_behind {k : Mutability} {p : TbPlace} (v : Val)
    (h : flat (.ref k p.ty) = true) : tbPlaceAndBehind behind v p = [p] := by
  have hite : ∀ {b : Bool} {ps : List TbPlace}, (!b) = true →
      p :: (if b then ps else []) = [p] := by
    intro b ps hb
    rw [not_true hb]
    rfl
  cases p with
  | mk path span ty facts tag =>
    cases ty <;> first | exact hite h | cases h

private theorem flat_dyn {k : Mutability} {pt : MirTy}
    (h : flat (.ref k pt) = true) (id : Nat) : pt ≠ .dynTrait id := by
  intro hpt
  rw [hpt] at h
  cases h

private theorem behind_flat {ok : TbPlace → Bool} {to : TbPath}
    {k : Mutability} {pt : MirTy} {v : Val} {tag : TbTagVal}
    {facts : MiriTypeFacts} {size : Option Nat}
    (hto : ∀ p : TbPlace, p.path = to → ok p = false)
    (h : flat (.ref k pt) = true) :
    ((tbPlaceBehind to pt v tag facts size).flatMap
      (tbPlaceAndBehind behind v)).filter ok = [] := by
  have hone : ∀ span facts tag,
      ([(⟨to, span, pt, facts, tag⟩ : TbPlace)].flatMap
        (tbPlaceAndBehind behind v)).filter ok = [] := by
    intro span facts tag
    change (tbPlaceAndBehind behind v ⟨to, span, pt, facts, tag⟩ ++
      []).filter _ = []
    rw [flat_behind (k := k) (p := ⟨to, span, pt, facts, tag⟩) v h]
    change (match ok ⟨to, span, pt, facts, tag⟩ with
      | true => _
      | false => []) = []
    rw [hto _ rfl]
  cases v with
  | ptr p =>
    change (List.flatMap _ (match p.allocId with
      | none => []
      | some aid => [_])).filter _ = []
    cases p.allocId with
    | none => rfl
    | some aid => exact hone _ _ _
  | slicePtr p len =>
    change (List.flatMap _ (match p.allocId with
      | none => []
      | some aid => [_])).filter _ = []
    cases p.allocId with
    | none => rfl
    | some aid => exact hone _ _ _
  | _ => exact hone _ _ _

private theorem flat_value {ty : MirTy} (h : flat ty = true)
    (hty : ∀ k pt, ty ≠ .ref k pt) : tyHasRefV2 ty = false := by
  cases ty with
  | ref k pt => exact absurd rfl (hty k pt)
  | _ => exact not_true h

private theorem flat_places {ok : TbPlace → Bool} {v : Val} {ty : MirTy}
    {tag : TbTagVal} {cells : Nat → Bool} {facts : MiriTypeFacts}
    {size : Option Nat} (hpath : path.via = [])
    (hok : ∀ p : TbPlace, p.path.stored = false → p.path.owned = false →
      ok p = false) (h : flat ty = true) :
    (tbValuePlaces vtables sff behind path v ty tag cells facts size).filter
      ok = [] := by
  cases ty with
  | ref k pt =>
    rw [ref_places v k tag cells facts size (flat_dyn h)]
    refine behind_flat (k := k) (fun p hp => hok p ?_ (by rw [hp])) h
    rw [hp]
    dsimp only
    rw [hpath]
    rfl
  | _ => rw [no_places v (flat_value h fun _ _ h => nomatch h)]; rfl

private theorem filter_append (ok : TbPlace → Bool) (ys : List TbPlace) :
    ∀ xs : List TbPlace, xs.filter ok = [] →
      (xs ++ ys).filter ok = ys.filter ok
  | [], _ => rfl
  | x :: xs, h => by
    unfold List.filter at h
    change (match ok x with
      | true => x :: (xs ++ ys).filter ok
      | false => (xs ++ ys).filter ok) = _
    cases hx : ok x with
    | true => rw [hx] at h; cases h
    | false => rw [hx] at h; exact filter_append ok ys xs h

/-- No place that the arguments lead to is behind a stored reference or in the
buffer of a vector, if the arguments are `flat`. -/
private theorem flat_args {ok : TbPlace → Bool} {tmeta : TbTypeMeta}
    {m : MemoryState}
    (hok : ∀ p : TbPlace, p.path.stored = false → p.path.owned = false →
      ok p = false) :
    ∀ {vs : List Val} {tys : List MirTy} {tags : List TbTagVal} {idx : Nat},
      tys.all flat = true →
        (tbPlaces vtables tmeta tagsAt m idx vs tys tags).filter ok = []
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | v :: vs, ty :: tys, tags, idx, h => by
    change (flat ty && tys.all flat) = true at h
    have ⟨hty, htys⟩ : flat ty = true ∧ tys.all flat = true := by
      cases hf : flat ty with
      | true => rw [hf] at h; exact ⟨rfl, h⟩
      | false => rw [hf] at h; cases h
    exact (filter_append _ _ _ (flat_places rfl hok hty)).trans
      (flat_args hok htys)

/-- A run gives its caller no new place if it returns no reference, and if the
caller has none behind another one. -/
theorem places_kept {st : StateTb} {ty : MirTy} {v : Val} {tag : TbTagVal}
    {after : CallerMemory} (hret : tyHasRefV2 ty = false)
    (hargs : (tbKeptTyList st.run.argTys).all flat = true) :
    tbPlacesKept vtables st (some (ty, v, tag)) after = true := by
  have hreturned : ∀ tagsAt, tbPlaces vtables st.run.tmeta tagsAt st.mem 0 [v]
      [ty] [tag] = [] := by
    intro tagsAt
    change tbValuePlaces vtables _ _ _ v ty _ _ _ _ ++ [] = []
    rw [no_places v hret]
    rfl
  unfold tbPlacesKept
  dsimp only
  rw [hreturned]
  unfold tbArgPlaces
  rw [flat_args (fun _ h _ => h) hargs]
  rfl

private theorem all_of_filter {ok : TbPlace → Bool} : ∀ {ps : List TbPlace},
    ps.filter (fun p => !ok p) = [] → ps.all ok = true
  | [], _ => rfl
  | p :: ps, h => by
    unfold List.filter at h
    change (ok p && ps.all ok) = true
    cases hp : ok p with
    | true => rw [hp] at h; exact all_of_filter h
    | false => rw [hp] at h; cases h

/-- A run writes to nothing that the caller shares if no argument leads to a
vector or to a stored reference. -/
theorem shared_kept {st : StateTb} (hargs : st.run.argTys.all flat = true) :
    (tbPlacesBefore vtables st st.run.argTys).all (tbReadOnlyKept st) = true :=
  all_of_filter (flat_args (fun _ hstored howned => by
    unfold tbReadOnlyKept
    rw [hstored, howned]
    rfl) hargs)

end Places

/-! ## Initialized bytes -/

/-- Byte `i` is initialized, or does not exist. -/
@[expose] def initAt : List AllocByte → Nat → Bool
  | [], _ => true
  | .uninit :: _, 0 => false
  | .init _ _ :: _, 0 => true
  | _ :: bs, i + 1 => initAt bs i

private theorem initAt_succ (b : AllocByte) (bs : List AllocByte) (i : Nat) :
    initAt (b :: bs) (i + 1) = initAt bs i := by
  cases b <;> rfl

private theorem initAt_take : ∀ {len i : Nat} {bs : List AllocByte},
    isSliceAllInit (bs.take len) = true → i < len → initAt bs i = true
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, [], _, _ => rfl
  | _ + 1, _, .uninit :: _, h, _ => nomatch h
  | _ + 1, 0, .init _ _ :: _, _, _ => rfl
  | len + 1, i + 1, .init _ _ :: bs, h, hi =>
    initAt_take (len := len) (i := i) (bs := bs) h (Nat.lt_of_succ_lt_succ hi)

private theorem initAt_window : ∀ {off len i : Nat} {bs : List AllocByte},
    isSliceAllInit ((bs.drop off).take len) = true → i < len →
      initAt bs (off + i) = true
  | 0, _, i, _, h, hi => by
    rw [Nat.zero_add]
    exact initAt_take h hi
  | _ + 1, _, _, [], _, _ => rfl
  | off + 1, _, i, b :: bs, h, hi => by
    rw [Nat.succ_add, initAt_succ]
    exact initAt_window (off := off) (bs := bs) h hi

private theorem take_of_initAt : ∀ {len : Nat} {bs : List AllocByte},
    (∀ i, i < len → initAt bs i = true) →
      isSliceAllInit (bs.take len) = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, .uninit :: _, h => nomatch h 0 (Nat.succ_pos _)
  | len + 1, .init _ _ :: bs, h =>
    take_of_initAt (len := len) (bs := bs) fun i hi =>
      h (i + 1) (Nat.succ_lt_succ hi)

private theorem window_of_initAt : ∀ {off len : Nat} {bs : List AllocByte},
    (∀ i, i < len → initAt bs (off + i) = true) →
      isSliceAllInit ((bs.drop off).take len) = true
  | 0, _, bs, h => take_of_initAt fun i hi => by
    have h := h i hi
    rw [Nat.zero_add] at h
    exact h
  | _ + 1, 0, [], _ => rfl
  | _ + 1, _ + 1, [], _ => rfl
  | off + 1, len, b :: bs, h =>
    window_of_initAt (off := off) (bs := bs) fun i hi => by
      have h := h i hi
      rw [Nat.succ_add, initAt_succ] at h
      exact h

private theorem initAt_front : ∀ {new bs : List AllocByte} {i : Nat},
    isSliceAllInit new = true → initAt bs i = true →
      initAt (new ++ bs.drop new.length) i = true
  | [], _, _, _, h => h
  | .uninit :: _, _, _, h, _ => nomatch h
  | .init _ _ :: _, _, 0, _, _ => rfl
  | .init _ _ :: new, [], i + 1, hn, _ => by
    have ih := initAt_front (new := new) (bs := []) (i := i) hn rfl
    cases hl : new.length with
    | zero => rw [hl] at ih; exact ih
    | succ n => rw [hl] at ih; exact ih
  | .init _ _ :: new, b :: bs, i + 1, hn, h => by
    rw [initAt_succ] at h
    exact initAt_front (new := new) (bs := bs) (i := i) hn h

private theorem initAt_splice : ∀ {off : Nat} {new bs : List AllocByte}
    {i : Nat}, isSliceAllInit new = true → initAt bs i = true →
      initAt (bs.take off ++ new ++ bs.drop (off + new.length)) i = true
  | 0, new, bs, _, hn, h => by
    rw [Nat.zero_add]
    exact initAt_front hn h
  | off + 1, new, [], i, hn, _ => by
    have h := initAt_front (new := new) (bs := []) (i := i) hn rfl
    cases hl : new.length with
    | zero => rw [hl] at h; exact h
    | succ n => rw [hl] at h; exact h
  | off + 1, new, b :: bs, i, hn, h => by
    rw [Nat.succ_add]
    change initAt (b :: (bs.take off ++ new ++ bs.drop (off + new.length))) i =
      true
    cases i with
    | zero => cases b with
      | uninit => cases h
      | init => rfl
    | succ i =>
      rw [initAt_succ] at h
      rw [initAt_succ]
      exact initAt_splice hn h

private theorem drop_length : ∀ (n : Nat) (bs : List AllocByte),
    n ≤ bs.length → n + (bs.drop n).length = bs.length
  | 0, _, _ => Nat.zero_add _
  | n + 1, [], h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, _ :: bs, h => by
    rw [Nat.succ_add]
    exact congrArg Nat.succ (drop_length n bs (Nat.le_of_succ_le_succ h))

private theorem splice_length : ∀ {off : Nat} {new bs : List AllocByte},
    off + new.length ≤ bs.length →
      (bs.take off ++ new ++ bs.drop (off + new.length)).length = bs.length
  | 0, new, bs, h => by
    rw [Nat.zero_add] at h
    rw [Nat.zero_add]
    change (new ++ bs.drop new.length).length = _
    rw [List.length_append]
    exact drop_length _ _ h
  | off + 1, new, [], h => by
    rw [Nat.succ_add] at h
    exact absurd h (Nat.not_succ_le_zero _)
  | off + 1, new, b :: bs, h => by
    rw [Nat.succ_add] at h
    rw [Nat.succ_add]
    exact congrArg Nat.succ (splice_length (Nat.le_of_succ_le_succ h))

/-! ## Memory with other bytes -/

/-- `m'` has every allocation of `m`. Its bytes can differ, but each byte that
was initialized still is. -/
@[expose] def Keeps (m m' : MemoryState) : Prop :=
  ∀ aid a, findAllocation aid m.allocations = some a →
    ∃ bytes, findAllocation aid m'.allocations = some { a with bytes } ∧
      bytes.length = a.bytes.length ∧
      ∀ i, initAt a.bytes i = true → initAt bytes i = true

theorem Keeps.refl (m : MemoryState) : Keeps m m :=
  fun _ a h => ⟨a.bytes, h, rfl, fun _ h => h⟩

theorem Keeps.trans {m m' m'' : MemoryState} (h : Keeps m m')
    (h' : Keeps m' m'') : Keeps m m'' := fun aid a hf =>
  let ⟨_, hf1, hl1, hi1⟩ := h aid a hf
  let ⟨bytes, hf2, hl2, hi2⟩ := h' aid _ hf1
  ⟨bytes, hf2, hl2.trans hl1, fun i hi => hi2 i (hi1 i hi)⟩

theorem plain_init : ∀ bs : List UInt8,
    isSliceAllInit (bs.map fun b => .init b none) = true
  | [] => rfl
  | _ :: bs => plain_init bs

/-- A write of initialized bytes, for example of integers (`plain_init`). -/
theorem Keeps.overwrite {m : MemoryState} {aid : AllocId} {a : Allocation}
    {off : Nat} {new : List AllocByte}
    (hfind : findAllocation aid m.allocations = some a)
    (hbounds : off + new.length ≤ a.bytes.length)
    (hnew : isSliceAllInit new = true) :
    Keeps m (spliced m a off new) := by
  intro id b hb
  let a' : Allocation := { a with
    bytes := a.bytes.take off ++ new ++ a.bytes.drop (off + new.length) }
  have hid : a.allocId = aid := findAllocation_allocId_eq hfind
  change ∃ bytes, findAllocation id (replaceAllocation a' m.allocations) =
    some { b with bytes } ∧ _
  cases he : Nat.beq a'.allocId id with
  | true =>
    have he : a.allocId = id := nat_eq_of_beq he
    rw [← he, hid, hfind] at hb
    cases hb
    refine ⟨a'.bytes, ?_, splice_length hbounds, fun i hi =>
      initAt_splice hnew hi⟩
    rw [← he]
    exact find_replaced (new := a') (a := a) (by
      change findAllocation a.allocId _ = _
      rw [hid]
      exact hfind)
  | false =>
    exact ⟨b.bytes, (find_other he _).trans hb, rfl, fun _ h => h⟩

private theorem find_extracted {m : MemoryState} {aid : AllocId}
    {a : Allocation} (h : findAllocation aid m.allocations = some a) :
    ∀ {allocs : List Allocation} {b : Allocation},
      findAllocation aid allocs = some b →
      (∀ c, c ∈ allocs → ∀ d,
        findAllocation c.allocId m.allocations = some d →
          d.allocId = c.allocId) →
      findAllocation aid (extractCallerAllocations m allocs) = some a
  | [], _, hb, _ => nomatch hb
  | c :: rest, b, hb, hids => by
    unfold findAllocation at hb
    unfold extractCallerAllocations
    dsimp only
    unfold findAllocation
    have hc : ((findAllocation c.allocId m.allocations).getD c).allocId =
        c.allocId := by
      cases hf : findAllocation c.allocId m.allocations with
      | none => rfl
      | some d => exact hids c (.head _) d hf
    rw [hc]
    cases he : Nat.beq c.allocId aid with
    | true => rw [nat_eq_of_beq he, h]; rfl
    | false =>
      rw [he] at hb
      exact find_extracted h hb fun c hc => hids c (.tail _ hc)

/-- The memory that the caller gets back after a run with the memory `m`. -/
theorem Keeps.caller {cm : CallerMemory} {m : MemoryState}
    (h : Keeps (entryMemoryWithCaller cm) m) :
    Keeps (entryMemoryWithCaller cm)
      (entryMemoryWithCaller (extractCallerMemory cm m)) := fun aid a hf =>
  let ⟨bytes, hf', hl, hi⟩ := h aid a hf
  ⟨bytes, find_extracted hf' hf fun _ _ _ hd => findAllocation_allocId_eq hd,
    hl, hi⟩

/-! ## References to integers -/

private theorem in_bounds {a : Allocation} {bytes : List AllocByte}
    (h : bytes.length = a.bytes.length) (off size : Nat) :
    isInBounds { a with bytes } off size = isInBounds a off size := by
  unfold isInBounds
  dsimp only
  rw [h]

/-- A slice of integers stays valid. -/
theorem slice_valid {m m' : MemoryState} {req : Mutability} {w : IntWidth}
    {s : Bool} {p : PtrVal} {len : UInt64} (hm : Keeps m m')
    (h : refValidInMem m req (.slice (.int w s)) (.slicePtr p len) = .ok ()) :
    refValidInMem m' req (.slice (.int w s)) (.slicePtr p len) = .ok () := by
  let size := len.toNat * (intLayout w).size
  -- What the check asks of the allocation.
  let check (a : Allocation) : Except FaultKind Unit :=
    match (if !a.live || !isInBounds a p.offsetBytes.toNat size ||
        !isAligned a p.offsetBytes.toNat (intLayout w).alignLog2 then
        .error (spanFaultV2 (some a) p.offsetBytes.toNat size)
      else if Mutability.beq req .mut && Nat.blt 0 size &&
          !Mutability.beq a.mutability .mut then .error .undefined
      else .ok (some a) : Except FaultKind (Option Allocation)) with
    | .error k => .error k
    | .ok none => .ok ()
    | .ok (some a) =>
      if !isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take size) then
        .error .undefined
      else .ok ()
  have hcheck : ∀ {n : MemoryState} {aid : AllocId} {a : Allocation},
      p.allocId = some aid → findAllocation aid n.allocations = some a →
      Nat.blt size isizeMaxBytes = true →
      refValidInMem n req (.slice (.int w s)) (.slicePtr p len) = check a := by
    intro n aid a hp hf hsmall
    rw [refValidInMem_slice_int_eq]
    dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck]
    rw [show layoutOfTyV2 (.int w s) = some (intLayout w) from rfl]
    dsimp only
    rw [hsmall, hp]
    dsimp only
    rw [hf, ite_bool_false (show (!true) = false from rfl)]
    dsimp only [check]
    cases (!a.live || !isInBounds a p.offsetBytes.toNat size ||
        !isAligned a p.offsetBytes.toNat (intLayout w).alignLog2) with
    | true => rfl
    | false =>
      cases (Mutability.beq req .mut && Nat.blt 0 size &&
          !Mutability.beq a.mutability .mut) with
      | true => rfl
      | false =>
        rw [ite_bool_false (rfl : false = false),
          ite_bool_false (rfl : false = false)]
        dsimp only [size]
        cases (!isSliceAllInit ((a.bytes.drop p.offsetBytes.toNat).take
            (len.toNat * (intLayout w).size))) with
        | true => rfl
        | false => rfl
  cases hsmall : Nat.blt size isizeMaxBytes with
  | false =>
    rw [refValidInMem_slice_int_eq] at h
    dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck] at h
    rw [show layoutOfTyV2 (.int w s) = some (intLayout w) from rfl] at h
    dsimp only at h
    rw [hsmall] at h
    cases h
  | true =>
    cases hp : p.allocId with
    | none =>
      rw [refValidInMem_slice_int_eq] at h
      rw [refValidInMem_slice_int_eq]
      dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck] at h
      dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck]
      rw [hp] at h
      rw [hp]
      exact h
    | some aid =>
      cases hf : findAllocation aid m.allocations with
      | none =>
        rw [refValidInMem_slice_int_eq] at h
        dsimp only [sliceFromRawPartsCheck, sliceRefRawCheck] at h
        rw [show layoutOfTyV2 (.int w s) = some (intLayout w) from rfl] at h
        dsimp only at h
        rw [hsmall, hp] at h
        dsimp only at h
        rw [hf] at h
        cases h
      | some a =>
        let ⟨bytes, hf', hl, hi⟩ := hm aid a hf
        rw [hcheck hp hf hsmall] at h
        rw [hcheck hp hf' hsmall]
        dsimp only [check] at h
        dsimp only [check]
        rw [in_bounds hl]
        change (match (if !a.live || !isInBounds a p.offsetBytes.toNat size ||
            !isAligned a p.offsetBytes.toNat (intLayout w).alignLog2 then
            .error (spanFaultV2 (some { a with bytes }) p.offsetBytes.toNat size)
          else if Mutability.beq req .mut && Nat.blt 0 size &&
              !Mutability.beq a.mutability .mut then .error .undefined
          else .ok (some { a with bytes }) :
            Except FaultKind (Option Allocation)) with
          | .error k => (.error k : Except FaultKind Unit)
          | .ok none => .ok ()
          | .ok (some a) =>
            if !isSliceAllInit
                ((a.bytes.drop p.offsetBytes.toNat).take size) then
              .error .undefined
            else .ok ()) = .ok ()
        cases h1 : (!a.live || !isInBounds a p.offsetBytes.toNat size ||
            !isAligned a p.offsetBytes.toNat (intLayout w).alignLog2) with
        | true => rw [h1] at h; cases h
        | false =>
          rw [h1] at h
          cases h2 : (Mutability.beq req .mut && Nat.blt 0 size &&
              !Mutability.beq a.mutability .mut) with
          | true => rw [h2] at h; cases h
          | false =>
            rw [h2] at h
            have hinit : isSliceAllInit
                ((a.bytes.drop p.offsetBytes.toNat).take size) = true := by
              cases h3 : isSliceAllInit
                  ((a.bytes.drop p.offsetBytes.toNat).take size) with
              | true => rfl
              | false =>
                have h : (if !isSliceAllInit
                    ((a.bytes.drop p.offsetBytes.toNat).take size) then
                  .error .undefined else .ok () : Except FaultKind Unit) =
                    .ok () := h
                rw [h3] at h
                cases h
            have hinit : isSliceAllInit
                ((bytes.drop p.offsetBytes.toNat).take size) = true :=
              window_of_initAt fun i hlt => hi _ (initAt_window hinit hlt)
            change (if !isSliceAllInit
                ((bytes.drop p.offsetBytes.toNat).take size) then
              .error .undefined else .ok () : Except FaultKind Unit) = .ok ()
            rw [hinit]
            rfl

/-- A value of type `ty` is any list of `size` initialized bytes. That holds for
integers, and for arrays and structs of integers without padding. -/
structure AnyBytes (ty : MirTy) (size align : Nat) : Prop where
  layout : layoutOfTyV2 ty = some ⟨size, align⟩
  nonempty : Nat.blt 0 size = true
  sized : isRefOrStrTy ty = false
  notFormatter : MirTy.beq ty .fmtFormatter = false
  noCell : tyContainsUnsafeCellOrAtomic ty = false
  owned : isOwnedDataTyV2 ty = true
  notKey : isKeyEnumReceiverV2 ty = false
  notView : isByteViewV2 ty = false
  noLoans : ∀ (m : MemoryState) (v : Val), keyBufferLoansV2 m ty v = .ok []
  init : ∀ {bytes : List AllocByte} {v : Val},
    decodeValV2 profileV2TargetEndian ty bytes = .ok (some v) →
      isSliceAllInit bytes = true
  decodes : ∀ {bytes : List AllocByte}, bytes.length = size →
    isSliceAllInit bytes = true → ∃ v,
      decodeValV2 profileV2TargetEndian ty bytes = .ok (some v) ∧
      ∀ m isMut vis, recOwnedValidFromV2 m isMut vis ty v = .ok ()

/-- A reference to such a value stays valid. -/
theorem AnyBytes.valid {ty : MirTy} {size align : Nat}
    (h : AnyBytes ty size align) {m m' : MemoryState} {req : Mutability}
    {p : PtrVal} (hm : Keeps m m')
    (hr : refValidInMem m req ty (.ptr p) = .ok ()) :
    refValidInMem m' req ty (.ptr p) = .ok () := by
  rw [refValidInMem_ptr_eq m req ty p h.sized h.notFormatter] at hr
  rw [refValidInMem_ptr_eq m' req ty p h.sized h.notFormatter]
  have hflat : unsupportedSizedRefV2 ty = false := by
    unfold unsupportedSizedRefV2
    rw [h.owned, Bool.or_true, Bool.not_true, Bool.and_false]
  unfold refPtrBody at hr
  unfold refPtrBody
  rw [ite_bool_false (not_cursor_option hflat), ite_bool_false h.notKey,
    ite_bool_false hflat, h.layout] at hr
  rw [ite_bool_false (not_cursor_option hflat), ite_bool_false h.notKey,
    ite_bool_false hflat, h.layout]
  dsimp only at hr
  dsimp only
  cases hp : p.allocId with
  | none =>
    rw [hp] at hr
    dsimp only at hr
    rw [h.nonempty, Bool.or_true] at hr
    cases hr
  | some aid =>
    rw [hp] at hr
    dsimp only at hr
    dsimp only
    cases hf : findAllocation aid m.allocations with
    | none => rw [hf] at hr; cases hr
    | some a =>
      let ⟨bytes, hf', hl, hi⟩ := hm aid a hf
      rw [hf] at hr
      rw [hf']
      dsimp only at hr
      dsimp only
      let ⟨hb, hr⟩ := ite_err_eq_ok hr
      let ⟨hw, hr⟩ := ite_err_eq_ok hr
      rw [h.noCell, ite_bool_false rfl] at hr
      have hbounds : isInBounds a p.offsetBytes.toNat size = true := by
        cases hin : isInBounds a p.offsetBytes.toNat size with
        | true => rfl
        | false =>
          rw [hin] at hb
          cases ha : a.live <;> rw [ha] at hb <;> cases hb
      have hinit : isSliceAllInit
          ((a.bytes.drop p.offsetBytes.toNat).take size) = true := by
        cases hd : decodeValV2 profileV2TargetEndian ty
            ((a.bytes.drop p.offsetBytes.toNat).take size) with
        | error => rw [hd] at hr; cases hr
        | ok v => cases v with
          | none => rw [hd] at hr; cases hr
          | some => exact h.init hd
      let ⟨v, hd, hv⟩ := h.decodes
        (bytes := (bytes.drop p.offsetBytes.toNat).take size)
        (list_drop_take_len _ _ _ (by
          rw [hl]
          exact Nat.le_of_ble_eq_true hbounds))
        (window_of_initAt fun i hlt => hi _ (initAt_window hinit hlt))
      have haligned : isAligned { a with bytes } p.offsetBytes.toNat align =
          isAligned a p.offsetBytes.toNat align := rfl
      rw [in_bounds hl, haligned, ite_bool_false hb, ite_bool_false hw,
        h.noCell, ite_bool_false rfl, hd]
      dsimp only
      rw [h.notView, ite_bool_false rfl, h.noLoans]
      exact hv _ _ _

private theorem payload_of_init : ∀ bytes : List AllocByte,
    isSliceAllInit bytes = true → ∃ raw, initBytes? bytes = some raw
  | [], _ => ⟨[], rfl⟩
  | .uninit :: _, h => nomatch h
  | .init b _ :: bytes, h => by
    let ⟨raw, hraw⟩ := payload_of_init bytes h
    exact ⟨b :: raw, by rw [initBytes?, hraw]⟩

private theorem init_of_payload : ∀ (bytes : List AllocByte) {raw : List UInt8},
    initBytes? bytes = some raw → isSliceAllInit bytes = true
  | [], _, _ => rfl
  | .uninit :: _, _, h => nomatch h
  | .init _ _ :: bytes, _, h => by
    unfold initBytes? at h
    cases hb : initBytes? bytes with
    | none => rw [hb] at h; cases h
    | some => exact init_of_payload bytes hb

private theorem init_of_int {w : IntWidth} {bytes : List AllocByte} {v : Val}
    (h : decodeValV2 profileV2TargetEndian (.int w false) bytes =
      .ok (some v)) : isSliceAllInit bytes = true := by
  change decodeVal profileV2TargetEndian (.int w false) bytes = _ at h
  dsimp only [decodeVal, layoutOfTy] at h
  let ⟨_, h⟩ := ite_err_eq_ok h
  rw [ite_bool_false (by cases w <;> rfl)] at h
  cases hb : initBytes? bytes with
  | none => rw [hb] at h; cases h
  | some => exact init_of_payload bytes hb

private theorem init_join : ∀ (n : Nat) (bytes : List AllocByte),
    isSliceAllInit (bytes.take n) = true →
      isSliceAllInit (bytes.drop n) = true → isSliceAllInit bytes = true
  | 0, _, _, h => h
  | _ + 1, [], _, _ => rfl
  | _ + 1, .uninit :: _, h, _ => nomatch h
  | n + 1, .init _ _ :: bytes, ht, hd => init_join n bytes ht hd

private theorem init_of_ints {w : IntWidth} {size : Nat} :
    ∀ (k : Nat) (bytes : List AllocByte) {vs : List Val},
      decodeFixedChunks size
          (decodeValV2 profileV2TargetEndian (.int w false)) k bytes =
        .ok (some vs) → isSliceAllInit bytes = true
  | 0, [], _, _ => rfl
  | 0, _ :: _, _, h => nomatch h
  | k + 1, bytes, _, h => by
    unfold decodeFixedChunks at h
    cases hv : decodeValV2 profileV2TargetEndian (.int w false)
        (bytes.take size) with
    | error => rw [hv] at h; cases h
    | ok v =>
      rw [hv] at h
      cases hvs : decodeFixedChunks size
          (decodeValV2 profileV2TargetEndian (.int w false)) k
          (bytes.drop size) with
      | error => rw [hvs] at h; cases v <;> cases h
      | ok vs =>
        rw [hvs] at h
        cases v with
        | none => cases vs <;> cases h
        | some => cases vs with
          | none => cases h
          | some =>
            exact init_join size bytes (init_of_int hv) (init_of_ints k _ hvs)

private theorem init_of_array {w : IntWidth} {k : Nat} {bytes : List AllocByte}
    {v : Val} (h : decodeValV2 profileV2TargetEndian (.array (.int w false) k)
      bytes = .ok (some v)) : isSliceAllInit bytes = true := by
  dsimp only [decodeValV2, layoutOfTyV2, layoutOfTy] at h
  let ⟨_, h⟩ := ite_err_eq_ok h
  cases hvs : decodeFixedChunks (intLayout w).size
      (decodeVal profileV2TargetEndian (.int w false)) k bytes with
  | error => rw [hvs] at h; cases h
  | ok vs => cases vs with
    | none => rw [hvs] at h; cases h
    | some => exact init_of_ints k bytes hvs

private theorem decode_ints {w : IntWidth} :
    ∀ (k : Nat) {bytes : List AllocByte},
      bytes.length = k * (intLayout w).size → isSliceAllInit bytes = true →
      ∃ vs, decodeFixedChunks (intLayout w).size
        (decodeValV2 profileV2TargetEndian (.int w false)) k bytes =
          .ok (some vs) ∧ vs.length = k
  | 0, [], _, _ => ⟨[], rfl, rfl⟩
  | 0, _ :: _, h, _ => nomatch h.trans (Nat.zero_mul _)
  | k + 1, bytes, h, hi => by
    rw [Nat.succ_mul, Nat.add_comm] at h
    have ht : (bytes.take (intLayout w).size).length = (intLayout w).size :=
      list_drop_take_len 0 _ bytes (by
        rw [Nat.zero_add, h]
        exact Nat.le_add_right _ _)
    have hd : (bytes.drop (intLayout w).size).length =
        k * (intLayout w).size := Nat.add_left_cancel
      ((drop_length _ bytes (by rw [h]; exact Nat.le_add_right _ _)).trans h)
    let ⟨raw, hraw⟩ := payload_of_init _
      (isSliceAllInit_take (intLayout w).size bytes hi)
    let ⟨vs, hvs, hlen⟩ := decode_ints k hd (isSliceAllInit_drop _ _ hi)
    have hword := LeBytesBridge.decodeVal_int_of_initBytes?
      profileV2TargetEndian w false
      (ht.trans (LeBytesBridge.intLayout_size_eq_byteSize w)) hraw
    refine ⟨.scalar ⟨w, false,
      BitVec.ofNat 128 (decodeUInt profileV2TargetEndian raw)⟩ :: vs, ?_,
      congrArg Nat.succ hlen⟩
    unfold decodeFixedChunks
    rw [show decodeValV2 profileV2TargetEndian (.int w false)
      (bytes.take (intLayout w).size) = _ from hword.1, hvs]

private theorem walk_ints (m : MemoryState) (isMut : Bool)
    (rec : List AllocId → MirTy → Val → Except FaultKind (List AllocId))
    (w : IntWidth) (s : Bool) (vis : List AllocId) : ∀ vs : List Val,
      recAllValsV2 (fun vis v => recOwnedWalkV2 m isMut rec none vis (.int w s)
        v) vis vs = .ok vis
  | [] => rfl
  | _ :: vs => walk_ints m isMut rec w s vis vs

/-- An array of unsigned integers. -/
theorem AnyBytes.array (w : IntWidth) (k : Nat)
    (hk : Nat.blt 0 (k * (intLayout w).size) = true) :
    AnyBytes (.array (.int w false) k) (k * (intLayout w).size)
      (intLayout w).alignLog2 where
  layout := rfl
  nonempty := hk
  sized := rfl
  notFormatter := rfl
  noCell := rfl
  owned := rfl
  notKey := rfl
  notView := rfl
  noLoans _ _ := rfl
  init := init_of_array
  decodes hlen hinit := by
    let ⟨vs, hvs, hl⟩ := decode_ints k hlen hinit
    refine ⟨.array vs, ?_, fun m isMut vis => ?_⟩
    · dsimp only [decodeValV2]
      rw [show layoutOfTyV2 (.int w false) = some (intLayout w) from rfl]
      dsimp only
      rw [hlen, nat_beq_refl, ite_bool_false (show (!true) = false from rfl)]
      change (match decodeFixedChunks (intLayout w).size
        (decodeValV2 profileV2TargetEndian (.int w false)) k _ with
        | .error k => Except.error k
        | .ok none => .ok none
        | .ok (some vs) => .ok (some (Val.array vs))) = _
      rw [hvs]
    · unfold recOwnedValidFromV2 recOwnedValidAtV2
      have hwalk : ∀ rec, recOwnedWalkV2 m isMut rec none vis
          (MirTy.array (.int w false) k) (Val.array vs) =
            if !Nat.beq vs.length k then .error .undefined
            else recAllValsV2 (fun vis v =>
              recOwnedWalkV2 m isMut rec none vis (.int w false) v) vis vs :=
        fun _ => rfl
      rw [hwalk, hl, nat_beq_refl,
        ite_bool_false (show (!true) = false from rfl), walk_ints]

end Anneal.MiriTreeBorrows.Ends

end

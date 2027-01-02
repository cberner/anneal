-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MiriTreeBorrows.Ends
public import Anneal.MiriTreeBorrows.Vectors

public section

/-! The heap handles that a caller has after a run. -/

namespace Anneal.MiriTreeBorrows.Handles

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas
open Anneal.MiriTreeBorrows.Fields Anneal.MiriTreeBorrows.Vectors

/-- `rs'` has only roots of `rs`, and is as disjoint as `rs`. -/
private def Part (rs' rs : List OwnedRootV2) : Prop :=
  (∀ r, r ∈ rs' → r ∈ rs) ∧
    (ownedRootsPairwiseOkV2 rs = true → ownedRootsPairwiseOkV2 rs' = true)

private theorem all_of {α : Type} {p : α → Bool} : ∀ {xs : List α},
    (∀ x, x ∈ xs → p x = true) → xs.all p = true
  | [], _ => rfl
  | x :: xs, h => by
    change (p x && xs.all p) = true
    rw [h x (.head _), all_of fun y hy => h y (.tail _ hy)]
    rfl

private theorem all_at {α : Type} {p : α → Bool} {x : α} :
    ∀ {xs : List α}, x ∈ xs → xs.all p = true → p x = true
  | _ :: _, .head _, h => bool_and_left h
  | _ :: xs, .tail _ hm, h => all_at (xs := xs) hm (bool_and_right h)

private theorem Part.keep {rs' rs : List OwnedRootV2} (h : Part rs' rs) :
    ∀ first : List OwnedRootV2, Part (first ++ rs') (first ++ rs)
  | [] => h
  | r :: first => by
    let ⟨hm, hp⟩ := h.keep first
    refine ⟨fun x hx => ?_, fun hx => ?_⟩
    · cases hx with
      | head => exact .head _
      | tail _ hx => exact .tail _ (hm x hx)
    · change ((first ++ rs').all (ownedRootPairOkV2 r) &&
        ownedRootsPairwiseOkV2 (first ++ rs')) = true
      rw [hp (bool_and_right hx),
        all_of fun x hx' => all_at (hm x hx') (bool_and_left hx)]
      rfl

private theorem Part.drop {rs' rs : List OwnedRootV2} (h : Part rs' rs) :
    ∀ first : List OwnedRootV2, Part rs' (first ++ rs)
  | [] => h
  | _ :: first =>
    let ⟨hm, hp⟩ := h.drop first
    ⟨fun x hx => .tail _ (hm x hx), fun hx => hp (bool_and_right hx)⟩

private theorem roots_filter {m : MemoryState} (p : MirTy × Val → Bool) :
    ∀ {xs : List (MirTy × Val)} {rs : List OwnedRootV2},
      ownedRootsListV2 m (xs.map (·.1)) (xs.map (·.2)) = some rs →
      ∃ rs', ownedRootsListV2 m ((xs.filter p).map (·.1))
        ((xs.filter p).map (·.2)) = some rs' ∧ Part rs' rs
  | [], rs, h => ⟨rs, h, fun _ h => h, fun h => h⟩
  | x :: xs, rs, h => by
    dsimp only [List.map] at h
    rw [Entry.owned_roots_cons] at h
    cases hx : ownedRootsV2 m x.1 x.2 with
    | none => rw [hx] at h; cases h
    | some first =>
      rw [hx] at h
      cases hr : ownedRootsListV2 m (xs.map (·.1)) (xs.map (·.2)) with
      | none => rw [hr] at h; cases h
      | some others =>
        rw [hr] at h
        cases h
        let ⟨rs', h', hpart⟩ := roots_filter p hr
        rw [show (x :: xs).filter p = match p x with
          | true => x :: xs.filter p
          | false => xs.filter p from rfl]
        cases p x with
        | true =>
          refine ⟨first ++ rs', ?_, hpart.keep first⟩
          dsimp only [List.map]
          rw [Entry.owned_roots_cons, hx, h']
          rfl
        | false => exact ⟨rs', h', hpart.drop first⟩

private theorem contains_self : ∀ {xs : List AllocId} {x : AllocId}, x ∈ xs →
    allocIdListContains x xs = true
  | _ :: _, _, .head _ => by
    unfold allocIdListContains
    rw [nat_beq_refl]
    rfl
  | _ :: _, _, .tail _ h => by
    unfold allocIdListContains
    rw [contains_self h, Bool.or_true]

private theorem any_of {α : Type} {p : α → Bool} {x : α} : ∀ {xs : List α},
    x ∈ xs → p x = true → xs.any p = true
  | _ :: xs, .head _, h => by
    change (p x || xs.any p) = true
    rw [h]
    rfl
  | y :: xs, .tail _ hm, h => by
    change (p y || xs.any p) = true
    rw [any_of hm h, Bool.or_true]

private theorem any_filter {α : Type} {p q : α → Bool} {x : α} :
    ∀ {xs : List α}, x ∈ xs → q x = true → p x = true →
      (xs.filter q).any p = true
  | _ :: xs, .head _, hq, hp => by
    unfold List.filter
    rw [hq]
    exact any_of (.head _) hp
  | y :: xs, .tail _ hm, hq, hp => by
    unfold List.filter
    cases q y with
    | true =>
      change (p y || (xs.filter q).any p) = true
      rw [any_filter hm hq hp, Bool.or_true]
    | false => exact any_filter hm hq hp

private theorem all_flat {p : AllocId → Bool} : ∀ {rs : List OwnedRootV2},
    (∀ r, r ∈ rs → r.2.2.all p = true) →
      (rs.flatMap (·.2.2)).all p = true
  | [], _ => rfl
  | r :: rs, h => by
    have happend : ∀ {xs ys : List AllocId}, xs.all p = true →
        ys.all p = true → (xs ++ ys).all p = true := by
      intro xs
      induction xs with
      | nil => exact fun _ h => h
      | cons x xs ih =>
        intro ys hx hy
        change (p x && (xs ++ ys).all p) = true
        rw [bool_and_left hx, ih (bool_and_right hx) hy]
        rfl
    exact happend (h r (.head _)) (all_flat fun r hr => h r (.tail _ hr))

private theorem zip_parts : ∀ xs : List (MirTy × Val),
    (xs.map (·.1)).zip (xs.map (·.2)) = xs
  | [] => rfl
  | x :: xs => by
    change (x.1, x.2) :: (xs.map (·.1)).zip (xs.map (·.2)) = x :: xs
    rw [zip_parts xs]

private theorem below {ok : Nat → Bool} : ∀ {n : Nat},
    (∀ i, i < n → ok i = true) → natAllBelow ok n = true
  | 0, _ => rfl
  | n + 1, h => by
    change (ok n && natAllBelow ok n) = true
    rw [h n (Nat.lt_succ_self n), below fun i hi => h i (Nat.lt_succ_of_lt hi)]
    rfl

/-- After a run that does not change the memory of its caller, those of its
arguments that `p` selects own their buffers as before. -/
theorem owned {st : StateTb} {args : List (MirTy × Val)}
    (p : MirTy × Val → Bool) (htys : st.run.argTys = args.map (·.1))
    (hvals : st.run.args = args.map (·.2))
    (h : ownedTreeOkV2 (entryMemoryWithCaller st.callerMem) st.run.argTys
      st.run.args = true) :
    ∃ rs, ownedRootsListV2 (entryMemoryWithCaller st.callerMem)
        ((args.filter p).map (·.1)) ((args.filter p).map (·.2)) = some rs ∧
      tbOwnedBuffers st st.callerMem ((args.filter p).map (·.1))
        ((args.filter p).map (·.2)) = some (rs.flatMap fun r => r.2.2) := by
  rw [htys, hvals] at h
  unfold ownedTreeOkV2 at h
  cases hr : ownedRootsListV2 (entryMemoryWithCaller st.callerMem)
      (args.map (·.1)) (args.map (·.2)) with
  | none => rw [hr] at h; cases h
  | some rs =>
    rw [hr] at h
    let ⟨rs', h', hm, hp⟩ := roots_filter p hr
    refine ⟨rs', h', ?_⟩
    unfold tbOwnedBuffers
    dsimp only
    rw [htys, hvals, hr, h']
    dsimp only
    rw [hp (bool_and_right h),
      all_of fun r hr => all_at (hm r hr) (bool_and_left h),
      all_flat fun r hr => all_of fun aid ha => by
        rw [any_of (hm r hr) (contains_self ha)]
        rfl]
    rfl

/-- If a run gave no pointer a tag of its own, no tag stands for another. -/
private theorem owner_tag {vtables : List VTableDesc} {st : StateTb} {tag : Nat}
    (h : st.run.tracked = []) : tbOwnerTag vtables st tag = tag := by
  unfold tbOwnerTag
  rw [h]
  rfl

/-- The caller can use the vector at the start of a struct, which the function
got as a mutable reference, after a run that changed neither the struct nor the
tag of the pointer to the buffer. -/
theorem vec_usable {vtables : List VTableDesc} {st : StateTb}
    {args : List (MirTy × Val)} {ty : MirTy}
    {v : Val} {tag : TbTagVal} {aid : AllocId} {a : Allocation} {off : UInt64}
    {lay : LayoutData} {l : StructLayout} {offs : List Nat} {elem : MirTy}
    {fs : List MirTy} {buf : PtrVal} {cap len : UInt64} {others : List Val}
    (htys : st.run.argTys = args.map (·.1))
    (hvals : st.run.args = args.map (·.2))
    (hfound : args.all (fun x => tyHandlesFoundTb x.1) = true)
    (hret : tyHasHeapHandleV2 ty = false)
    (hhandles : args.filter
        (fun x => tyHasHeapHandleTb x.1 && !isOwnedDataTyV2 x.1) =
      [(.ref .mut (.struct_ l (.vec elem :: fs)),
        .ptr ⟨some aid, off, .isize⟩)])
    (howned : ownedTreeOkV2 (entryMemoryWithCaller st.callerMem) st.run.argTys
      st.run.args = true)
    (hs : Stored (entryMemoryWithCaller st.callerMem) aid a off.toNat lay
      (.struct_ l (.vec elem :: fs)) (.tuple (.vec buf cap len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs)
    (hclosed : recResolveV2 none elem = some elem)
    (helem : tyHasRawPtrTb elem = false ∧ tyHasHeapHandleV2 elem = false ∧
      isBytePairTb elem = false)
    (hfs : ∀ t, t ∈ fs → ∃ w s, t = .int w s)
    (htag : ∀ b, buf.allocId = some b → ∃ root,
      tbLookupRootTag b st.allocRootTags = some root ∧
        tbLookupMemTag aid (off.toNat + vecPtrOffsetV2) st.memTags =
          some root)
    (htracked : st.run.tracked = []) :
    tbHandlesUsable vtables st (some (ty, v, tag)) st.callerMem = true := by
  let ⟨rs, hrs, howned⟩ := owned
    (fun x => tyHasHeapHandleTb x.1 && !isOwnedDataTyV2 x.1) htys hvals howned
  unfold tbHandlesUsable
  dsimp only
  rw [htracked, hret, htys, hvals, zip_parts,
    show (if false = true then ([(ty, v)], tbRecordValTags 0 0 ty v tag [])
      else ([], [])) = (([], []) : List (MirTy × Val) × List MemPtrTag) from
        rfl]
  dsimp only
  rw [List.append_nil, List.append_nil, hfound]
  rw [hhandles] at hrs howned
  rw [hhandles]
  dsimp only [List.isEmpty]
  rw [ite_false_of (fun h => nomatch h), ite_false_of (fun h => nomatch h),
    howned]
  dsimp only
  rw [vec_field_roots hs hclosed helem.2.1 hfs hrs]
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  dsimp only [List.map]
  rw [vec_field_seeds (tys := []) hs hoffs
    (by rw [helem.1, helem.2.1, helem.2.2]; rfl) hfs fun _ h => nomatch h]
  cases hb : buf.allocId with
  | none => rfl
  | some b =>
    let ⟨root, hroot, htag⟩ := htag b hb
    dsimp only
    rw [hroot]
    dsimp only [List.all]
    rw [htag, hroot]
    dsimp only
    rw [owner_tag htracked, nat_beq_refl, any_of (xs := [⟨_, _, root⟩])
      (p := fun s : MemPtrTag => Nat.beq s.tag root) (.head _)
        (nat_beq_refl root)]
    rfl

/-! ## The places of a vector -/

/-- Two places agree if they are in different allocations, have no byte in
common, or if the first one borrows from the second one, which has the root tag
and accepts the types of the first one. -/
theorem agree {st : StateTb} {before : List TbPlace} {borrows : Bool}
    {r a : TbPlace} {id id' : AllocId} {off off' size size' : Nat}
    (hr : r.span = some (id, off, size)) (ha : a.span = some (id', off', size'))
    (h : id = id' → ∀ i, i < size → off' ≤ off + i → off + i < off' + size' →
      borrows = true ∧ a.hasRootTag st = true ∧
        tbLeafFits (tbLeafAt r.ty i) (tbLeafAt a.ty (off + i - off')) = true) :
    tbPlacesAgree st before borrows r a = true := by
  unfold tbPlacesAgree tbOnCommonBytes
  rw [hr, ha]
  dsimp only [Option.getD]
  cases hid : Nat.beq id id' with
  | false => rfl
  | true =>
    refine below fun i hi => ?_
    cases h1 : Nat.blt (off + i) off' with
    | true => rfl
    | false =>
      cases h2 : Nat.ble (off' + size') (off + i) with
      | true => rfl
      | false =>
        let ⟨hborrows, hroot, hfits⟩ := h (nat_eq_of_beq hid) i hi
          (Nat.le_of_not_lt fun hlt => by
            rw [(nat_blt_iff _ _).mpr hlt] at h1
            cases h1)
          (Nat.lt_of_not_le fun hle => by
            rw [(nat_ble_iff _ _).mpr hle] at h2
            cases h2)
        have hmade : r.madeFrom st a = true := by
          unfold TbPlace.madeFrom
          rw [hroot]
          rfl
        subst hborrows
        rw [hmade, hfits]
        change (!r.writes i || true || _) = true
        rw [Bool.or_true]
        rfl

private theorem filter_none {p : TbPlace → Bool} : ∀ {xs : List TbPlace},
    (∀ x, x ∈ xs → p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
    unfold List.filter
    rw [h x (.head _)]
    exact filter_none fun y hy => h y (.tail _ hy)

private theorem find_more {aid : AllocId} {a : Allocation}
    (more : List Allocation) : ∀ {allocs : List Allocation},
      findAllocation aid allocs = some a →
        findAllocation aid (allocs ++ more) = some a
  | [], h => nomatch h
  | b :: rest, h => by
    change (if Nat.beq b.allocId aid then some b
      else findAllocation aid (rest ++ more)) = some a
    have h : (if Nat.beq b.allocId aid then some b
      else findAllocation aid rest) = some a := h
    cases hb : Nat.beq b.allocId aid with
    | true => rw [hb] at h; exact h
    | false => rw [hb] at h; exact find_more more h

private theorem memory_allocations {cm : CallerMemory} {tys : List MirTy}
    {vs : List Val} :
    (entryMemoryForArgsV2 cm tys vs).allocations = cm.allocations := by
  unfold entryMemoryForArgsV2
  dsimp only
  cases tyListHasRawPtrV2 tys <;> rfl

private theorem and_true {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]
  rfl

section Places

variable {vtables : List VTableDesc} {tmeta : TbTypeMeta} {m : MemoryState}
  {tagsAt : TbTagsAt}

private theorem no_arg_places : ∀ {vs : List Val} {tys : List MirTy}
    {tags : List TbTagVal} {i : Nat}, tyListHasRefV2 tys = false →
      tbPlaces vtables tmeta tagsAt m i vs tys tags = []
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | v :: vs, t :: ts, tags, i, h => by
    have h : (tyHasRefV2 t || tyListHasRefV2 ts) = false := h
    cases ht : tyHasRefV2 t with
    | true => rw [ht] at h; cases h
    | false =>
      rw [ht] at h
      change tbValuePlaces vtables _ _ _ v t _ _ _ _ ++
        tbPlaces vtables tmeta tagsAt m (i + 1) vs ts tags.tail = []
      rw [Ends.no_places v ht, no_arg_places (vs := vs) h]
      rfl

/-- Nothing is behind the elements of a slice without references. -/
private theorem slice_places {behind : TbPlace → Val → List TbPlace}
    {to : TbPath} {elem : MirTy} {p : PtrVal} {len : UInt64} {tag : TbTagVal}
    (helem : tyHasRefV2 elem = false) :
    (tbPlaceBehind to (.slice elem) (.slicePtr p len) tag
        { isFreeze := true } none).flatMap
        (tbPlaceAndBehind behind (.slicePtr p len)) =
      tbPlaceBehind to (.slice elem) (.slicePtr p len) tag
        { isFreeze := true } none := by
  have hone : ∀ span tag,
      tbPlaceAndBehind behind (.slicePtr p len)
        ⟨to, span, .slice elem, { isFreeze := true }, tag⟩ =
          [⟨to, span, .slice elem, { isFreeze := true }, tag⟩] :=
    fun span tag => Ends.flat_behind (k := .mut)
        (p := ⟨to, span, .slice elem, { isFreeze := true }, tag⟩) _ (by
      change (!tyHasRefV2 elem) = true
      rw [helem]
      rfl)
  change List.flatMap _ (match p.allocId with
    | none => []
    | some aid => [_]) = (match p.allocId with
      | none => []
      | some aid => [_])
  cases p.allocId with
  | none => rfl
  | some aid =>
    change tbPlaceAndBehind behind _ _ ++ [] = _
    rw [hone]
    rfl

/-- The places that a caller reaches through a mutable reference to a struct
with a vector at its start: the struct, the elements and the rest of the buffer.
The other arguments have no references. -/
theorem vec_places {aid : AllocId} {a : Allocation} {off : UInt64}
    {lay : LayoutData} {l : StructLayout} {elem : MirTy} {fs tys : List MirTy}
    {buf : PtrVal} {cap len : UInt64} {others vs : List Val} {i : Nat}
    {t : TbTagVal} {tags ts : List TbTagVal}
    (hlayout : layoutOfTyV2 (.struct_ l (.vec elem :: fs)) = some lay)
    (hfind : findAllocation aid m.allocations = some a)
    (hdecodes : decodeValV2 profileV2TargetEndian (.struct_ l (.vec elem :: fs))
      ((a.bytes.drop off.toNat).take lay.size) =
        .ok (some (.tuple (.vec buf cap len :: others))))
    (htags : tagsAt aid off.toNat (.struct_ l (.vec elem :: fs))
      (.tuple (.vec buf cap len :: others)) = .seq (t :: ts))
    (helem : tyHasRefV2 elem = false) (hfs : tyListHasRefV2 fs = false)
    (htys : tyListHasRefV2 tys = false) :
    ∃ size facts cell, tbPointeeSize (.struct_ l (.vec elem :: fs)) none
        (lookupPointeeSize i tmeta.pointeeSizes) = some size ∧
      let to : TbPath :=
        { borrowed := true, owned := true, empty := vecIsEmptyTb elem cap
          cell := cell, via := [(aid, off.toNat, size)] }
      tbPlaces vtables tmeta tagsAt m i (.ptr ⟨some aid, off, .isize⟩ :: vs)
        (.ref .mut (.struct_ l (.vec elem :: fs)) :: tys) tags =
      ⟨{ borrowed := true }, some (aid, off.toNat, size),
        .struct_ l (.vec elem :: fs), facts,
        tbExtractPtrTag? (tags.headD .none)⟩ ::
      (tbPlaceBehind to (.slice elem) (.slicePtr buf len) t
          { isFreeze := true } none ++
        tbSpareCapacity to elem buf cap len t) := by
  let S : MirTy := .struct_ l (.vec elem :: fs)
  let self : Val := .ptr ⟨some aid, off, .isize⟩
  let facts := lookupLocalFacts i tmeta.localFacts
  let known := lookupPointeeSize i tmeta.pointeeSizes
  have hload : tbLoadRefPointee m S self =
      .ok (some (.tuple (.vec buf cap len :: others))) := by
    unfold tbLoadRefPointee
    rw [hlayout]
    change (match findAllocation aid m.allocations with
      | none => .error .undefined
      | some a =>
        match decodeValV2 profileV2TargetEndian S
            ((a.bytes.drop off.toNat).take lay.size) with
        | .ok (some v) => .ok (some v)
        | .ok none => .error .undefined
        | .error k => .error k : Except FaultKind (Option Val)) = _
    rw [hfind]
    dsimp only
    rw [hdecodes]
  have hcontents : tbContents m S self =
      .ok (some (.tuple (.vec buf cap len :: others), S)) := by
    change (match tbLoadRefPointee m S self with
      | .ok (some v) => .ok (some (v, S))
      | .ok none => .ok none
      | .error k => .error k : Except FaultKind (Option (Val × MirTy))) = _
    rw [hload]
  have hsize : ∃ size, tbPointeeSize S none known = some size := by
    cases known with
    | some size => exact ⟨size, rfl⟩
    | none =>
      refine ⟨lay.size, ?_⟩
      change (if isUnsizedTy S then none else (layoutOfTyV2 S).map (·.size)) = _
      rw [hlayout]
      rfl
  let ⟨size, hsize⟩ := hsize
  let place : TbPlace := ⟨{ borrowed := true }, some (aid, off.toNat, size), S,
    facts, tbExtractPtrTag? (tags.headD .none)⟩
  let cell := place.inCell
    ((Trusted.MirSemantics.getElem? l.fieldOffsets 0).getD 0 + 0)
  let to : TbPath :=
    { borrowed := true, owned := true, empty := vecIsEmptyTb elem cap
      cell := cell, via := [(aid, off.toNat, size)] }
  have hstored : tbStoredPlaces vtables tmeta.structFieldFacts tagsAt m 31 place
      self =
        tbPlaceBehind to (.slice elem) (.slicePtr buf len) t
            { isFreeze := true } none ++
          tbSpareCapacity to elem buf cap len t := by
    unfold tbStoredPlaces
    dsimp only [place]
    rw [hcontents]
    dsimp only
    rw [htags]
    change ((tbPlaceBehind to (.slice elem) (.slicePtr buf len) t
        { isFreeze := true } none).flatMap
          (tbPlaceAndBehind _ (.slicePtr buf len)) ++
          tbSpareCapacity to elem buf cap len t) ++
        tbFieldPlaces vtables tmeta.structFieldFacts _ _ _ _ 1 others fs ts = _
    rw [Ends.no_field_places others hfs, List.append_nil, slice_places helem]
  refine ⟨size, facts, cell, hsize, ?_⟩
  change (tbPlaceAndBehind (tbStoredPlaces vtables tmeta.structFieldFacts tagsAt
      m 31) self ⟨{ borrowed := true }, (tbPointeeSize S none known).map
        (fun n => (aid, off.toNat, n)), S, facts,
          tbExtractPtrTag? (tags.headD .none)⟩ ++ []) ++
    tbPlaces vtables tmeta tagsAt m (i + 1) vs tys tags.tail = _
  rw [hsize, no_arg_places htys, List.append_nil, List.append_nil]
  exact congrArg (List.cons place) hstored

/-- In the caller memory of a claim, a vector whose pointer leads to an
allocation has a buffer there. `emptyVecsPlainTb` says that. The claims about a
safe function whose runs give the pointers of the caller no tags of their own
have this condition (`asksPlainVecsTb`). For an unsafe function, the contract
has to ask it. -/
theorem vec_has_room {cm : CallerMemory} {aid : AllocId} {a : Allocation}
    {off : UInt64} {lay : LayoutData} {l : StructLayout} {elem : MirTy}
    {fs tys : List MirTy} {buf : PtrVal} {cap len : UInt64}
    {others vs : List Val}
    (h : emptyVecsPlainTb (.ref .mut (.struct_ l (.vec elem :: fs)) :: tys)
      (.ptr ⟨some aid, off, .isize⟩ :: vs) cm = true)
    (hs : Stored (entryMemoryWithCaller cm) aid a off.toNat lay
      (.struct_ l (.vec elem :: fs)) (.tuple (.vec buf cap len :: others)))
    (helem : tyHasRefV2 elem = false) (hfs : tyListHasRefV2 fs = false)
    (hargs : tyListHasRefV2 tys = false) :
    ∀ b, buf.allocId = some b → vecIsEmptyTb elem cap = false := by
  intro b hb
  unfold emptyVecsPlainTb at h
  let ⟨_, _, _, _, hplaces⟩ := vec_places (vtables := [])
    (tmeta := { localFacts := [] })
    (i := 1) (vs := vs) (aid := aid) (tags := [])
    (tagsAt := fun _ _ _ => tbStampValFromRoots [])
    (m := entryMemoryForArgsV2 cm (.ref .mut (.struct_ l (.vec elem :: fs)) ::
      tys) (.ptr ⟨some aid, off, .isize⟩ :: vs))
    hs.layout (memory_allocations.symm ▸ hs.find) hs.decodes rfl helem hfs hargs
  rw [hplaces] at h
  cases buf with
  | mk id start width =>
    cases hb
    have h := bool_and_left (bool_and_right h)
    cases hempty : vecIsEmptyTb elem cap with
    | false => rfl
    | true =>
      dsimp only at h
      rw [hempty] at h
      cases h

/-- A run that got a mutable reference to a struct with a vector at its start,
and no other pointer, used it as it may if it used no byte beside the struct
through that reference. The vector has room if its pointer leads to an
allocation (`vec_has_room`). -/
theorem vec_pointers_kept {st : StateTb} {aid : AllocId} {a : Allocation}
    {off : UInt64} {lay : LayoutData} {l : StructLayout} {elem : MirTy}
    {fs tys : List MirTy} {offs : List Nat} {buf : PtrVal} {cap len : UInt64}
    {others vs : List Val} {self : Nat}
    (htys : st.run.argTys = .ref .mut (.struct_ l (.vec elem :: fs)) :: tys)
    (hvals : st.run.args = .ptr ⟨some aid, off, .isize⟩ :: vs)
    (hs : Stored (entryMemoryWithCaller st.callerMem) aid a off.toNat lay
      (.struct_ l (.vec elem :: fs)) (.tuple (.vec buf cap len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs) (helem : tyHasRefV2 elem = false)
    (hfs : tyListHasRefV2 fs = false) (hargs : tyListHasRefV2 tys = false)
    (htracked : st.run.tracked = [])
    (hroom : ∀ b, buf.allocId = some b → vecIsEmptyTb elem cap = false)
    (hself : tbExtractPtrTag? (st.run.argTags.headD .none) = some self)
    (hused : ∀ size, tbPointeeSize (.struct_ l (.vec elem :: fs)) none
      (lookupPointeeSize 1 st.run.tmeta.pointeeSizes) = some size →
        tbOnlyUsed st aid off.toNat size self = true) :
    tbPointersKept vtables st = true := by
  let ⟨size, facts, cell, hsize, h⟩ := vec_places (vtables := vtables)
    (tmeta := st.run.tmeta) (i := 1) (vs := vs) (aid := aid)
    (tagsAt := fun aid off ty v => tbReadValTags aid off ty v st.run.memTags)
    (tags := st.run.argTags) (t := .ptrTag (tbLookupMemTag aid
      (off.toNat + vecPtrOffsetV2) st.run.memTags))
    (m := entryMemoryForArgsV2 st.callerMem
      (.ref .mut (.struct_ l (.vec elem :: fs)) :: tys)
      (.ptr ⟨some aid, off, .isize⟩ :: vs))
    hs.layout (memory_allocations.symm ▸ hs.find) hs.decodes
    (by rw [hoffs]; rfl :
      TbTagVal.seq (tbReadFieldTags aid off.toNat _ _ l.fieldOffsets _) = _)
    helem hfs hargs
  unfold tbPointersKept tbPlacesBefore tbArgPlaces
  dsimp only
  rw [htys, hvals, htracked, h, hself]
  refine and_true (and_true (hused size hsize) (all_of fun p hp => ?_))
    (Bool.or_true _)
  have howned : (p.path.owned && !p.path.empty) = true := by
    cases buf with
    | mk id start width =>
      cases id with
      | none => cases hp
      | some b =>
        have hroom := hroom b rfl
        cases hp with
        | head => rw [hroom]; rfl
        | tail _ hp =>
          have hp : p ∈ tbSpareCapacity _ elem _ cap len _ := hp
          unfold tbSpareCapacity at hp
          dsimp only at hp
          cases hl : layoutOfTyV2 elem with
          | none => rw [hl] at hp; cases hp
          | some _ =>
            rw [hl] at hp
            cases hp with
            | head => rw [hroom]; rfl
            | tail _ hp => cases hp
  rw [howned]
  rfl

/-- The caller shares neither the vector nor its buffer. -/
theorem vec_shared_kept {st : StateTb} {aid : AllocId} {a : Allocation}
    {off : UInt64} {lay : LayoutData} {l : StructLayout} {elem : MirTy}
    {fs tys : List MirTy} {offs : List Nat} {buf : PtrVal} {cap len : UInt64}
    {others vs : List Val}
    (htys : st.run.argTys = .ref .mut (.struct_ l (.vec elem :: fs)) :: tys)
    (hvals : st.run.args = .ptr ⟨some aid, off, .isize⟩ :: vs)
    (hs : Stored (entryMemoryWithCaller st.callerMem) aid a off.toNat lay
      (.struct_ l (.vec elem :: fs)) (.tuple (.vec buf cap len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs) (helem : tyHasRefV2 elem = false)
    (hfs : tyListHasRefV2 fs = false) (hargs : tyListHasRefV2 tys = false) :
    (tbPlacesBefore vtables st st.run.argTys).all (tbReadOnlyKept st) =
      true := by
  let ⟨size, facts, cell, _, h⟩ := vec_places (vtables := vtables)
    (tmeta := st.run.tmeta) (i := 1) (vs := vs) (aid := aid)
    (tagsAt := fun aid off ty v => tbReadValTags aid off ty v st.run.memTags)
    (tags := st.run.argTags) (t := .ptrTag (tbLookupMemTag aid
      (off.toNat + vecPtrOffsetV2) st.run.memTags))
    (m := entryMemoryForArgsV2 st.callerMem
      (.ref .mut (.struct_ l (.vec elem :: fs)) :: tys)
      (.ptr ⟨some aid, off, .isize⟩ :: vs))
    hs.layout (memory_allocations.symm ▸ hs.find) hs.decodes
    (by rw [hoffs]; rfl :
      TbTagVal.seq (tbReadFieldTags aid off.toNat _ _ l.fieldOffsets _) = _)
    helem hfs hargs
  unfold tbPlacesBefore tbArgPlaces
  dsimp only
  rw [htys, hvals, h]
  refine and_true rfl (all_of fun p hp => ?_)
  have ⟨hunique, hstored⟩ : p.path.unique = true ∧ p.path.stored = false := by
    cases buf with
    | mk id start width =>
      cases id with
      | none => cases hp
      | some b =>
        cases hp with
        | head => exact ⟨rfl, rfl⟩
        | tail _ hp =>
          have hp : p ∈ tbSpareCapacity _ elem _ cap len _ := hp
          unfold tbSpareCapacity at hp
          dsimp only at hp
          cases hl : layoutOfTyV2 elem with
          | none => rw [hl] at hp; cases hp
          | some _ =>
            rw [hl] at hp
            cases hp with
            | head => exact ⟨rfl, rfl⟩
            | tail _ hp => cases hp
  unfold tbReadOnlyKept
  rw [hunique, hstored]
  exact Bool.or_true _

/-- Whether `r` is part of the first `size` bytes of the buffer `buf`, behind a
returned reference, and has only integers. -/
@[expose] def IsPart (buf : PtrVal) (size : Nat) (r : TbPlace) : Prop :=
  (r.path.borrowed = true ∧ r.path.via = [] ∧
      tyHasHeapHandleTb r.ty = false) ∧
    (∃ b off n, buf.allocId = some b ∧ r.span = some (b, off, n) ∧
      buf.offsetBytes.toNat ≤ off ∧
        off + n ≤ buf.offsetBytes.toNat + size) ∧
    ∀ i, ∃ w s j, tbLeafAt r.ty i = (.int w s, j)

/-- A caller whose vector of integers a run did not change can use disjoint
parts of it that the run returned. The integers have `size` bytes. -/
theorem vec_places_kept {st : StateTb} {ty : MirTy} {v : Val} {tag : TbTagVal}
    {aid : AllocId} {a : Allocation} {off : UInt64} {lay : LayoutData}
    {l : StructLayout} {w : IntWidth} {s : Bool} {fs tys : List MirTy}
    {offs : List Nat} {buf : PtrVal} {cap len : UInt64} {others vs : List Val}
    {size : Nat}
    (htys : st.run.argTys = .ref .mut (.struct_ l (.vec (.int w s) :: fs)) ::
      tys)
    (hvals : st.run.args = .ptr ⟨some aid, off, .isize⟩ :: vs)
    (hs : Stored (entryMemoryWithCaller st.callerMem) aid a off.toNat lay
      (.struct_ l (.vec (.int w s) :: fs))
      (.tuple (.vec buf cap len :: others)))
    (hoffs : l.fieldOffsets = 0 :: offs)
    (hapart : ∀ b, buf.allocId = some b → aid ≠ b)
    (hfs : tyListHasRefV2 fs = false)
    (hargs : tyListHasRefV2 tys = false)
    (hrest : tyListHasRefV2 (tbKeptTyList tys) = false)
    (hsize : tbPointeeSize (.slice (.int w s)) (some len.toNat) none =
      some size)
    (htag : ∀ b, buf.allocId = some b → ∃ root,
      tbLookupRootTag b st.allocRootTags = some root ∧
        tbLookupMemTag aid (off.toNat + vecPtrOffsetV2) st.memTags =
          some root ∧
        tbLookupMemTag aid (off.toNat + vecPtrOffsetV2) st.run.memTags =
          some root)
    (hparts : ∀ tagsAt r,
      r ∈ tbPlaces vtables st.run.tmeta tagsAt st.mem 0 [v] [ty] [tag] →
        IsPart buf size r ∧ tbPlaceUsable st r = true)
    (hpairs : ∀ tagsAt before, tbAllPairs (tbPlacesAgree st before false)
      (tbPlaces vtables st.run.tmeta tagsAt st.mem 0 [v] [ty] [tag]) = true) :
    tbPlacesKept vtables st (some (ty, v, tag)) st.callerMem = true := by
  let S : MirTy := .struct_ l (.vec (.int w s) :: fs)
  let self : Val := .ptr ⟨some aid, off, .isize⟩
  have hplaces : ∀ (cm : CallerMemory) (tagsAt : TbTagsAt) (t : TbTagVal) ts,
      findAllocation aid cm.allocations = some a →
      tagsAt aid off.toNat S (.tuple (.vec buf cap len :: others)) =
        .seq (t :: ts) →
      (∀ b, buf.allocId = some b →
        tbExtractPtrTag? t = tbLookupRootTag b st.allocRootTags) →
      ∀ p, p ∈ tbArgPlaces vtables st tagsAt (tbKeptTyList st.run.argTys) cm →
        p.path.unique = true ∧ p.path.stored = false ∧
          ∀ r before, IsPart buf size r →
            tbPlacesAgree st before true r p = true := by
    intro cm tagsAt t ts hfind ht hroot p hp
    unfold tbArgPlaces at hp
    dsimp only at hp
    have hkept : tbKeptTyList (.ref .mut S :: tys) =
        .ref .mut S :: tbKeptTyList tys := by
      change (if tyHasHeapHandleV2 (.ref .mut S) && false then .unit
        else .ref .mut S : MirTy) :: _ = _
      rw [Bool.and_false]
      rfl
    rw [htys, hvals, hkept] at hp
    let ⟨size, facts, cell, _, h⟩ := vec_places (vtables := vtables)
      (tmeta := st.run.tmeta) (i := 1) (vs := vs) (aid := aid)
      (tags := st.run.argTags)
      (m := entryMemoryForArgsV2 cm (.ref .mut S :: tys) (self :: vs)) hs.layout
      (memory_allocations.symm ▸ hfind) hs.decodes ht rfl hfs hrest
    have hp := (h ▸ hp : _)
    cases hp with
    | head =>
      refine ⟨rfl, rfl, fun r before hr => ?_⟩
      let ⟨_, ⟨b, _, _, hb, hspan, _⟩, _⟩ := hr
      exact agree hspan rfl fun he => absurd he.symm (hapart b hb)
    | tail _ hp =>
      cases buf with
      | mk id start width =>
        cases id with
        | none => cases hp
        | some b =>
          let ⟨root, hrootb, _, _⟩ := htag b rfl
          have hroots : ∀ (path : TbPath) (off size : Nat) (ty : MirTy)
              (facts : MiriTypeFacts),
              TbPlace.hasRootTag st ⟨path, some (b, off, size), ty, facts,
                tbExtractPtrTag? t⟩ = true := by
            intro path off size ty facts
            unfold TbPlace.hasRootTag
            dsimp only
            rw [hroot b rfl, hrootb]
            dsimp only
            rw [hrootb]
            exact nat_beq_refl root
          have hfits : ∀ {u : MirTy × Nat}, (∃ w s j, u = (.int w s, j)) →
              ∀ j, tbLeafFits u (tbLeafAt (.slice (.int w s)) j) = true :=
            fun ⟨_, _, _, hu⟩ _ => by rw [hu]; rfl
          cases hp with
          | head =>
            refine ⟨rfl, rfl, fun r before hr => ?_⟩
            let ⟨_, ⟨_, _, _, _, hspan, _⟩, hint⟩ := hr
            exact agree hspan rfl fun _ i _ _ _ =>
              ⟨rfl, hroots _ _ _ _ _, hfits (hint i) _⟩
          | tail _ hp =>
            cases hp with
            | head =>
              refine ⟨rfl, rfl, fun r before hr => ?_⟩
              let ⟨_, ⟨_, _, _, _, hspan, _⟩, _⟩ := hr
              exact agree hspan rfl fun _ _ _ _ _ =>
                ⟨rfl, hroots _ _ _ _ _, rfl⟩
            | tail _ hp => cases hp
  have hbefore := hplaces st.callerMem
    (fun aid off ty v => tbReadValTags aid off ty v st.run.memTags) _ _ hs.find
    (by rw [hoffs]; rfl :
      TbTagVal.seq (tbReadFieldTags aid off.toNat _ _ l.fieldOffsets _) = _)
    fun b hb => by
      let ⟨root, hroot, _, hmem⟩ := htag b hb
      rw [hroot]
      exact hmem
  have hnow := hplaces (tbWithConstants st st.callerMem)
    (fun aid off ty v => tbReadValTags aid off ty v st.memTags) _ _
    (find_more _ hs.find)
    (by rw [hoffs]; rfl :
      TbTagVal.seq (tbReadFieldTags aid off.toNat _ _ l.fieldOffsets _) = _)
    fun b hb => by
      let ⟨root, hroot, hmem, _⟩ := htag b hb
      rw [hroot]
      exact hmem
  have hagrees : ∀ {ps before : List TbPlace} {r : TbPlace}
      {borrows : TbPlace → Bool}, IsPart buf size r →
      (∀ p, p ∈ ps → borrows p = p.path.unique) →
      (∀ p, p ∈ ps → p.path.unique = true ∧ p.path.stored = false ∧
        ∀ r before, IsPart buf size r →
          tbPlacesAgree st before true r p = true) →
      ps.all (fun a => tbPlacesAgree st before (borrows a) r a) = true :=
    fun hr hb h => all_of fun p hp => by
      let ⟨hu, _, hagree⟩ := h p hp
      rw [hb p hp, hu]
      exact hagree _ _ hr
  have hhad : ∀ r, IsPart buf size r →
      tbPlaceHad st (tbPlacesBefore vtables st st.run.argTys) r = true := by
    intro r ⟨_, ⟨b, start, n, hb, hspan, hfirst, hlast⟩, _⟩
    let ⟨root, hroot, _, hmem⟩ := htag b hb
    let ⟨_, _, _, _, h⟩ := vec_places (vtables := vtables)
      (tmeta := st.run.tmeta) (i := 1) (vs := vs) (aid := aid)
      (tagsAt := fun aid off ty v => tbReadValTags aid off ty v st.run.memTags)
      (tags := st.run.argTags) (t := .ptrTag (tbLookupMemTag aid
        (off.toNat + vecPtrOffsetV2) st.run.memTags))
      (m := entryMemoryForArgsV2 st.callerMem (.ref .mut S :: tys) (self :: vs))
      hs.layout (memory_allocations.symm ▸ hs.find) hs.decodes
      (by rw [hoffs]; rfl :
        TbTagVal.seq (tbReadFieldTags aid off.toNat _ _ l.fieldOffsets _) = _)
      rfl hfs hargs
    unfold tbPlaceHad
    rw [hspan]
    refine (bool_or_eq_true_iff _ _).mpr (.inr (below fun i hi => ?_))
    unfold tbPlacesBefore tbArgPlaces
    dsimp only
    rw [htys, hvals]
    refine (congrArg (fun ps : List TbPlace => (ps.filter (r.madeFrom st)).any
      (fun p => p.hasByte b (start + i))) h).trans ?_
    cases buf with
    | mk id first width =>
      cases hb
      refine any_filter (.tail _ (.head _)) ?_ ?_
      · unfold TbPlace.madeFrom TbPlace.hasRootTag
        dsimp only [tbExtractPtrTag?]
        rw [hsize, hmem]
        dsimp only [Option.map]
        rw [hroot]
        dsimp only
        rw [nat_beq_refl]
        rfl
      · unfold TbPlace.hasByte
        dsimp only
        rw [hsize]
        exact and_true (and_true (nat_beq_refl b) (Nat.ble_eq_true_of_le
          (Nat.le_trans hfirst (Nat.le_add_right _ _))))
          (Nat.ble_eq_true_of_le (Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left hi _) hlast))
  unfold tbPlacesKept
  dsimp only
  rw [filter_none fun p hp => (hnow p hp).2.1, List.append_nil]
  refine and_true (and_true (and_true (and_true (all_of fun r hr => ?_)
    (all_of fun r hr => ?_)) rfl) (hpairs _ _)) rfl
  · let ⟨hpart, husable⟩ := hparts _ r hr
    exact and_true (and_true husable (hhad r hpart))
      (hagrees hpart (fun _ _ => rfl) hbefore)
  · let ⟨hpart, _⟩ := hparts _ r hr
    refine and_true (hagrees hpart (fun p _ => ?_) hnow) ?_
    · rw [hpart.1.1, hpart.1.2.1]
      exact (Bool.and_true _).trans (Bool.and_true _)
    · rw [hpart.1.1, hpart.1.2.2]
      rfl

end Places

end Anneal.MiriTreeBorrows.Handles

end

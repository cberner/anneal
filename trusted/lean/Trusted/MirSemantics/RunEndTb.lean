-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
module
prelude
public import Init.NotationExtra
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.TreeBorrows
public import Trusted.MirSemantics.State

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# The End of a Tree Borrows Run (`Trusted.MirSemantics.RunEndTb`)

A function can run without undefined behavior and still leave its caller
references with which safe code causes some, for example a `&mut u8` to a
`bool`. The Reference calls the `unsafe` code of such a function unsound
(`src/behavior-considered-undefined.md:12-16`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`):

> "It is the programmer's responsibility when writing `unsafe` code to ensure
> that any safe code interacting with the `unsafe` code cannot trigger these
> behaviors. `unsafe` code that satisfies this property for any safe client is
> called *sound*; if `unsafe` code can be misused by safe code to exhibit
> undefined behavior, it is *unsound*."

`tbCallerSafe` refuses such a run. It asks four things:

- Every reference that the caller passed, or finds behind one, is still valid
  (`tbArgsValidAfter`).
- The caller may use the references that the run returned or stored, as their
  types permit (`tbPlaceUsable`).
- No use of one reference breaks another one (`tbPlacesAgree`).
- Every function pointer that the caller finds points to a function, and every
  `str` is UTF-8 (`tbPromisesKept`).

Of a run that uses raw pointers, it asks three more:

- Each `Vec` of the caller owns its buffer alone (`tbHandlesUsable`).
- The run wrote to no buffer that the caller only lent to it (`tbLentUsable`).
- The run wrote to no place behind a stored reference that the caller shares
  with others (`tbReadOnlyKept`).

It refuses every such run that may have a `Vec` with an `UnsafeCell` inside or
around it (`TbTypeMeta.cellVecs`).

It asks nothing of a run in which no body uses raw pointers, calls
`from_raw_parts`, or makes a reference or function pointer with `transmute`
(`bodyMayBreakRefsTb`). The borrow checker has checked all that such a run does
with references, and this model trusts it like the rest of the compiler,
although it has known errors (such as rust-lang/rust#25860). It also asks
nothing of a run with arguments that no safe caller has (`tbPlacesClash`).

The end check concerns values and borrow states at the end of the run. Capture
does not record lifetimes, so it does not reason about them (#142).
-/

/-- How a caller reaches a place. -/
structure TbPath where
  /-- Only through mutable references and data that it owns. As long as the
  caller uses them, nothing else can access the place. -/
  unique : Bool := true
  /-- Through a reference, and not only through data that it owns. -/
  borrowed : Bool := false
  /-- Through a reference that is stored in memory, and not only through one
  that the caller passed or got. -/
  stored : Bool := false
  /-- Through something that is stored in an `UnsafeCell`. If the caller shares
  the cell, others can use the place through it. -/
  cell : Bool := false
  /-- The places that it goes through, each with its allocation, offset, and
  size. The references to the next one are stored there. -/
  via : List (AllocId × Nat × Nat) := []

/-- A place that a caller can use through a reference or as the buffer of a
`Vec` or `Box`. -/
structure TbPlace where
  path : TbPath
  /-- The allocation, the offset in it and the size in bytes. `none` if this
  model does not know them. -/
  span : Option (AllocId × Nat × Nat)
  /-- The type of the place, such as `[T]` for `&[T]` or `Vec<T>`. -/
  ty : MirTy
  /-- Which bytes are in an `UnsafeCell`. -/
  facts : MiriTypeFacts := { isFreeze := true }
  /-- The Tree Borrows tag of the reference, or of the pointer to the buffer. -/
  tag : Option Nat := none

/-- A place that this model does not know, behind a value of the type `ty` that
it does not look into. No run may leave one to its caller (`tbPlacesKept`). -/
def TbPlace.unknown (path : TbPath) (ty : MirTy) : TbPlace :=
  { path := { path with stored := true }, span := none, ty := ty }

/-- The type of the values in the place `p`, of which a slice has many. -/
noncomputable def TbPlace.elemTy (p : TbPlace) : MirTy :=
  match p.ty with
  | .slice t => t
  | ty => ty

/-- Whether byte `i` of the place `p` is in an `UnsafeCell` or behind one, so
that it can change while a shared reference to `p` exists. -/
noncomputable def TbPlace.inCell (p : TbPlace) (i : Nat) : Bool :=
  p.path.cell ||
    !p.facts.isFreeze &&
      (p.facts.freezeSpans.isEmpty ||
        tbSpansHaveUnfrozen i 1 p.facts.freezeSpans)

/-- Whether others can change byte `i` of the place `p` while the caller has a
reference to it, because the byte is in an `UnsafeCell` that the caller
shares. -/
noncomputable def TbPlace.shares (p : TbPlace) (i : Nat) : Bool :=
  !p.path.unique && p.inCell i

/-- Whether the caller may write byte `i` of the place `p`: only it can use the
place, or the byte is in an `UnsafeCell`. -/
noncomputable def TbPlace.writes (p : TbPlace) (i : Nat) : Bool :=
  p.path.unique || p.inCell i

/-- The reference `v : &pt` as one to the type that a trait object hides, which
its vtable names. -/
noncomputable def tbConcrete (vtables : List VTableDesc) (pt : MirTy)
    (v : Val) : MirTy × Val :=
  match pt, v with
  | .dynTrait tid, .dynPtr p vtId =>
    match getElem? vtables vtId with
    | some vt =>
      if Nat.beq vt.traitId tid then (vt.concreteTy, .ptr p) else (pt, v)
    | none => (pt, v)
  | _, _ => (pt, v)

/-- The place at the end of `path` that the reference `v : &pt` with the tag
`tag` points to. A pointer without provenance points to no memory. -/
noncomputable def tbPlaceBehind (path : TbPath) (pt : MirTy) (v : Val)
    (tag : TbTagVal) (facts : MiriTypeFacts) (ptSizeOpt : Option Nat) :
    List TbPlace :=
  let place (p : PtrVal) (len : Option Nat) : List TbPlace :=
    match p.allocId with
    | none => []
    | some aid =>
      let size := tbPointeeSize pt len ptSizeOpt
      [⟨path, size.map (fun n => (aid, p.offsetBytes.toNat, n)), pt, facts,
        tbExtractPtrTag? tag⟩]
  match v with
  | .ptr p => place p none
  | .slicePtr p len => place p (some len.toNat)
  | _ => [{ path := path, span := none, ty := pt }]

/-- The place `p` that `v` points to, and those that the caller reaches through
what is stored there, which `behind` gives. -/
noncomputable def tbPlaceAndBehind (behind : TbPlace → Val → List TbPlace)
    (v : Val) (p : TbPlace) : List TbPlace :=
  p :: if tyHasRefV2 p.elemTy then behind p v else []

/-- The rest of the buffer of a `Vec<t>` after its `len` elements. It belongs to
the `Vec` too, but holds no values, so its type here is that of padding. -/
noncomputable def tbSpareCapacity (path : TbPath) (t : MirTy) (p : PtrVal)
    (cap len : UInt64) (tag : TbTagVal) : List TbPlace :=
  match p.allocId, layoutOfTyV2 t with
  | some aid, some l =>
    let off := p.offsetBytes.toNat + len.toNat * l.size
    [⟨path, some (aid, off, (cap.toNat - len.toNat) * l.size), .unit,
      { isFreeze := true }, tbExtractPtrTag? tag⟩]
  | _, _ => []

mutual
  /-- The places that the caller reaches through the value `v : ty` with the
  tags `tag` at the end of `path`. `behind p v` gives those that it reaches
  through what is stored in the place `p` that `v` points to. `cells i` says
  whether byte `i` of the value itself is in an `UnsafeCell`. -/
  noncomputable def tbValuePlaces (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (behind : TbPlace → Val → List TbPlace) (path : TbPath) :
      Val → MirTy → TbTagVal → (Nat → Bool) → MiriTypeFacts → Option Nat →
        List TbPlace
    | v, .ref k pt, tag, cells, facts, ptSizeOpt =>
      let isMut := Mutability.beq k .mut
      let to := { path with
        unique := path.unique && isMut, borrowed := true,
        stored := !path.via.isEmpty, cell := cells 0 && isMut }
      -- The model does not know where the hidden type has an `UnsafeCell`.
      let facts : MiriTypeFacts := match pt with
        | .dynTrait _ => { isFreeze := false }
        | _ => facts
      let (pt, v) := tbConcrete vtables pt v
      (tbPlaceBehind to pt v tag facts ptSizeOpt).flatMap
        (tbPlaceAndBehind behind v)
    | .vec p cap len, .vec t, tag, cells, _, _ =>
      let to := { path with cell := cells 0 }
      (tbPlaceBehind to (.slice t) (.slicePtr p len) tag
          { isFreeze := true } none).flatMap
          (tbPlaceAndBehind behind (.slicePtr p len)) ++
        tbSpareCapacity to t p cap len tag
    | .boxPtr p len, .box pt, tag, cells, _, _ =>
      let to := { path with cell := cells 0 }
      let v := match len with
        | some len => .slicePtr p len
        | none => .ptr p
      (tbPlaceBehind to pt v tag { isFreeze := true } none).flatMap
        (tbPlaceAndBehind behind v)
    | .tuple vs, .tuple ts, tag, cells, _, _ =>
      tbFieldPlaces vtables sff behind path (fun _ => { isFreeze := true })
        (fun _ => cells) 0 vs ts
        (match tag with | .seq tags => tags | _ => [])
    | .tuple vs, .struct_ l ts, tag, cells, _, _ =>
      tbFieldPlaces vtables sff behind path
        (fun i => lookupStructFieldFacts l.id i sff)
        (fun i j => cells ((getElem? l.fieldOffsets i).getD 0 + j)) 0 vs ts
        (match tag with | .seq tags => tags | _ => [])
    | .array vs, .array t _, tag, cells, _, _ =>
      let size := match layoutOfTyV2 t with
        | some l => l.size
        | none => 0
      tbFieldPlaces vtables sff behind path (fun _ => { isFreeze := true })
        (fun i j => cells (i * size + j)) 0 vs (vs.map (fun _ => t))
        (match tag with | .seq tags => tags | _ => [])
    | .optionVal none, .option _, _, _, _, _ => []
    | .optionVal (some v), .option t, tag, cells, _, _ =>
      tbValuePlaces vtables sff behind path v t
        (match tag with | .some tag => tag | _ => .none)
        (fun j => cells ((tbOptionSomeOffset t).getD 0 + j))
        { isFreeze := true } none
    | .adtVal i v, .adtEnum l ts, tag, cells, _, _ =>
      match getElem? ts i with
      | some t =>
        tbValuePlaces vtables sff behind path v t
          (match tag with | .some tag => tag | _ => .none) cells
          { isFreeze := true } none
      | none =>
        if tyListHasRefV2 ts then [.unknown path (.adtEnum l ts)] else []
    | _, ty, _, _, _, _ => if tyHasRefV2 ty then [.unknown path ty] else []

  noncomputable def tbFieldPlaces (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (behind : TbPlace → Val → List TbPlace) (path : TbPath)
      (facts : Nat → MiriTypeFacts) (cells : Nat → Nat → Bool) :
      Nat → List Val → List MirTy → List TbTagVal → List TbPlace
    | i, v :: vs, t :: ts, tags =>
      tbValuePlaces vtables sff behind path v t (tags.headD .none) (cells i)
          (facts i) none ++
        tbFieldPlaces vtables sff behind path facts cells (i + 1) vs ts
          tags.tail
    | _, _, _, _ => []
end

/-- What the reference `v : &pt` points to in `m`, with its type. A slice is an
array here. `none` for a pointer without provenance. -/
noncomputable def tbContents (m : MemoryState) (pt : MirTy) (v : Val) :
    Except FaultKind (Option (Val × MirTy)) :=
  match pt, v with
  | .slice t, .slicePtr p len =>
    match heapElemsOfV2 m t p len.toNat with
    | .ok vs => .ok (some (.array vs, .array t vs.length))
    | .error k => .error k
  | _, _ =>
    match tbLoadRefPointee m pt v with
    | .ok (some v) => .ok (some (v, pt))
    | .ok none => .ok none
    | .error k => .error k

/-- The tags of the references in a value `v : ty` that is stored at a position
of an allocation. -/
abbrev TbTagsAt := AllocId → Nat → MirTy → Val → TbTagVal

/-- The places that the caller reaches through what is stored in the place `p`
that `v` points to. Follows at most `n` references or buffers in a row and does
not know the places behind more. -/
noncomputable def tbStoredPlaces (vtables : List VTableDesc)
    (sff : List ((Nat × Nat) × MiriTypeFacts)) (tagsAt : TbTagsAt)
    (m : MemoryState) : Nat → TbPlace → Val → List TbPlace
  | n, p, v =>
    let path := { p.path with via := p.span.toList ++ p.path.via }
    match tbContents m p.ty v, n, p.span with
    | .ok none, _, _ => []
    | .ok (some (v, ty)), n + 1, some (aid, off, _) =>
      tbValuePlaces vtables sff (tbStoredPlaces vtables sff tagsAt m n) path
        v ty (tagsAt aid off ty v) p.inCell { isFreeze := true } none
    | .ok (some _), 0, _ | .ok (some _), _ + 1, none | .error _, _, _ =>
      [.unknown path p.ty]

/-- The places that a caller with the memory `m` reaches through the values
`vs : tys` with the tags `tags`, the locals of a body from number `idx` on. A
type has to nest more than 32 references or buffers before the model does not
know all of them. -/
noncomputable def tbPlaces (vtables : List VTableDesc) (tmeta : TbTypeMeta)
    (tagsAt : TbTagsAt) (m : MemoryState) :
    Nat → List Val → List MirTy → List TbTagVal → List TbPlace
  | idx, v :: vs, ty :: tys, tags =>
    let sff := tmeta.structFieldFacts
    tbValuePlaces vtables sff (tbStoredPlaces vtables sff tagsAt m 31)
        { unique := true } v ty (tags.headD .none) (fun _ => false)
        (lookupLocalFacts idx tmeta.localFacts)
        (lookupPointeeSize idx tmeta.pointeeSizes) ++
      tbPlaces vtables tmeta tagsAt m (idx + 1) vs tys tags.tail
  | _, _, _, _ => []

mutual
  /-- What byte `i` of a value of type `ty` belongs to: the type of a scalar, or
  of another value without fixed parts such as an enum, and the position of the
  byte in it. `()` stands for padding. -/
  noncomputable def tbLeafAt : MirTy → Nat → MirTy × Nat
    | .array t _, i | .slice t, i | .range t, i =>
      match layoutOfTyV2 t with
      | some l => tbLeafAt t (Nat.mod i l.size)
      | none => (.unsupported, 0)
    | .struct_ l ts, i => tbFieldLeafAt l.fieldOffsets ts i
    | .simd t _ _, _ => (t.toMirTy, 0)
    | .str, _ => (.str, 0)
    | ty, i => (ty, i)

  noncomputable def tbFieldLeafAt :
      List Nat → List MirTy → Nat → MirTy × Nat
    | off :: offs, t :: ts, i =>
      match layoutOfTyV2 t with
      | some l =>
        if Nat.ble off i && Nat.blt i (off + l.size) then tbLeafAt t (i - off)
        else tbFieldLeafAt offs ts i
      | none => (.unsupported, 0)
    | _, _, _ => (.unit, 0)
end

/-- Whether two bytes have the same position in a value of the same type. -/
noncomputable def tbSameLeaf (u t : MirTy × Nat) : Bool :=
  match t.1 with
  | .unsupported => false
  | _ => MirTy.beq u.1 t.1 && Nat.beq u.2 t.2

/-- Whether a byte that belongs to `t` for the caller stays valid if the caller
writes one that belongs to `u`. Integers and floats accept every initialized
byte that is not part of a pointer. Unions and padding accept any. Another
scalar needs the same byte of the same type. -/
noncomputable def tbLeafFits (u t : MirTy × Nat) : Bool :=
  match t.1 with
  | .union_ _ _ | .unit => true
  | .int _ _ | .float _ =>
    match u.1 with
    | .int _ _ | .float _ | .bool | .char | .nonZero _ _ | .ordering | .enum _
    | .str => true
    | _ => false
  | _ => tbSameLeaf u t

/-- Whether `ok` holds for every number below `n`. -/
noncomputable def natAllBelow (ok : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => ok n && natAllBelow ok n

/-- Whether `ok i j` holds for every byte that two places have in common, which
is byte `i` of `p` and byte `j` of `q`. `none` if the model does not know one of
the places. -/
noncomputable def tbOnCommonBytes (p q : TbPlace) (ok : Nat → Nat → Bool) :
    Option Bool :=
  match p.span, q.span with
  | some (aid, off, size), some (aid', off', size') =>
    some (!Nat.beq aid aid' || natAllBelow (fun i =>
      Nat.blt (off + i) off' || Nat.ble (off' + size') (off + i) ||
        ok i (off + i - off')) size)
  | _, _ => none

/-- Whether no safe caller can have both places, because one of them is the only
way to a byte that the other one has too. A byte that others can change through
an `UnsafeCell` does not count: the guard of a `RefCell` gives a safe caller a
mutable reference to one. -/
noncomputable def tbPlacesClash (p q : TbPlace) : Bool :=
  let ok (i j : Nat) : Bool :=
    !(p.path.unique || q.path.unique) || p.shares i || q.shares j
  !(tbOnCommonBytes p q ok).getD true

/-- Whether the place `p` has the root tag of its allocation. That is so for
every reference that the caller passed to the run or had behind one. The tag
permits every access, whatever was accessed before with another tag. -/
noncomputable def TbPlace.hasRootTag (st : StateTb) (p : TbPlace) : Bool :=
  match p.span, p.tag with
  | some (aid, _, _), some tag =>
    match tbLookupRootTag aid st.allocRootTags with
    | some root => Nat.beq tag root
    | none => false
  | _, _ => false

/-- Whether the borrow trees of `st` permit the accesses `uses` of the `size`
bytes at `off`, one after the other. Each has a tag, and writes if `true`. -/
noncomputable def tbPermits (aid : AllocId) (off size : Nat) :
    List (Option Nat × Bool) → StateTb → Bool
  | [], _ => true
  | (tag, writes) :: uses, st =>
    match tbAccessMem st (some aid) tag off size
        (if writes then .write else .read) with
    | .ok st => tbPermits aid off size uses st
    | .error _ => false

/-- Whether the model knows the place `p` and the caller can use it: read it,
and write each byte that it may write (`TbPlace.writes`). A run can return or
store a reference that never had the permission, because it was made from
another one through a raw pointer. Or it can take the permission away with a
later access through another pointer. -/
noncomputable def tbPlaceUsable (st : StateTb) (p : TbPlace) : Bool :=
  match p.span with
  | none => false
  | some (aid, off, size) =>
    Nat.beq size 0 ||
      tbPermits aid off size [(p.tag, p.path.unique)] st &&
        (p.path.unique || p.facts.isFreeze && !p.path.cell ||
          natAllBelow (fun i =>
            !p.inCell i || tbPermits aid (off + i) 1 [(p.tag, true)] st) size)

/-- Whether two places are the same bytes. -/
noncomputable def tbSameSpan (p q : Option (AllocId × Nat × Nat)) : Bool :=
  match p, q with
  | some (aid, off, size), some (aid', off', size') =>
    Nat.beq aid aid' && Nat.beq off off' && Nat.beq size size'
  | _, _ => false

/-- Whether a caller that had the place `p` has nothing new with byte `i` of
`r`. The byte must be in `p` and belong to the same type of value there. If `p`
was not the only way to the byte, `r` may not permit more than `p`: it is shared
too, and the byte is in an `UnsafeCell` for both or for none. -/
noncomputable def TbPlace.covers (p r : TbPlace) (i : Nat) : Bool :=
  match p.span, r.span with
  | some (aid, off, size), some (aid', off', _) =>
    let j := off' + i - off
    Nat.beq aid aid' && Nat.ble off (off' + i) && Nat.blt j size &&
      tbSameLeaf (tbLeafAt p.ty j) (tbLeafAt r.ty i) &&
      (p.path.unique || !r.path.unique && p.inCell j == r.inCell i)
  | _, _ => false

/-- Whether a caller that had the places `before` has nothing new with a byte
that is byte `i` of `r` and byte `j` of `a`. One of these places can stand for
both only if the caller can have had more than one reference to it. -/
noncomputable def tbHadBoth (r : TbPlace) (i : Nat) (a : TbPlace) (j : Nat) :
    List TbPlace → Bool
  | [] => false
  | p :: ps =>
    p.covers r i &&
        (!p.path.unique && p.covers a j || ps.any (fun q => q.covers a j)) ||
      p.covers a j && ps.any (fun q => q.covers r i) || tbHadBoth r i a j ps

/-- Whether the reference that leads to `r` was made from the one that leads to
`a`. Each reference that the caller had at the start has the root tag, so it
counts as the origin of all others to the same allocation. That is wrong if the
run made `r` from another one of these, which this model cannot tell
(`DisclosedGap.callerNestedRefAliasing`). -/
noncomputable def TbPlace.madeFrom (st : StateTb) (r a : TbPlace) : Bool :=
  a.hasRootTag st ||
    match r.span, r.tag, a.tag with
    | some (aid, _, _), some tag, some from_ =>
      match miriFindAllocTree? aid st.tbState.allocTrees with
      | some tree => miriNatListMem from_ (miriAncestorPath tree.tree tag)
      | none => false
    | _, _, _ => false

/-- Whether a place `r` that a run gave its caller cannot break another place
`a`, or the other way around, for every byte that both have. The caller had the
places `before` at the start of the run.

If `borrows`, the caller uses `a` only after the last use of `r`. That needs a
reference to `r` that was made from the one to `a`, so that `a` keeps its
permission. Then `a` must stay valid whatever the caller writes to `r`.

Otherwise the caller can use both alternately:

- If both share the byte (`TbPlace.shares`), each must stay valid whatever the
  caller writes through the other one, and must keep the permission to write. In
  Tree Borrows, a write takes the permission from all references except those
  that the used one was made from and those to an `UnsafeCell`.
- If only one shares it, something must keep the uses of the two apart, like the
  guard of a `RefCell`. So the caller must have had both before.
- If none does, neither may be the only way to the byte. The caller can only
  read it then.

It does not matter whether the two types fit together if the caller had both
bytes before, with the same types (`tbHadBoth`). -/
noncomputable def tbPlacesAgree (st : StateTb) (before : List TbPlace)
    (borrows : Bool) (r a : TbPlace) : Bool :=
  let ok (i j : Nat) : Bool :=
    let u := tbLeafAt r.ty i
    let t := tbLeafAt a.ty j
    if borrows && r.madeFrom st a then
      !r.writes i || tbLeafFits u t || tbHadBoth r i a j before
    else match r.shares i, a.shares j with
      | true, true =>
        (tbLeafFits u t && tbLeafFits t u || tbHadBoth r i a j before) &&
          match r.span with
          | some (aid, off, _) =>
            tbPermits aid (off + i) 1
              [(r.tag, true), (a.tag, true), (r.tag, true), (a.tag, true)] st
          | none => false
      | false, false => !(r.path.unique || a.path.unique)
      | _, _ => tbHadBoth r i a j before
  (tbOnCommonBytes r a ok).getD false

/-- Whether the place `a` has every byte of the place `r`. -/
noncomputable def tbPlaceWithin (r a : TbPlace) : Bool :=
  match r.span, a.span with
  | some (aid, off, size), some (aid', off', size') =>
    Nat.beq aid aid' && Nat.ble off' off && Nat.ble (off + size) (off' + size')
  | _, _ => false

/-- Whether `rel` holds for every element of a list and every later one. -/
noncomputable def tbAllPairs (rel : TbPlace → TbPlace → Bool) :
    List TbPlace → Bool
  | [] => true
  | p :: ps => ps.all (rel p) && tbAllPairs rel ps

mutual
  /-- What the caller of a run still has of an argument of type `ty`, as a type:
  `()` in place of data that owns heap buffers. That data moved into the run,
  which may have freed the buffers. It contains no references, but in a tuple it
  can be next to one. -/
  noncomputable def tbKeptTy : MirTy → MirTy
    | .tuple tys => .tuple (tbKeptTyList tys)
    | ty => if tyHasHeapHandleV2 ty && isOwnedDataTyV2 ty then .unit else ty

  noncomputable def tbKeptTyList : List MirTy → List MirTy
    | [] => []
    | ty :: tys => tbKeptTy ty :: tbKeptTyList tys
end

/-- The memory that the caller of a run has after it, together with the
constants of the program. `after` lacks these (`extractReturnMemoryV2`), but a
stored reference may point to one. -/
noncomputable def tbWithConstants (st : StateTb) (after : CallerMemory) :
    CallerMemory :=
  ⟨after.allocations ++ st.mem.allocations.filter (fun a =>
    isRodataAllocId st.callerMem st.mem a.allocId)⟩

/-- `tmeta` as if no type had an `UnsafeCell`. The rules for the start of a run
do not look at the contents of one. -/
noncomputable def tbWithoutCells (tmeta : TbTypeMeta) : TbTypeMeta :=
  { tmeta with
    localFacts := tmeta.localFacts.map (fun x =>
      (x.1, { x.2 with isFreeze := true, freezeSpans := [] }))
    structFieldFacts := tmeta.structFieldFacts.map (fun x =>
      (x.1, { x.2 with isFreeze := true, freezeSpans := [] })) }

/-- Whether the references in `vs : tys` are valid if the caller of the run has
the memory `cm`. -/
noncomputable def tbCallerRefsValid (vtables : List VTableDesc) (run : TbRun)
    (tmeta : TbTypeMeta) (idx : Nat) (tys : List MirTy) (vs : List Val)
    (cm : CallerMemory) : Bool :=
  entryRefsValidTb tmeta (entryMemoryForArgsV2 cm run.argTys run.args) idx tys
    vs vtables

/-- Whether the caller of a run, which gets the memory `after`, can use the
references that it passed. They must be valid, together with the references
behind them, by the rules for the start of a run. A run can break them without
undefined behavior of its own. Through a raw pointer it can write any byte, or
get a reference with any lifetime, for example to a local, and store that behind
an argument.

The memory without the constants is tried first, which saves a proof about other
references from looking for constants.

If each `UnsafeCell` that the caller can reach had a valid value at the start,
it must have one now, and so must those behind the returned value `ret`. The
rules for the start do not demand it, so a run can also start from others. -/
noncomputable def tbArgsValidAfter (vtables : List VTableDesc) (st : StateTb)
    (ret : Option (MirTy × Val × TbTagVal)) (after : CallerMemory) : Bool :=
  let run := st.run
  let tys := tbKeptTyList run.argTys
  let valid (tmeta : TbTypeMeta) : Bool :=
    tbCallerRefsValid vtables run tmeta 1 tys run.args after ||
      tbCallerRefsValid vtables run tmeta 1 tys run.args
        (tbWithConstants st after)
  let cells := tbWithoutCells run.tmeta
  valid run.tmeta &&
    (run.tmeta.localFacts.isEmpty && run.tmeta.structFieldFacts.isEmpty ||
      !tbCallerRefsValid vtables run cells 1 tys run.args st.callerMem ||
      valid cells &&
        match ret with
        | some (ty, v, _) =>
          tbCallerRefsValid vtables run cells 0 [ty] [v]
            (tbWithConstants st after)
        | none => true)

/-- The places that the caller of a run reaches through its arguments if they
have the types `tys` and it has the memory `cm`. -/
noncomputable def tbArgPlaces (vtables : List VTableDesc) (st : StateTb)
    (tagsAt : TbTagsAt) (tys : List MirTy) (cm : CallerMemory) : List TbPlace :=
  let run := st.run
  tbPlaces vtables run.tmeta tagsAt
    (entryMemoryForArgsV2 cm run.argTys run.args) 1 run.args tys
    (run.args.map (tbStampValFromRoots st.allocRootTags))

/-- The places that the caller of a run reached through its arguments at the
start. -/
noncomputable def tbPlacesBefore (vtables : List VTableDesc) (st : StateTb)
    (tys : List MirTy) : List TbPlace :=
  tbArgPlaces vtables st
    (fun _ _ _ v => tbStampValFromRoots st.allocRootTags v) tys st.callerMem

/-- Whether the caller of a run with raw pointers can still use the place `p`
that it reached through a stored reference at the start. If any reference on the
way there is shared, safe code of the caller can have another reference to `p`
from before the run and read through it afterwards. A write by the run ends that
one, even if it does not change the value. The run was watched for writes
(`tbWatchAlloc`), because the model does not give a stored reference a tag that
forbids them. A call that gets a `&mut` to `p` counts as a write
(`TbTypeMeta.implicitWrites`).

If all references on the way are mutable, the run may write there. This cannot
tell a write through them from one through a shared `UnsafeCell` that also
reaches `p`, although that one ends them. `DisclosedGap.callerNestedRefAliasing`
covers this case (#153).

This makes no exception for an `UnsafeCell`, where a write would be fine.
Capture refuses every stored reference that is in one or leads to one, except to
a `Vec`, for which `tbCallerSafe` refuses the run (`TbTypeMeta.cellVecs`). A
place that this model does not know may have other places behind it, so it does
not count as usable. -/
noncomputable def tbReadOnlyKept (st : StateTb) (p : TbPlace) : Bool :=
  match p.span with
  | none => false
  | some (aid, off, size) =>
    p.path.unique ||
      match tbLookupRootTag aid st.run.watched with
      | some tag => tbPermits aid off size [(some tag, false)] st
      | none => false

/-- Whether the caller of a run can use what the run gave it, together with what
it has: the places behind the returned value, and those behind each reference
that is stored behind an argument.

- The caller can use each of them (`tbPlaceUsable`).
- Each agrees with every place `a` that the caller had before (`tbPlacesAgree`),
  even if the caller does not have `a` any more, because `a` may be borrowed
  from someone else. If only mutable references lead to `a`, the rule assumes
  that the other reference borrows from `a`.
  `DisclosedGap.callerNestedRefAliasing` covers this assumption if the run
  stored one of these references itself.
- Each agrees with the places from now in the same way. But a `Vec` or `Box`
  that the run returns borrows nothing, and no reference borrows from a place
  that it is stored in.
- The caller can use everything that the run returns at the same time, and also
  all stored references.
- A reference to a `Vec` that a run with raw pointers returns can let the caller
  free the buffer. So an argument must lead to the same `Vec`. Then
  `tbHandlesUsable` checks that no other one has that buffer.
- A run with raw pointers wrote to no place that the caller reached through a
  stored reference and that it shares with others (`tbReadOnlyKept`). -/
noncomputable def tbPlacesKept (vtables : List VTableDesc) (st : StateTb)
    (ret : Option (MirTy × Val × TbTagVal)) (after : CallerMemory) : Bool :=
  let tys := tbKeptTyList st.run.argTys
  let tagsAt : TbTagsAt := fun aid off ty v => tbReadValTags aid off ty v
    st.memTags
  let before := tbPlacesBefore vtables st tys
  let now := tbArgPlaces vtables st tagsAt tys (tbWithConstants st after)
  let stored := now.filter (fun p => p.path.stored)
  let returned :=
    match ret with
    | some (ty, v, tag) =>
      tbPlaces vtables st.run.tmeta tagsAt st.mem 0 [v] [ty] [tag]
    | none => []
  let agree := tbPlacesAgree st before
  let borrows (r a : TbPlace) : Bool :=
    a.path.unique && r.path.borrowed &&
      !r.path.via.any (fun s => tbSameSpan (some s) a.span)
  (returned ++ stored).all (fun r =>
      tbPlaceUsable st r && before.all (fun a => agree a.path.unique r a)) &&
    returned.all (fun r =>
      now.all (fun a => agree (borrows r a) r a) &&
        (!(r.path.borrowed && tyHasHeapHandleTb r.ty && st.run.rawPtrsUsed) ||
          now.any (tbPlaceWithin r))) &&
    stored.all (fun r =>
      now.all (fun a => a.path.stored || agree (borrows r a) r a)) &&
    tbAllPairs (agree false) returned && tbAllPairs (agree false) stored &&
    (!st.run.rawPtrsUsed ||
      (before.filter (fun p => p.path.stored)).all (tbReadOnlyKept st))

mutual
  /-- Whether each function pointer in a value of type `ty` points to a
  function. The machine writes one that does as an offset into the reserved
  allocation `0`. An integer other than zero, or the address of data, is a
  function pointer too, but nobody can call it (`transmuteMakesFnPtrV2`).
  `unknown` is the answer for a value that this model cannot look into. -/
  noncomputable def tbFnPtrsCallable (unknown : Bool) : MirTy → Val → Bool
    | .fnPtr _, v =>
      match v with
      | .ptr ⟨some aid, _, _⟩ => Nat.beq aid 0
      | _ => false
    | .unsafeCell t, v => tbFnPtrsCallable unknown t v
    | .array t _, .array vs => vs.all (tbFnPtrsCallable unknown t)
    | .option _, .optionVal none => true
    | .option t, .optionVal (some v) => tbFnPtrsCallable unknown t v
    | .tuple ts, .tuple vs | .struct_ _ ts, .tuple vs =>
      tbFieldFnPtrsCallable unknown ts vs
    | .adtEnum _ ts, .adtVal i v => tbVariantFnPtrsCallable unknown ts i v
    | ty, _ => unknown || !tyHasFnPtrV2 ty

  noncomputable def tbFieldFnPtrsCallable (unknown : Bool) :
      List MirTy → List Val → Bool
    | [], [] => true
    | t :: ts, v :: vs =>
      tbFnPtrsCallable unknown t v && tbFieldFnPtrsCallable unknown ts vs
    | _, _ => unknown

  noncomputable def tbVariantFnPtrsCallable (unknown : Bool) :
      List MirTy → Nat → Val → Bool
    | t :: _, 0, v => tbFnPtrsCallable unknown t v
    | _ :: ts, i + 1, v => tbVariantFnPtrsCallable unknown ts i v
    | [], _, _ => unknown
end

/-- Whether each function pointer in the place `p` of the memory `m` points to a
function, or `p` is UTF-8 if it is a `str`. `unknown` is the answer if this
model does not know what is in `p`. -/
noncomputable def tbPlaceAsPromised (unknown : Bool) (m : MemoryState)
    (p : TbPlace) : Bool :=
  if MirTy.beq p.ty .str then
    match p.span with
    | some (aid, off, size) =>
      strSliceUtf8InMem m ⟨some aid, UInt64.ofNat off, .isize⟩
        (UInt64.ofNat size)
    | none => unknown
  else if !tyHasFnPtrV2 p.elemTy then true
  else match p.span, layoutOfTyV2 p.elemTy with
    | some (aid, off, size), some l =>
      let ptr : PtrVal := ⟨some aid, UInt64.ofNat off, .isize⟩
      let v : Val := match p.ty with
        | .slice _ => .slicePtr ptr (UInt64.ofNat (Nat.div size l.size))
        | _ => .ptr ptr
      match tbContents m p.ty v with
      | .ok (some (v, ty)) => tbFnPtrsCallable unknown ty v
      | .ok none => true
      | .error .unsupported => unknown
      | .error .undefined => false
    | _, _ => unknown

/-- Whether safe code relies on more for a value of type `ty` than the machine
and the rules for the start of a run ask: a function pointer points to a
function, and a `str` is UTF-8. -/
noncomputable def tyPromisesTb : MirTy → Bool
  | .fnPtr _ | .str => true
  | _ => false

/-- Whether all function pointers and all `str` that the caller finds in what a
run leaves it are as their types promise to safe code (`tyPromisesTb`), if all
were before. Through a raw pointer, a run can read any bytes as one of these, or
write any over one.

What this model does not know counts as kept at the start of the run, and as
broken at its end. -/
noncomputable def tbPromisesKept (vtables : List VTableDesc) (st : StateTb)
    (ret : Option (MirTy × Val × TbTagVal)) (after : CallerMemory) : Bool :=
  let run := st.run
  let retTys := match ret with
    | some (ty, _, _) => [ty]
    | none => []
  let retVals := match ret with
    | some (_, v, _) => [v]
    | none => []
  let tys := run.argTys ++ retTys ++ vtables.map (fun vt => vt.concreteTy)
  let memory (cm : CallerMemory) :=
    entryMemoryForArgsV2 cm run.argTys run.args
  let kept (unknown : Bool) (m : MemoryState) (idx : Nat) (vs : List Val)
      (tys : List MirTy) : Bool :=
    tbFieldFnPtrsCallable unknown tys vs &&
      (tbPlaces vtables run.tmeta (fun _ _ _ _ => .none) m idx vs tys []).all
        (tbPlaceAsPromised unknown m)
  !tys.any (tyReachesTb tyPromisesTb) ||
    !kept true (memory st.callerMem) 1 run.args run.argTys ||
    kept false (memory (tbWithConstants st after)) 1 run.args
        (tbKeptTyList run.argTys) &&
      kept false st.mem 0 retVals retTys

/-! ## Heap handles after a run

A body needs a raw pointer to break a `Vec`. One into a value that stores a
`Vec` can reach the words of the handle, so a body with raw pointers can change
them, or give one buffer to two handles. That is not yet undefined behavior, but
safe code of the caller then has it. The arguments and the result of such a run
have no `Box`, because the body that has them is on the stack while another one
uses raw pointers (`bodyMixesBoxAndRawPtrTb`, `evalCallTb`). The invariants are
those that `Vec::from_raw_parts` requires
(`library/alloc/src/vec/mod.rs:563-566,586-590`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "* `length` needs to be less than or equal to `capacity`.
> * The first `length` values must be properly initialized values of type `T`.
> * `capacity` needs to be the capacity that the pointer was allocated with,
>   if the pointer is required to be allocated."

> "The ownership of `ptr` is effectively transferred to the
> `Vec<T>` which may then deallocate, reallocate or change the
> contents of memory pointed to by the pointer at will. Ensure
> that nothing else uses the pointer after calling this
> function." -/

/-- Whether it is certain that `ownedRootsV2` finds every heap handle that a
value of type `ty` leads to: there is none, the value owns them all and nothing
else, or it is a reference to a value or a slice that does. -/
noncomputable def tyHandlesFoundTb (ty : MirTy) : Bool :=
  let found (t : MirTy) := !tyHasHeapHandleTb t || isOwnedDataTyV2 t
  match ty with
  | .ref _ (.slice elem) => found elem
  | .ref _ pointee => found pointee
  | _ => found ty

/-- The heap buffers of the handles in `vs : tys`, which the caller of a run has
if it gets the memory `after`. `none` if a handle is not valid, if two of them
share a buffer and the caller can change one of the two, or if a buffer is not
from the heap: neither one that an argument owned nor one that the run
allocated. -/
noncomputable def tbOwnedBuffers (st : StateTb) (after : CallerMemory)
    (tys : List MirTy) (vs : List Val) : Option (List AllocId) :=
  let roots (cm : CallerMemory) (tys : List MirTy) (vs : List Val) :=
    ownedRootsListV2 (entryMemoryWithCaller cm) tys vs
  match roots st.callerMem st.run.argTys st.run.args, roots after tys vs with
  | some old, some new =>
    let buffers := new.flatMap (fun r => r.2.2)
    if new.all ownedRootSelfOkV2 && ownedRootsPairwiseOkV2 new &&
        buffers.all (fun aid =>
          old.any (fun o => allocIdListContains aid o.2.2) ||
            (findAllocation aid st.callerMem.allocations).isNone) then
      some buffers
    else none
  | _, _ => none

/-- Whether the caller of a run, which returned `ret` and left it the memory
`after`, can use the heap handles that it has. These are the ones behind the
references that it passed, and the ones that the run returned by value. They
must own their buffers (`tbOwnedBuffers`), and the pointer to each buffer must
have the root tag, as at the start of the run. The run could have derived
another pointer from it and stored that one in the handle. A derived pointer
loses its permissions when the buffer is accessed in another way.

`tbSeedEntryMemTags` gives the pointers that are stored in the handles, each
with the root tag of the memory that it points to. They all point to buffers,
because `tyHandlesFoundTb` rules out other pointers next to a handle. -/
noncomputable def tbHandlesUsable (st : StateTb)
    (ret : Option (MirTy × Val × TbTagVal)) (after : CallerMemory) : Bool :=
  let args := st.run.argTys.zip st.run.args
  let (result, resultTags) : List (MirTy × Val) × List MemPtrTag :=
    match ret with
    | some (ty, v, tag) =>
      if tyHasHeapHandleV2 ty then
        ([(ty, v)], tbRecordValTags 0 0 ty v tag [])
      else ([], [])
    | none => ([], [])
  let handles := args.filter
    (fun x => tyHasHeapHandleTb x.1 && !isOwnedDataTyV2 x.1) ++ result
  if handles.isEmpty then true
  else if !(args ++ result).all (fun x => tyHandlesFoundTb x.1) then false
  else
    let tys := handles.map (·.1)
    let vs := handles.map (·.2)
    match tbOwnedBuffers st after tys vs with
    | none => false
    | some buffers =>
      let stored := tbSeedEntryMemTags st.allocRootTags
        (entryMemoryWithCaller after) tys vs []
      stored.all (fun s =>
        match tbLookupMemTag s.allocId s.byteOffset st.memTags with
        | some tag => Nat.beq tag s.tag
        | none => false) &&
      buffers.all (fun aid =>
        match tbLookupRootTag aid st.allocRootTags with
        | some root => (resultTags ++ stored).any (fun s => Nat.beq s.tag root)
        | none => false)

/-- Whether the caller of a run can still read the heap buffers that it lent to
the run, through the references that it had meanwhile (`tbLendBuffer`). -/
noncomputable def tbLentUsable (st : StateTb) : Bool :=
  st.run.lent.all (fun x =>
    match findAllocation x.1 st.callerMem.allocations with
    | some a =>
      match miriPerformRangedAccess st.tbState x.1 x.2 0 a.bytes.length .read
          .visitChildrenOfAccessed with
      | .ok _ => true
      | .err _ _ => false
    | none => false)

/-- Whether safe code of the caller can go on with what a run leaves it: the
memory `after` and the returned value `ret`, if any.

This asks nothing of a run without code that can break references
(`TbRun.mayBreakRefs`), nor of one whose arguments give the caller places that
exclude each other (`tbPlacesClash`). No safe caller has such arguments. The
entry domain admits them (`DisclosedGap.callerNestedRefAliasing`, #149), and
what they point to can become invalid even in a function that does nothing
wrong.

`tbPlaces` cannot tell where the elements of a `Vec` have an `UnsafeCell`, nor
that a caller can free a buffer through a shared reference to a cell with the
`Vec`. So this refuses a run with raw pointers if its first body has a `Vec` of
that kind. -/
noncomputable def tbCallerSafe (vtables : List VTableDesc) (st : StateTb)
    (ret : Option (MirTy × Val × TbTagVal)) (after : CallerMemory) : Bool :=
  !st.run.mayBreakRefs ||
    !(st.run.rawPtrsUsed && st.run.tmeta.cellVecs) &&
      (tbArgsValidAfter vtables st ret after &&
          tbPlacesKept vtables st ret after &&
          tbPromisesKept vtables st ret after &&
          (!st.run.rawPtrsUsed ||
            tbHandlesUsable st ret after && tbLentUsable st) ||
        !tbAllPairs (fun p q => !tbPlacesClash p q)
          (tbPlacesBefore vtables st st.run.argTys))

end Trusted.MirSemantics

end

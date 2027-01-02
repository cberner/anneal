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

`tbCallerSafe` refuses such a run. It asks seven things:

- Every reference that the caller passed, or finds behind one, is still valid
  (`tbArgsValidAfter`).
- The caller may use the references that the run returned or stored, as their
  types permit (`tbPlaceUsable`).
- No use of one reference breaks another one (`tbPlacesAgree`).
- The run made each reference that it gave the caller from one that leads to the
  same memory (`tbPlaceHad`).
- Every function pointer that the caller finds points to a function with that
  signature, and every `str` is UTF-8 (`tbPromisesKept`).
- The run used each pointer that the caller gave it only for the bytes that this
  is for (`tbPointersKept`). What an unsafe function may use through raw
  pointers of its caller is left to its contract.
- The run wrote to no place behind a stored reference, and to no buffer of a
  `Vec` or `Box`, that the caller shares with others. It used a place that the
  caller does not share only through the stored reference (`tbReadOnlyKept`).

If the run uses raw pointers, each `Vec` of the caller must also own its buffer
alone (`tbHandlesUsable`). Every such run that may have a `Vec` with an
`UnsafeCell` inside or around it is refused (`TbTypeMeta.cellVecs`). So is every
run that gets a trait object.

`tbPointersKept` and `tbReadOnlyKept` concern the run itself. Another use of a
reference is undefined behavior at once if the caller has written these bytes in
another way since it made the reference. So is a write to a place that it shares
if a function that has not returned yet got a reference to these bytes. The
machine does not know any of that. So these two must hold in every state
(`tbUsesKept`), also of a run that aborts or never ends.

`tbCallerSafe` asks nothing of a run in which no body uses raw pointers, calls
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
  /-- As the buffer of a `Vec` or `Box`, which has the allocation for itself. -/
  owned : Bool := false
  /-- As the buffer of a `Vec` that has none (`vecIsEmptyTb`). -/
  empty : Bool := false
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

/-- Whether the buffer of a `Vec<t>` with the capacity `cap` has no bytes, as
far as this model knows. Then the pointer in the `Vec` can lead into memory that
belongs to something else, because `Vec::from_raw_parts` permits that
(`library/alloc/src/vec/mod.rs:552-553`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`): "If `T` is a zero-sized type or the
capacity is zero, `ptr` need only be non-null and aligned." -/
noncomputable def vecIsEmptyTb (t : MirTy) (cap : UInt64) : Bool :=
  match layoutOfTyV2 t with
  | some l => Nat.beq (cap.toNat * l.size) 0
  | none => true

/-- A place that this model does not know, behind a value of the type `ty` that
it does not look into. `tbPointersKept` is false if the caller has one at the
start, and `tbPlacesKept` if the run leaves one to it. -/
def TbPlace.unknown (path : TbPath) (ty : MirTy) : TbPlace :=
  { path := { path with stored := true, owned := false, empty := false }
    span := none, ty := ty }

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
  whether byte `i` of the value itself is in an `UnsafeCell`.

  A `VecDeque` is a struct with a `.vec` whose last word is the position of its
  first element, not a length (`dequeSlotV2`). That changes only where the
  second place of its buffer begins. Both together are the whole buffer, because
  a run starts only if that position is at most the capacity. And every byte is
  valid in both: the one has unions, the other has padding (`tbLeafFits`). -/
  noncomputable def tbValuePlaces (vtables : List VTableDesc)
      (sff : List ((Nat × Nat) × MiriTypeFacts))
      (behind : TbPlace → Val → List TbPlace) (path : TbPath) :
      Val → MirTy → TbTagVal → (Nat → Bool) → MiriTypeFacts → Option Nat →
        List TbPlace
    | v, .ref k pt, tag, cells, facts, ptSizeOpt =>
      let isMut := Mutability.beq k .mut
      let to := { path with
        unique := path.unique && isMut, borrowed := true, owned := false,
        empty := false, stored := !path.via.isEmpty, cell := cells 0 && isMut }
      -- The model does not know where the hidden type has an `UnsafeCell`.
      let facts : MiriTypeFacts := match pt with
        | .dynTrait _ => { isFreeze := false }
        | _ => facts
      let (pt, v) := tbConcrete vtables pt v
      (tbPlaceBehind to pt v tag facts ptSizeOpt).flatMap
        (tbPlaceAndBehind behind v)
    | .vec p cap len, .vec t, tag, cells, _, _ =>
      let to := { path with
        owned := true, empty := vecIsEmptyTb t cap, cell := cells 0 }
      (tbPlaceBehind to (.slice t) (.slicePtr p len) tag
          { isFreeze := true } none).flatMap
          (tbPlaceAndBehind behind (.slicePtr p len)) ++
        tbSpareCapacity to t p cap len tag
    | .boxPtr p len, .box pt, tag, cells, _, _ =>
      let to := { path with owned := true, empty := false, cell := cells 0 }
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

/-- Whether the place `p` has the root tag of its allocation, which all others
were made from. At the start of a run, only the buffer of a `Vec` or `Box` can
have it (`tbNeedsTracking`). -/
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

/-- Whether byte `x` of the allocation `aid` is in the place `p`. -/
noncomputable def TbPlace.hasByte (p : TbPlace) (aid : AllocId) (x : Nat) :
    Bool :=
  match p.span with
  | some (aid', off, size) =>
    Nat.beq aid aid' && Nat.ble off x && Nat.blt x (off + size)
  | none => false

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
`a`, or is the same one. -/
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
  can be next to one.

  An owner that contains references stays as it is. So if the run has freed its
  buffer, the check refuses the run, although the caller has nothing left of the
  owner. -/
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
behind them, by the rules for references at the start of a run
(`entryRefsValidTb`). A run can break them without undefined behavior of its
own. Through a raw pointer it can write any byte, or get a reference with any
lifetime, for example to a local, and store that behind an argument.

The start also asks that each heap buffer has one owner
(`ownedTreeOkWithVTablesV2`). A run needs a raw pointer to give a buffer to two
owners, so only `tbHandlesUsable` asks it again, for a run that used one.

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
    run.argTags

/-- The places that the caller of a run reached through its arguments at the
start. -/
noncomputable def tbPlacesBefore (vtables : List VTableDesc) (st : StateTb)
    (tys : List MirTy) : List TbPlace :=
  tbArgPlaces vtables st
    (fun aid off ty v => tbReadValTags aid off ty v st.run.memTags) tys
    st.callerMem

/-- Whether the caller had the place `r` before the run, if it is in its memory
at all. `before` are the places that it had. Those that `r` was made from must
have all bytes of `r`, because a reference need not permit anything for other
bytes. A run can find out that another place is next to one of these, and make a
reference to it with `transmute`, or one to an `UnsafeCell`, without an access.
Nor does this model know what a raw pointer of the caller permits. -/
noncomputable def tbPlaceHad (st : StateTb) (before : List TbPlace)
    (r : TbPlace) : Bool :=
  match r.span with
  | some (aid, off, size) =>
    let origins := before.filter (r.madeFrom st)
    (findAllocation aid st.callerMem.allocations).isNone ||
      natAllBelow (fun i => origins.any (fun p => p.hasByte aid (off + i))) size
  | none => false

/-- Whether the caller of a run can use what the run gave it, together with what
it has: the places behind the returned value, and those behind each reference
that is stored behind an argument.

- The caller can use each of them (`tbPlaceUsable`), and had the place before if
  it is not new memory (`tbPlaceHad`).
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
  `tbHandlesUsable` checks that no other one has that buffer. -/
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
      tbPlaceUsable st r &&
        tbPlaceHad st (tbPlacesBefore vtables st st.run.argTys) r &&
        before.all (fun a => agree a.path.unique r a)) &&
    returned.all (fun r =>
      now.all (fun a => agree (borrows r a) r a) &&
        (!(r.path.borrowed && tyHasHeapHandleTb r.ty && st.run.rawPtrsUsed) ||
          now.any (tbPlaceWithin r))) &&
    stored.all (fun r =>
      now.all (fun a => a.path.stored || agree (borrows r a) r a)) &&
    tbAllPairs (agree false) returned && tbAllPairs (agree false) stored

/-- Whether every access through the tag `tag`, or through one that was made
from it, was to the `size` bytes at `off`. The borrow tree records for each tag
and byte whether there was one. This record stays until the end of the run:
nothing removes a tag from a tree or the tree of an allocation, also if it is
freed, and an access that was recorded stays so (`miriPerformLocAccess`). -/
noncomputable def tbOnlyUsed (st : StateTb) (aid : AllocId)
    (off size tag : Nat) : Bool :=
  match miriFindAllocTree? aid st.tbState.allocTrees with
  | some tree =>
    tree.segments.all (fun seg =>
      Nat.ble off seg.offset && Nat.ble (seg.offset + seg.size) (off + size) ||
        match miriFindTagEntry? tag seg.entries with
        | some entry => !entry.loc.accessed
        | none => false)
  | none => false

/-- Whether the caller of the run can still read the `size` bytes at `off`
through its reference with the tag `tag`. A write that does not go through the
reference disables it for the bytes of the write (`miriForeignWritePerm`), and
no later step enables it again. This looks at the bytes that the tree of the
allocation knows, which are all that the allocation has. -/
noncomputable def tbReadable (st : StateTb) (aid : AllocId)
    (off size tag : Nat) : Bool :=
  match miriFindAllocTree? aid st.tbState.allocTrees with
  | some tree =>
    tree.segments.all (fun seg =>
      !miriSegmentOverlaps off size seg ||
        match miriFindTagEntry? tag seg.entries with
        | some entry => !miriPermIsDisabled entry.loc.perm
        | none => false)
  | none => false

/-- Whether the run used the `size` bytes at `off` only through the tag `tag`,
or through one that was made from it. The borrow tree records for each tag
whether there was an access (`tbOnlyUsed`). It does so for the tags that `tag`
was made from too, and does not say which of them the access used. So this does
not look at these. It need not: `tag` was made from the root tag (`tbTrackTag`),
and no pointer of a run with tags of their own for the pointers of its caller
has that one. -/
noncomputable def tbOnlyThrough (st : StateTb) (aid : AllocId)
    (off size tag : Nat) : Bool :=
  match miriFindAllocTree? aid st.tbState.allocTrees with
  | some tree =>
    let made (from_ tag : Nat) : Bool :=
      miriNatListMem from_ (miriAncestorPath tree.tree tag)
    tree.segments.all (fun seg =>
      !miriSegmentOverlaps off size seg ||
        seg.entries.all (fun entry =>
          !entry.loc.accessed || made tag entry.tag || made entry.tag tag))
  | none => false

/-- Whether the run wrote to no byte of the place `p` if the caller shares `p`
and reaches it through a stored reference, or as the buffer of a `Vec` or `Box`.
Safe code of the caller can then have another shared reference to `p`. A write
ends that one, even if it does not change the value, and is undefined behavior
if a function that has not returned yet got it as an argument. The machine
permits the write, because the tag of a stored reference (`tbTrackTag`) and the
pointer in a `Vec` permit every access. But it also ends the reference of the
caller to this allocation (`tbWitness`). The machine makes such a write for each
byte of its caller that a step writes in Rust, also in a call like
`mem::replace` or `Vec::push`. In some calls, such as `MaybeUninit::write` and
`next` of a slice iterator, it makes two in a captured program: the reborrow of
the `&mut` argument already counts as a write to all bytes behind it, because
capture always leaves `TbTypeMeta.implicitWrites` at `true`. The other one is
that of the call itself, and matters only without this. The machine itself
refuses a write to the place of a shared reference that is an argument.

A `Vec` without a buffer (`vecIsEmptyTb`) shares nothing. This changes no
verdict. If the capacity is zero, a `Vec` is a valid argument only if it has no
elements, or if these have no bytes. So the place has none either, or the model
does not know it, and then `tbPointersKept` is false. The test is here so that
this rule is right on its own.

A byte in an `UnsafeCell` can change at any time, so the run may write there.
The model does not know which elements of a `Vec` have one
(`TbTypeMeta.cellVecs`), so none counts.

An owner whose memory the model does not have, such as `opaqueHandle`, gives no
place. No run writes there, because such an owner may not be next to raw
pointers (`isClosedOwnerTb`). A byte `Arc` gives none either. That no run writes
to its bytes rests on capture, which refuses every function that could get at
the pointer in one (#252).

If all references on the way to `p` are mutable, the run may also write to `p`,
but only through the last one of them, if that is stored in memory
(`tbOnlyThrough`). A caller can have a shared reference to an `UnsafeCell` and a
mutable one to its contents, which a sound method of the type gave it. A write
through the former ends the latter. A read takes the permission to write from
it, if the caller has written through it before. The machine sees this at once
if the mutable reference is an argument, because its tag is protected. But the
tag of a stored reference permits every access. This asks the same for a type
that is not `Unpin`, although a mutable reference to one permits other accesses.
It asks nothing of a `Vec` or `Box` that the run reaches without a stored
reference: whoever has one can free the buffer, so no sound type leaves someone
else a reference to it. -/
noncomputable def tbReadOnlyKept (st : StateTb) (p : TbPlace) : Bool :=
  !(p.path.stored || p.path.owned && !p.path.empty) ||
    if p.path.unique then
      !p.path.stored ||
        match p.span, p.tag with
        | some (aid, off, size), some tag => tbOnlyThrough st aid off size tag
        | _, _ => false
    else match p.span with
    | some (aid, off, size) =>
      let readable (off size : Nat) : Bool :=
        (tbLookupRootTag aid st.run.witnesses).any (tbReadable st aid off size)
      readable off size ||
        natAllBelow (fun i => p.inCell i || readable (off + i) 1) size
    | none => false

/-- Whether the run used each pointer that its caller gave it only for the bytes
that it is for. Each of them has a tag of its own from the start, or none of its
uses matters (`tbNeedsTracking`). The tag shows for which bytes the run used the
pointer and all that it made from it (`tbOnlyUsed`), but not whether it wrote to
them. `tbReadOnlyKept` looks for that.

- A reference is for the place that it leads to. Safe code of the caller can
  have a mutable reference to the bytes next to that place, which every access
  of the run ends, even a read. Such a byte can also be part of a value for
  which not every byte is valid. An access that leaves the allocation is
  undefined behavior, so a function that always goes too far has no proof
  anyway. But one can find out that there is more, for example if the address of
  another argument is only a few bytes away.
- The pointer in a `Vec` or `Box` is for its buffer, which has the allocation
  for itself. If the `Vec` has none (`vecIsEmptyTb`), the pointer is for no
  access. A run that gives the pointers no tags of their own cannot tell what it
  used this one for. So this is false if the pointer leads to an allocation that
  has bytes. If the function is safe, no claim covers such a run
  (`emptyVecsPlainTb`). If it is unsafe, its contract has to exclude the caller.
- A raw pointer of a safe function is for no access at all. Its caller can pass
  one that dangles, or one to a place that it has a mutable reference to.
- For what a raw pointer of an unsafe function is, only its contract says, which
  this model does not know. So a claim about the function can hold although it
  uses more of the memory behind this pointer than its contract allows, and that
  breaks a caller that keeps the contract.

A pointer that is stored behind a raw pointer counts as a raw pointer. -/
noncomputable def tbPointersKept (vtables : List VTableDesc) (st : StateTb) :
    Bool :=
  let run := st.run
  let places := tbPlacesBefore vtables st run.argTys
  places.all (fun p => p.path.owned && !p.path.empty ||
      match p.span, p.tag with
      | some (aid, off, size), some tag => tbOnlyUsed st aid off size tag
      | _, _ => false) &&
    (run.isUnsafe || run.tracked.all (fun x =>
      places.any (fun p => p.tag.any (Nat.beq x.2)) ||
        tbOnlyUsed st x.1 0 0 x.2))

/-- Whether the arguments of a run give its caller places that exclude each
other (`tbPlacesClash`). No safe caller has such arguments, so the claims about
a safe function do not cover them (`safeRefsTb`). The caller of an unsafe
function can have them. Then what they point to can become invalid even if the
function does nothing wrong. -/
noncomputable def tbArgsClash (vtables : List VTableDesc) (st : StateTb) :
    Bool :=
  !tbAllPairs (fun p q => !tbPlacesClash p q)
    (tbPlacesBefore vtables st st.run.argTys)

/-- Whether nothing that a run has done so far is undefined behavior for a safe
caller. The machine does not know what the pointers of the caller permit. It
lets the run use each of them for more than that (`tbTrackTag`), also for writes
to what the caller shares. This rule makes up for it, so it must hold in every
state, also if the run never returns (`tbEndRun`, `EndlessRunsKeptTb`).

It asks nothing of a run without code that can break references
(`TbRun.mayBreakRefs`), nor of one with arguments that no safe caller has
(`tbArgsClash`).

`tbPlaces` cannot tell where the elements of a `Vec` have an `UnsafeCell`, nor
that a caller can free a buffer through a shared reference to a cell with the
`Vec`. So this refuses a run with raw pointers if its first body has a `Vec` of
that kind. It also refuses every run that gets a trait object. The hidden type
can have an `UnsafeCell` anywhere, so the machine permits every write behind
one. Capture admits no trait object under Tree Borrows. -/
noncomputable def tbUsesKept (vtables : List VTableDesc) (st : StateTb) :
    Bool :=
  !st.run.mayBreakRefs ||
    !(st.run.rawPtrsUsed && st.run.tmeta.cellVecs) &&
      !tyListHasDynV2 st.run.argTys &&
      (tbPointersKept vtables st &&
          (tbPlacesBefore vtables st st.run.argTys).all (tbReadOnlyKept st) ||
        tbArgsClash vtables st)

mutual
  /-- Whether each function pointer in a value of type `ty` points to a
  function that `has` the signature of its type. `has id f` is the answer for
  the type `.fnPtr id` and the function at the offset `f` into the reserved
  allocation `0`, which is how the machine writes the address of a function. An
  integer other than zero, or the address of data, is a function pointer too,
  but nobody can call it (`transmuteMakesFnPtrV2`). `unknown` is the answer for
  a value that this model cannot look into. -/
  noncomputable def tbFnPtrsCallable (has : Nat → Nat → Bool) (unknown : Bool) :
      MirTy → Val → Bool
    | .fnPtr id, v =>
      match v with
      | .ptr ⟨some aid, f, _⟩ => Nat.beq aid 0 && has id f.toNat
      | _ => false
    | .unsafeCell t, v => tbFnPtrsCallable has unknown t v
    | .array t _, .array vs => vs.all (tbFnPtrsCallable has unknown t)
    | .option _, .optionVal none => true
    | .option t, .optionVal (some v) => tbFnPtrsCallable has unknown t v
    | .tuple ts, .tuple vs | .struct_ _ ts, .tuple vs =>
      tbFieldFnPtrsCallable has unknown ts vs
    | .adtEnum _ ts, .adtVal i v => tbVariantFnPtrsCallable has unknown ts i v
    | ty, _ => unknown || !tyHasFnPtrV2 ty

  noncomputable def tbFieldFnPtrsCallable (has : Nat → Nat → Bool)
      (unknown : Bool) : List MirTy → List Val → Bool
    | [], [] => true
    | t :: ts, v :: vs =>
      tbFnPtrsCallable has unknown t v && tbFieldFnPtrsCallable has unknown ts vs
    | _, _ => unknown

  noncomputable def tbVariantFnPtrsCallable (has : Nat → Nat → Bool)
      (unknown : Bool) : List MirTy → Nat → Val → Bool
    | t :: _, 0, v => tbFnPtrsCallable has unknown t v
    | _ :: ts, i + 1, v => tbVariantFnPtrsCallable has unknown ts i v
    | [], _, _ => unknown
end

/-- Whether each function pointer in the place `p` of the memory `m` points to a
function that `has` its signature (`tbFnPtrsCallable`), or `p` is UTF-8 if it is
a `str`. `unknown` is the answer if this model does not know what is in `p`. -/
noncomputable def tbPlaceAsPromised (has : Nat → Nat → Bool) (unknown : Bool)
    (m : MemoryState) (p : TbPlace) : Bool :=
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
      | .ok (some (v, ty)) => tbFnPtrsCallable has unknown ty v
      | .ok none => true
      | .error .unsupported => unknown
      | .error .undefined => false
    | _, _ => unknown

/-- Whether safe code relies on more for a value of type `ty` than the machine
and the rules for the start of a run ask: a function pointer points to a
function with that signature, and a `str` is UTF-8. -/
noncomputable def tyPromisesTb : MirTy → Bool
  | .fnPtr _ | .str => true
  | _ => false

/-- Whether all function pointers and all `str` that the caller finds in what a
run leaves it are as their types promise to safe code (`tyPromisesTb`), if all
were before. Through a raw pointer, a run can read any bytes as one of these, or
write any over one.

The model does not know the signature of a function. But the program makes each
function pointer with the right type (`programFnPtrsTb`), and so did the caller.
So a function pointer is as promised if one of them had it with the same type
(`had`), or with one that the program converts to that
(`programUnsafeFnPtrsTb`). The caller had one iff its promises do not hold
(`before`) if that one is excluded.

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
  let kept (has : Nat → Nat → Bool) (unknown : Bool) (m : MemoryState)
      (idx : Nat) (vs : List Val) (tys : List MirTy) : Bool :=
    tbFieldFnPtrsCallable has unknown tys vs &&
      (tbPlaces vtables run.tmeta (fun _ _ _ _ => .none) m idx vs tys []).all
        (tbPlaceAsPromised has unknown m)
  let before (has : Nat → Nat → Bool) : Bool :=
    kept has true (memory st.callerMem) 1 run.args run.argTys
  let same (id f : Nat) (made : Nat × Nat) : Bool :=
    Nat.beq id made.1 && Nat.beq f made.2
  let had (id f : Nat) : Bool :=
    run.madeFnPtrs.any (same id f) || !before (fun i g => !same id f (i, g))
  let has (id f : Nat) : Bool :=
    had id f || run.unsafeFnPtrs.any (fun c => Nat.beq id c.2 && had c.1 f)
  !tys.any (tyReachesTb tyPromisesTb) || !before (fun _ _ => true) ||
    kept has false (memory (tbWithConstants st after)) 1 run.args
        (tbKeptTyList run.argTys) &&
      kept has false st.mem 0 retVals retTys

/-! ## Heap handles after a run

A body needs a raw pointer to break a `Vec`. One into a value that stores a
`Vec` can reach the words of the handle, so a body with raw pointers can change
them, or give one buffer to two handles. That is not yet undefined behavior, but
safe code of the caller then has it. The invariants are those that
`Vec::from_raw_parts` requires (`library/alloc/src/vec/mod.rs:563-566,586-590`,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "* `length` needs to be less than or equal to `capacity`.
> * The first `length` values must be properly initialized values of type `T`.
> * `capacity` needs to be the capacity that the pointer was allocated with,
>   if the pointer is required to be allocated."

> "The ownership of `ptr` is effectively transferred to the
> `Vec<T>` which may then deallocate, reallocate or change the
> contents of memory pointed to by the pointer at will. Ensure
> that nothing else uses the pointer after calling this
> function."

The arguments and the result of such a run lead to no other owner than a `Vec`
of plain data (`isClosedOwnerTb`). A type of the first body would show it, and
this body is on the stack for the whole run, so no body with raw pointers could
run (`bodyMixesHeapHandleAndRawPtrTb`, `evalCallTb`). Three types do not say
what they lead to:

- The types behind a trait object are in the vtables of the program, and these
  rules look there too (`vtablesHaveHeapHandleTb`).
- `.recSelf` stands for the type around it, which they have looked at already.
- Capture can leave out the type of a field that the program does not read, but
  only behind a shared reference, where no run may write.

A body that runs before or after those with raw pointers can have such an owner
of its own, but the caller never gets it. -/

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

/-- The tag `tag`, or the root tag that it stands for: if the run gave the tag
to the pointer of a `Vec` that its caller had (`tbTrackTag`), then this pointer
had the root tag before. A pointer that the run made from that one has a tag of
its own, which stands for no other. -/
noncomputable def tbOwnerTag (vtables : List VTableDesc) (st : StateTb)
    (tag : Nat) : Nat :=
  match st.run.tracked.filter (fun x => Nat.beq x.2 tag) with
  | (aid, _) :: _ =>
    if (tbPlacesBefore vtables st st.run.argTys).any (fun p =>
        p.path.owned && p.tag.any (Nat.beq tag)) then
      (tbLookupRootTag aid st.allocRootTags).getD tag
    else tag
  | [] => tag

/-- Whether the caller of a run, which returned `ret` and left it the memory
`after`, can use the heap handles that it has. These are the ones behind the
references that it passed, and the ones that the run returned by value. They
must own their buffers (`tbOwnedBuffers`), and the pointer to each buffer must
have the root tag, or the one that it got for that at the start of the run
(`tbOwnerTag`). The run could have derived another pointer from it and stored
that one in the handle. A derived pointer loses its permissions when the buffer
is accessed in another way.

`tbSeedEntryMemTags` gives the pointers that are stored in the handles, each
with the root tag of the memory that it points to. `tyHandlesFoundTb` rules out
other pointers next to a handle.

The pointer in a `Vec` without a buffer (`vecIsEmptyTb`) can lead to memory that
belongs to something else. It may stay there, but no `Vec` that has a buffer now
may have it. A reference may: it leads to no bytes then, or `tbPlaceHad` refuses
it. If the run gave no pointer a tag of its own, there is nothing to look for,
because `tbPointersKept` is false if such a pointer leads to an allocation that
has bytes. So the test for that changes no verdict, but the proofs about such
runs need not look at any place. `tbPlaceHad` looks at a `Vec` that the run
returns. -/
noncomputable def tbHandlesUsable (vtables : List VTableDesc) (st : StateTb)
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
        | some tag => Nat.beq (tbOwnerTag vtables st tag) s.tag
        | none => false) &&
      buffers.all (fun aid =>
        match tbLookupRootTag aid st.allocRootTags with
        | some root =>
          stored.any (fun s => Nat.beq s.tag root) ||
            resultTags.any (fun s =>
              Nat.beq (tbOwnerTag vtables st s.tag) root)
        | none => false) &&
      (st.run.tracked.isEmpty ||
        let before := tbPlacesBefore vtables st st.run.argTys
        let now := tbArgPlaces vtables st
          (fun aid off ty v => tbReadValTags aid off ty v st.memTags)
          (tbKeptTyList st.run.argTys) after
        now.all (fun p => !p.path.owned || p.path.empty ||
          !before.any (fun q => q.path.empty &&
            q.tag.any (fun tag => p.tag.any (Nat.beq tag)))))

/-- Whether safe code of the caller can go on with what a run leaves it: the
memory `after` and the returned value `ret`, if any. This asks nothing of the
same runs as `tbUsesKept`. -/
noncomputable def tbCallerSafe (vtables : List VTableDesc) (st : StateTb)
    (ret : Option (MirTy × Val × TbTagVal)) (after : CallerMemory) : Bool :=
  tbUsesKept vtables st &&
    (!st.run.mayBreakRefs ||
      tbArgsValidAfter vtables st ret after &&
        tbPlacesKept vtables st ret after &&
        tbPromisesKept vtables st ret after &&
        (!st.run.rawPtrsUsed || tbHandlesUsable vtables st ret after) ||
      tbArgsClash vtables st)

end Trusted.MirSemantics

end

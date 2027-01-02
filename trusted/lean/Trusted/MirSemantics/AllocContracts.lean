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
public import Init.Data.BitVec.BasicAux
public import Init.Data.Nat.Div.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics.Ops
public import Trusted.MirSemantics.Enum
public import Trusted.MirSemantics.Layout
public import Trusted.MirSemantics.Memory
public import Trusted.MirSemantics.Bytes
public import Trusted.MirSemantics.CoreContracts

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# Heap Allocation Contracts (`Trusted.MirSemantics.AllocContracts`)

Operational contract layer for `alloc::vec::Vec<T>` and
`alloc::boxed::Box<P>` (with the `Global` allocator) in Profile v2. The
contracts model the standard library of the pinned nightly toolchain,
`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`; every `library/`
citation below is at that commit.

Contracts track real `AllocId` provenance (`allocId ≠ 0` when backed by a
non-empty heap buffer), capacity/length bounds (`len ≤ cap`,
`cap * size ≤ isize::MAX`), buffer alignment and initialization, and fresh
disjoint allocation ids on `with_capacity`, buffer growth, `Box::clone`, and
`Box::new`. Zero-sized element/pointee types use dangling aligned pointers
without allocating heap bytes. The upstream `RawVec` documents these
obligations (`library/alloc/src/raw_vec/mod.rs:55-61`):

> "/// * Produces `Unique::dangling()` on zero-sized types.
> /// * Produces `Unique::dangling()` on zero-length allocations.
> /// * Avoids freeing `Unique::dangling()`.
> /// * Catches all overflows in capacity computations (promotes them to
> \"capacity overflow\" panics).
> ...
> /// * Calls `handle_alloc_error` for fallible allocations."

(The fourth quoted line is wrapped here; upstream it is one line.)

A capacity overflow, like an out-of-bounds `Vec` index, is a safe
unconditional panic. The `*Outcome` evaluators report it as
`CoreCallOutcome.panicked`, on which `evalTerminatorV2` aborts or unwinds
(`evalSingleFrameUnwindPanicV2`). Undefined behavior faults with `.undefined`.

**Assumption: allocation never fails.** `allocHeapBuffer` always succeeds:
the model assumes an unbounded heap and does not model the out-of-memory path,
where the allocator returns an error and the standard library calls
`handle_alloc_error` (`library/alloc/src/alloc.rs:513-532`):

> "/// This function is guaranteed to diverge (not return normally with a
> value), but depending on
> /// global configuration, it may either panic (resulting in unwinding or
> aborting as per
> /// configuration for all panics), or abort the process (with no
> unwinding)."

(Wrapped here.) A program that the model shows to return normally may
therefore instead diverge on a real machine that runs out of memory. Receipts
for Profile v2 record this assumption.
-/

/-! ## Logical Models and Well-Formedness Predicates -/

/-- Logical view of an `alloc::vec::Vec<T>` handle. -/
structure VecModel where
  elem : MirTy
  ptr : PtrVal
  cap : UInt64
  len : UInt64

/-- Logical view of an `alloc::boxed::Box<P>` handle (`len = some n` for
`Box<[T]>`, `len = none` for sized `Box<T>`). -/
structure BoxModel where
  pointee : MirTy
  ptr : PtrVal
  len : Option UInt64

/-- Encode a `VecModel` as a `Val.vec`. -/
noncomputable def VecModel.toVal (v : VecModel) : Val :=
  .vec v.ptr v.cap v.len

/-- Check the vector buffer and initialized prefix, including
`RawVecInner.cap : UsizeNoHighBit` (`cap < isizeMaxBytes`) even for ZSTs. -/
noncomputable def vecBufferValidInMem (m : MemoryState) (isMut : Bool)
    (v : VecModel) : Except FaultKind Unit :=
  if !Nat.blt v.cap.toNat isizeMaxBytes then
    .error .undefined
  else
    ownedHeapBufValidInMem m isMut v.elem v.ptr v.cap v.len

/-- Transferring the buffer to a Box still requires an element type
with no borrowed keys. Drop also accepts keys and pairs below. -/
noncomputable def vecValidInMem (m : MemoryState) (isMut : Bool)
    (v : VecModel) : Except FaultKind Unit :=
  if !isOwnedDataTyV2 v.elem then .error .unsupported
  else vecBufferValidInMem m isMut v

/-- For access through a reference, `readVecFromRef` first checks the
active borrows and nested owned buffers via `refValidInMem`. -/
noncomputable def vecRefValidInMem (m : MemoryState) (isMut : Bool)
    (v : VecModel) : Except FaultKind Unit :=
  if !isVectorElementV2 v.elem then .error .unsupported
  else vecBufferValidInMem m isMut v

/-- Decidable check that `b : BoxModel` satisfies `Box` invariants in `m`. -/
noncomputable def boxValidInMem (m : MemoryState) (isMut : Bool)
    (b : BoxModel) : Except FaultKind Unit :=
  match b.pointee with
  | .slice elem =>
    if !isOwnedDataTyV2 elem then
      .error .unsupported
    else
      boxPointeeValidInMem m isMut b.pointee b.ptr b.len
  | pt =>
    if !isOwnedDataTyV2 pt then
      .error .unsupported
    else
      boxPointeeValidInMem m isMut pt b.ptr b.len

/-- Dangling non-null aligned pointer for empty/ZST buffers, with address
equal to the alignment and no provenance
(`library/core/src/ptr/non_null.rs:126-129`):

> "pub const fn dangling() -> Self {
>     let align = crate::mem::Alignment::of::<T>();
>     NonNull::without_provenance(align.as_nonzero_usize())
> }" -/
noncomputable def danglingAligned (alignLog2 : Nat) : PtrVal :=
  ⟨none, UInt64.ofNat (Nat.pow 2 alignLog2), .isize⟩

/-- Allocate a fresh, mutable, uninitialized heap allocation of `byteSize`
bytes and alignment `alignLog2`, returning its base pointer and updated
memory. This always succeeds: allocation failure (`handle_alloc_error`) is not
modeled (see the module documentation). -/
noncomputable def allocHeapBuffer (m : MemoryState)
    (byteSize alignLog2 : Nat) : MemoryState × PtrVal :=
  let (m1, aid) := m.reserveAllocId
  let alloc : Allocation := {
    allocId := aid
    alignLog2 := alignLog2
    mutability := .mut
    bytes := List.replicate byteSize .uninit
    live := true
  }
  ({ m1 with allocations := m1.allocations ++ [alloc] },
    ⟨some aid, 0, .isize⟩)

/-- Mark an existing backing heap allocation dead (`live := false`) when
reallocated. Requires offset `0`, liveness, and mutability. -/
noncomputable def retireHeapBuffer (m : MemoryState) (p : PtrVal) :
    Except FaultKind MemoryState :=
  match p.allocId with
  | none => .ok m
  | some aid => deallocateStack m ⟨aid, p.offsetBytes.toNat⟩

/-- Capacity after growing a buffer of `curCap` elements of size `elemSize` to
hold at least `minCap` elements, matching `RawVecInner::grow_amortized`
(`library/alloc/src/raw_vec/mod.rs:502-532`):

> "if elem_layout.size() == 0 {
> ...
>     return Err(CapacityOverflow.into());
> }
> ...
> let required_cap = len.checked_add(additional).ok_or(CapacityOverflow)?;
> ...
> let cap = cmp::max(self.cap.as_inner() * 2, required_cap);
> let cap = cmp::max(min_non_zero_cap(elem_layout.size()), cap);"

followed by `finish_grow`, whose first line is
`let new_layout = layout_array(cap, elem_layout)?;` (`:548`), which fails with
`CapacityOverflow` when `cap * size` exceeds `isize::MAX`. A
`CapacityOverflow` is a panic (`handle_error`, `:882-892`), so `none` here
means the operation panics. `min_non_zero_cap` is 8 for 1-byte elements, 4
for elements of at most 1024 bytes, and 1 otherwise (`:153-166`).

Zero-sized elements never grow upstream: the `capacity()` of a ZST buffer is
`usize::MAX` (`:617-620`), so `ensureVecCapacityOutcome` handles `elemSize == 0`
directly up to `usize::MAX` without calling `vecGrowCap` or mutating
`self.cap`. If `vecGrowCap` is called directly with `elemSize == 0`, it caps
the result at `isize::MAX` to respect `UsizeNoHighBit`'s valid
`Cap` range. -/
noncomputable def vecGrowCap (elemSize curCap minCap : Nat) : Option Nat :=
  let usizeBound := Nat.pow 2 tp.ptrBits
  if !Nat.blt minCap usizeBound then
    none
  else if Nat.beq elemSize 0 then
    if Nat.blt minCap isizeMaxBytes then some (isizeMaxBytes - 1) else none
  else if !Nat.blt (minCap * elemSize) isizeMaxBytes then
    none
  else
    let minNonZero :=
      if Nat.beq elemSize 1 then 8
      else if Nat.ble elemSize 1024 then 4
      else 1
    let doubled := Nat.max (curCap * 2) (Nat.max minCap minNonZero)
    if Nat.blt (doubled * elemSize) isizeMaxBytes &&
        Nat.blt doubled usizeBound then
      some doubled
    else
      none

/-- Repeat byte block `bs` `n` times. -/
noncomputable def repeatBytes (n : Nat) (bs : List AllocByte) :
    List AllocByte :=
  match n with
  | 0 => []
  | k + 1 => bs ++ repeatBytes k bs

/-- Ensure `v` has capacity at least `minCap`, growing to a fresh heap
allocation and retiring any old non-empty allocation when needed. Returns
`none`, a capacity-overflow panic, when `vecGrowCap` fails.
Following Miri, a reallocation is a fresh allocation plus a copy, so pointers
into the old buffer lose their provenance. -/
noncomputable def ensureVecCapacityOutcome (m : MemoryState)
    (lay : LayoutData) (v : VecModel) (minCap : Nat) :
    Option (Except FaultKind (MemoryState × VecModel)) :=
  if !Nat.ble v.len.toNat minCap then
    some (.error .undefined)
  else if Nat.beq lay.size 0 then
    -- Upstream `RawVecInner::capacity(0)` is `usize::MAX`: ZST buffers never
    -- allocate or mutate `self.cap`, overflowing only at `2^tp.ptrBits`.
    if !Nat.blt minCap (Nat.pow 2 tp.ptrBits) then
      none
    else
      some (.ok (m, v))
  else if Nat.ble minCap v.cap.toNat then
    some (.ok (m, v))
  else
    match vecGrowCap lay.size v.cap.toNat minCap with
    | none => none
    | some newCap => some (
      let copyByteCount := v.len.toNat * lay.size
      let copiedRes : Except FaultKind (List AllocByte) :=
        if Nat.beq copyByteCount 0 then
          .ok []
        else
          match v.ptr.allocId with
          | none => .error .undefined
          | some oldAid =>
            readBytes m ⟨oldAid, v.ptr.offsetBytes.toNat⟩
              copyByteCount lay.alignLog2
      match copiedRes with
      | .error k => .error k
      | .ok oldBytes =>
        let retiredRes : Except FaultKind MemoryState :=
          if Nat.beq v.cap.toNat 0 then
            .ok m
          else
            retireHeapBuffer m v.ptr
        match retiredRes with
        | .error k => .error k
        | .ok m1 =>
          let (m2, newPtr) := allocHeapBuffer m1 (newCap * lay.size)
            lay.alignLog2
          let writeRes : Except FaultKind MemoryState :=
            if Nat.beq copyByteCount 0 then
              .ok m2
            else
              match newPtr.allocId with
              | none => .error .undefined
              | some newAid =>
                writeBytes m2 ⟨newAid, 0⟩ lay.alignLog2 oldBytes
          match writeRes with
          | .error k => .error k
          | .ok m3 =>
            .ok (m3, { v with
              ptr := newPtr
              cap := UInt64.ofNat newCap }))

/-- Advance pointer `p` by `elemCount` elements of size `elemSize`, checking
that the resulting byte offset fits within the live allocation (when
`p.allocId = some _`). -/
noncomputable def ptrAdvanceElem (m : MemoryState) (elemSize : Nat)
    (p : PtrVal) (elemCount : Nat) : Except FaultKind PtrVal :=
  if Nat.beq elemSize 0 then
    .ok p
  else
    ptrAddInMem m elemSize p elemCount

/-- Convert `Nat` to canonical `usize` `ScalarVal`. -/
noncomputable def usizeScalarVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 n)⟩

/-- Lift the memory result of a unit-returning `Vec` mutator into
`CoreCallOutcome`. -/
noncomputable def unitOutcomeOfExcept :
    Except FaultKind MemoryState → CoreCallOutcome
  | .ok m => .ok .unit m
  | .error k => .fault k

/-! ## Reference Read/Write Helpers for `Vec` and `Box` -/

/-- Validate and decode a `Vec<elem>` accessed through `selfPtr : &Vec<elem>`
or `&mut Vec<elem>`. -/
noncomputable def readVecFromRef (m : MemoryState) (reqMut : Bool)
    (elem : MirTy) (selfPtr : PtrVal) : Except FaultKind VecModel :=
  if !isVectorElementV2 elem then
    .error .unsupported
  else
    let refMut := if reqMut then Mutability.mut else Mutability.shared
    match refValidInMem m refMut (.vec elem) (.ptr selfPtr) with
    | .error k => .error k
    | .ok () =>
      match selfPtr.allocId with
      | none => .error .undefined
      | some aid =>
        match loadIndirectV2 m (.vec elem) ⟨aid, selfPtr.offsetBytes.toNat⟩ with
        | .ok (some (.vec bufPtr cap len)) =>
          let model : VecModel := ⟨elem, bufPtr, cap, len⟩
          match vecRefValidInMem m reqMut model with
          | .error k => .error k
          | .ok () => .ok model
        | .ok _ => .error .undefined
        | .error k => .error k

/-- Write updated `VecModel` back through `selfPtr : &mut Vec<elem>`. -/
noncomputable def writeVecToRef (m : MemoryState) (selfPtr : PtrVal)
    (v : VecModel) : Except FaultKind MemoryState :=
  match selfPtr.allocId with
  | none => .error .undefined
  | some aid =>
    storeIndirectV2 m (.vec v.elem) ⟨aid, selfPtr.offsetBytes.toNat⟩ v.toVal

/-- Validate and decode a `Box<pointee>` accessed through `selfPtr`. -/
noncomputable def readBoxFromRef (m : MemoryState) (reqMut : Bool)
    (pointee : MirTy) (selfPtr : PtrVal) : Except FaultKind BoxModel :=
  let refMut := if reqMut then Mutability.mut else Mutability.shared
  match refValidInMem m refMut (.box pointee) (.ptr selfPtr) with
  | .error k => .error k
  | .ok () =>
    match selfPtr.allocId with
    | none => .error .undefined
    | some aid =>
      match loadIndirectV2 m (.box pointee)
          ⟨aid, selfPtr.offsetBytes.toNat⟩ with
      | .ok (some (.boxPtr boxP optLen)) =>
        let model : BoxModel := ⟨pointee, boxP, optLen⟩
        match boxValidInMem m reqMut model with
        | .error k => .error k
        | .ok () => .ok model
      | .ok _ => .error .undefined
      | .error k => .error k

/-! ## `Vec<T>` Contract Operations -/

/-- `alloc::vec::Vec::<T>::new()` (`library/alloc/src/vec/mod.rs:463-465`
and `library/alloc/src/raw_vec/mod.rs:571-575`):

> "pub const fn new() -> Self {
>     Vec { buf: RawVec::new(), len: 0 }
> }"

> "// `cap: 0` means \"unallocated\". zero-sized types are ignored."

`RawVec::new_in` sets the pointer to `NonNull::without_provenance` of the
alignment, which is `danglingAligned`. -/
noncomputable def evalVecNew (elem : MirTy) : Except FaultKind Val :=
  if !isOwnedDataTyV2 elem then
    .error .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .error .unsupported
    | some lay => .ok (.vec (danglingAligned lay.alignLog2) 0 0)

/-- A new vector has an empty initialized prefix, so reserving its
storage creates no element loans. Keep the stored byte formats
out of the general owned-data predicate. -/
noncomputable def canReserveV2 (elem : MirTy) : Bool :=
  isOwnedDataTyV2 elem || isBytePairV2 elem || isBytePairTb elem ||
    isEntryViewV2 elem || isByteCow elem

/-- `alloc::vec::Vec::<T>::with_capacity(capacity: usize)`, which reaches
`RawVecInner::try_allocate_in` (`library/alloc/src/raw_vec/mod.rs:446-481`):

> "let layout = match layout_array(capacity, elem_layout) {
>     Ok(layout) => layout,
>     Err(_) => return Err(CapacityOverflow.into()),
> };
>
> // Don't allocate here because `Drop` will not deallocate when `capacity`
> is 0.
> if layout.size() == 0 {
>     return Ok(Self::new_in(alloc, elem_layout.alignment()));
> }"

(The comment line is wrapped here.) The model allocates exactly `capacity`
elements, as `try_allocate_in` does (it sets `cap` to `capacity`), and panics
(capacity overflow) when `capacity * size > isize::MAX`. When no bytes are
allocated (a zero capacity or zero-sized elements), `new_in` leaves the
capacity field `0`, so the model stores `0` too; a ZST capacity is never
observable (`vecGrowCap`). -/
noncomputable def evalVecWithCapacityOutcome (m : MemoryState) (elem : MirTy)
    (cap : UInt64) : CoreCallOutcome :=
  if !canReserveV2 elem then
    .fault .unsupported
  else
    match layoutOfTyV2 elem with
    | none => .fault .unsupported
    | some lay =>
      let totalBytes := cap.toNat * lay.size
      if !Nat.blt totalBytes isizeMaxBytes then
        .panicked
      else if Nat.beq totalBytes 0 then
        .ok (.vec (danglingAligned lay.alignLog2) 0 0) m
      else
        let (m1, p) := allocHeapBuffer m totalBytes lay.alignLog2
        .ok (.vec p cap 0) m1

/-- `alloc::vec::Vec::<T>::len(&self) -> usize`, a read of the `len` field
(`library/alloc/src/vec/mod.rs:3060-3068`). -/
noncomputable def evalVecLen (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) : Except FaultKind Val :=
  match readVecFromRef m false elem selfPtr with
  | .error k => .error k
  | .ok v => .ok (usizeScalarVal v.len.toNat)

/-- A push can relocate the buffer. Check both incoming slice loans
or the active Cow payload against the mutable header, existing storage
and nested owned allocations before reserving or writing any bytes.
Use the stored pair's field types even for an immediate tuple. -/
noncomputable def pushLoansOkV2 (m : MemoryState) (elem : MirTy)
    (p : PtrVal) (value : Val) : Bool :=
  if !isBorrowingVectorV2 (.vec elem) then true
  else
    let tys := [MirTy.ref .mut (.vec elem), elem]
    let vs := [Val.ptr p, value]
    refsValidInMem m elem value && ownedTreeOkV2 m tys vs &&
      spansPairwiseDisjoint (valueAccessSpansList m tys vs)

/-- `alloc::vec::Vec::<T>::reserve(&mut self, additional: usize)`
(`library/alloc/src/vec/mod.rs:1470-1472` and
`library/alloc/src/raw_vec/mod.rs:766-768`):

> "pub fn reserve(&mut self, additional: usize) {
>     self.buf.reserve(self.len, additional);
> }"

> "additional > self.capacity(elem_layout.size()).wrapping_sub(len)"

The model grows exactly when `len + additional > cap`; an overflowing
`len + additional` is a capacity-overflow panic. -/
noncomputable def evalVecReserveOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (additional : UInt64) : CoreCallOutcome :=
  match readVecFromRef m true elem selfPtr, layoutOfTyV2 elem with
  | .error k, _ => .fault k
  | _, none => .fault .unsupported
  | .ok v, some lay =>
    let minCap := v.len.toNat + additional.toNat
    if !Nat.blt minCap (Nat.pow 2 tp.ptrBits) then
      .panicked
    else
      match ensureVecCapacityOutcome m lay v minCap with
      | none => .panicked
      | some (.error k) => .fault k
      | some (.ok (m1, v1)) => unitOutcomeOfExcept (writeVecToRef m1 selfPtr v1)

/-- `alloc::vec::Vec::<T>::resize(&mut self, new_len: usize, value: T)`
(`library/alloc/src/vec/mod.rs:3529-3537`):

> "if new_len > len {
>     self.extend_with(new_len - len, value)
> } else {
>     self.truncate(new_len);
> }"

`extend_with` calls `self.reserve(n)` and then writes `n` copies of `value`;
`truncate` sets `len` and runs `ptr::drop_in_place` on the tail, which is a
no-op for the admitted data element types, so the tail bytes keep their
values, and it never deallocates. Only data elements (`isCopiedDataTyV2`)
are admitted: copying an owned handle's bytes would duplicate ownership of its
buffer, and truncating one would skip its drop. Capture admits the call only
for `TrivialClone` elements, whose `clone` is a copy. -/
noncomputable def evalVecResizeOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (newLen : UInt64) (value : Val) : CoreCallOutcome :=
  if !isCopiedDataTyV2 elem || !checkValV2 value elem then
    .fault .unsupported
  else
    match readVecFromRef m true elem selfPtr, layoutOfTyV2 elem,
        encodeValV2 profileV2TargetEndian elem value with
    | .error k, _, _ => .fault k
    | _, none, _ => .fault .unsupported
    | _, _, .error k => .fault k
    | .ok v, some lay, .ok valBytes =>
      if Nat.ble newLen.toNat v.len.toNat then
        unitOutcomeOfExcept (writeVecToRef m selfPtr { v with len := newLen })
      else
        match ensureVecCapacityOutcome m lay v newLen.toNat with
        | none => .panicked
        | some (.error k) => .fault k
        | some (.ok (m1, v1)) =>
          let addCount := newLen.toNat - v1.len.toNat
          let fillRes : Except FaultKind MemoryState :=
            if Nat.beq lay.size 0 then
              .ok m1
            else
              match v1.ptr.allocId with
              | none => .error .undefined
              | some aid =>
                let off := v1.ptr.offsetBytes.toNat + v1.len.toNat * lay.size
                writeBytes m1 ⟨aid, off⟩ lay.alignLog2
                  (repeatBytes addCount valBytes)
          match fillRes with
          | .error k => .fault k
          | .ok m2 =>
            unitOutcomeOfExcept
              (writeVecToRef m2 selfPtr { v1 with len := newLen })

/-- `alloc::vec::Vec::<T>::extend_from_slice(&mut self, other: &[T])`, which
for the modeled scalar element types reaches `append_elements`
(`library/alloc/src/vec/mod.rs:2937-2946`):

> "let count = other.len();
> self.reserve(count);
> let len = self.len();
> if count > 0 {
>     ...
> }
> self.len += count;"

where the elided lines copy `count` elements from `other` to index `len`.
As upstream does, the model reserves before it reads the source: when growth
retires a buffer that `other` points into, reading the source from the
post-reserve memory faults with `.undefined` rather than copying stale
bytes. The elided copy is `ptr::copy_nonoverlapping`, so a source that
overlaps the destination range also faults with `.undefined`. Only data
elements can be cloned. The separate IntoIter specialization transfers
ownership and must release the source buffer on success. -/
noncomputable def appendVecElementsV2 (transfer : Bool) (m : MemoryState)
    (elem : MirTy) (selfPtr srcPtr : PtrVal) (srcLen : UInt64) :
    CoreCallOutcome :=
  if !(if transfer then isSplicedChild elem else isCopiedDataTyV2 elem) then
    .fault .unsupported
  else
    match readVecFromRef m true elem selfPtr,
        heapBufValidInMem m false elem srcPtr srcLen srcLen,
        layoutOfTyV2 elem with
    | .error k, _, _ => .fault k
    | _, .error k, _ => .fault k
    | _, _, none => .fault .unsupported
    | .ok v, .ok (), some lay =>
      let newLen := v.len.toNat + srcLen.toNat
      if !Nat.blt newLen (Nat.pow 2 tp.ptrBits) then
        .panicked
      else
        match ensureVecCapacityOutcome m lay v newLen with
        | none => .panicked
        | some (.error k) => .fault k
        | some (.ok (m1, v1)) =>
          let srcByteCount := srcLen.toNat * lay.size
          let srcBytesRes : Except FaultKind (List AllocByte) :=
            if Nat.beq srcByteCount 0 then
              .ok []
            else
              match srcPtr.allocId with
              | none => .error .undefined
              | some srcAid =>
                readBytes m1 ⟨srcAid, srcPtr.offsetBytes.toNat⟩ srcByteCount
                  lay.alignLog2
          match srcBytesRes with
          | .error k => .fault k
          | .ok srcBytes =>
            let writeRes : Except FaultKind MemoryState :=
              if Nat.beq srcByteCount 0 then
                .ok m1
              else
                match v1.ptr.allocId with
                | none => .error .undefined
                | some dstAid =>
                  let off := v1.ptr.offsetBytes.toNat + v1.len.toNat * lay.size
                  let srcOff := srcPtr.offsetBytes.toNat
                  let sameAlloc : Bool :=
                    match srcPtr.allocId with
                    | none => false
                    | some srcAid => Nat.beq srcAid dstAid
                  -- `ptr::copy_nonoverlapping` is UB on overlapping ranges.
                  if sameAlloc && Nat.blt srcOff (off + srcByteCount) &&
                      Nat.blt off (srcOff + srcByteCount) then
                    .error .undefined
                  else
                    writeBytes m1 ⟨dstAid, off⟩ lay.alignLog2 srcBytes
            match writeRes with
            | .error k => .fault k
            | .ok m2 =>
              unitOutcomeOfExcept (writeVecToRef m2 selfPtr
                { v1 with len := UInt64.ofNat newLen })

noncomputable def evalVecExtendFromSliceOutcome :=
  appendVecElementsV2 false

/-- The specialization for IntoIter transfers the initialized prefix.
"self.append_elements(iterator.as_slice() as _);" is followed by
"iterator.forget_remaining_elements_and_dealloc();". Check the
destination and both ownership trees before the first write.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/spec_extend.rs:31-39. -/
noncomputable def appendOwnedV2 (m : MemoryState) (elem : MirTy)
    (p q : PtrVal) (cap len : UInt64) : CoreCallOutcome :=
  let src := Val.vec q cap len
  if !isSplicedChild elem then .fault .unsupported
  else if !spansPairwiseDisjoint (valueAccessSpansList m
      [.ref .mut (.vec elem), .vec elem] [.ptr p, src]) then .fault .undefined
  else match ownedValidInMem m true (.vec elem) src with
    | .error k => .fault k
    | .ok () => appendVecElementsV2 true m elem p q len

/-- `<alloc::vec::Vec<T> as Index<usize>>::index` and `IndexMut::index_mut`
(`library/alloc/src/vec/mod.rs:3866-3881`):

> "fn index(&self, index: I) -> &Self::Output {
>     Index::index(&**self, index)
> }"

which indexes the `len`-element slice; for `I = usize` that is the built-in
place `&(*slice)[self]` (`library/core/src/slice/index.rs:269-279`), guarded
by a bounds-check `Assert`. An index `idx >= len` therefore panics. -/
noncomputable def evalVecIndexOutcome (m : MemoryState) (reqMut : Mutability)
    (elem : MirTy) (selfPtr : PtrVal) (idx : UInt64) : CoreCallOutcome :=
  let isMut := Mutability.beq reqMut .mut
  match readVecFromRef m isMut elem selfPtr, layoutOfTyV2 elem with
  | .error k, _ => .fault k
  | _, none => .fault .unsupported
  | .ok v, some lay =>
    if !Nat.blt idx.toNat v.len.toNat then
      .panicked
    else
      match ptrAdvanceElem m lay.size v.ptr idx.toNat with
      | .error k => .fault k
      | .ok elemPtr =>
        match refValidInMem m reqMut elem (.ptr elemPtr) with
        | .error k => .fault k
        | .ok () => .ok (.ptr elemPtr) m

/-- Vec first borrows the initialized slice. Preserve its provenance
when the returned prefix or suffix has length zero.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/mod.rs:3866-3873
> Index::index(&**self, index)
library/core/src/slice/index.rs:435-445,528-530,567-575
> if let Some(new_len) = usize::checked_sub(self.end, self.start)
>     && self.end <= slice.len()
> (0..self.end).index(slice)
> if self.start > slice.len() {
>     slice_index_fail(self.start, slice.len(), slice.len())
-/
noncomputable def vecSharedRange (m : MemoryState) (elem : MirTy)
    (p : PtrVal) (len : UInt64) (index : MirTy × Val) : CoreCallOutcome :=
  -- Both call sites have validated the initialized slice and its
  -- nested loans. Keep the shared pair layouts out of the generic
  -- mutable slice operations. All three index forms use the same
  -- element stride, bounds and provenance.
  let bounds : Option (Nat × Nat) := match index with
    | (.range (.int .isize false), .range start stop) => some (start.toNat, stop.toNat)
    | (.rangeTo (.int .isize false), .rangeTo stop) => some (0, stop.toNat)
    | (.rangeFrom (.int .isize false), .rangeFrom start) => some (start.toNat, len.toNat)
    | _ => none
  match bounds, layoutOfTyV2 elem with
  | some (start, stop), some lay =>
    if !Nat.ble start stop || !Nat.ble stop len.toNat then .panicked
    else match ptrAdvanceElem m lay.size p start with
      | .error k => .fault k
      | .ok q => .ok (.slicePtr q (UInt64.ofNat (stop - start))) m
  | _, _ => .fault .unsupported

/-- `<alloc::vec::Vec<T> as Deref>::deref` and `DerefMut::deref_mut`
(`library/alloc/src/vec/mod.rs:3789-3805`), which return
`self.as_slice()` / `self.as_mut_slice()`: the slice of the first `len`
elements of the buffer. -/
noncomputable def evalVecDeref (m : MemoryState) (reqMut : Mutability)
    (elem : MirTy) (selfPtr : PtrVal) : Except FaultKind Val :=
  let isMut := Mutability.beq reqMut .mut
  match readVecFromRef m isMut elem selfPtr with
  | .error k => .error k
  | .ok v =>
    match refValidInMem m reqMut (.slice elem) (.slicePtr v.ptr v.len) with
    | .error k => .error k
    | .ok () => .ok (.slicePtr v.ptr v.len)

/-! ## `Box<[T]>` and `Box<T>` Contract Operations -/

/-- `<alloc::boxed::Box<[T]> as From<alloc::vec::Vec<T>>>::from(v)`
(`library/alloc/src/vec/mod.rs:4463-4486`), which is
`v.into_boxed_slice()` (`:1733-1740`):

> "self.shrink_to_fit();
> let me = ManuallyDrop::new(self);
> let buf = ptr::read(&me.buf);
> let len = me.len();
> buf.into_box(len).assume_init()"

`Vec::shrink_to_fit` (`:1604-1611`) calls `self.buf.shrink_to_fit(self.len)`
only `if self.capacity() > self.len`, and `RawVecInner::shrink_unchecked`
(`library/alloc/src/raw_vec/mod.rs:835-860`) returns early for an unallocated
or zero-sized buffer, deallocates when shrinking to `0`, and otherwise calls
`Allocator::shrink`:

> "// If shrinking to 0, deallocate the buffer. We don't reach this point
> // for the T::IS_ZST case since current_memory() will have returned
> // None.
> if cap == 0 {
>     unsafe { self.alloc.deallocate(ptr, layout) };"

Following Miri, a reallocation is a fresh allocation plus a copy of the `len`
initialized elements, so the old `AllocId` is retired and any pointer into the
old buffer (including its excess capacity) loses its provenance. When
`cap = len`, or for zero-sized elements, the buffer is kept unchanged. -/
noncomputable def evalBoxFromVec (m : MemoryState) (elem : MirTy)
    (ptr : PtrVal) (cap len : UInt64) : Except FaultKind (Val × MemoryState) :=
  let v : VecModel := ⟨elem, ptr, cap, len⟩
  match vecValidInMem m true v, layoutOfTyV2 elem with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok (), some lay =>
    if Nat.beq lay.size 0 || Nat.beq cap.toNat len.toNat then
      .ok (.boxPtr ptr (some len), m)
    else
      let byteCount := len.toNat * lay.size
      match ptr.allocId with
      | none => .error .undefined
      | some oldAid =>
        let copiedRes : Except FaultKind (List AllocByte) :=
          if Nat.beq byteCount 0 then
            .ok []
          else
            readBytes m ⟨oldAid, ptr.offsetBytes.toNat⟩ byteCount lay.alignLog2
        match copiedRes with
        | .error k => .error k
        | .ok bytes =>
          match retireHeapBuffer m ptr with
          | .error k => .error k
          | .ok m1 =>
            if Nat.beq byteCount 0 then
              .ok (.boxPtr (danglingAligned lay.alignLog2) (some len), m1)
            else
              let (m2, newPtr) := allocHeapBuffer m1 byteCount lay.alignLog2
              match newPtr.allocId with
              | none => .error .undefined
              | some newAid =>
                match writeBytes m2 ⟨newAid, 0⟩ lay.alignLog2 bytes with
                | .error k => .error k
                | .ok m3 => .ok (.boxPtr newPtr (some len), m3)

/-- `<alloc::boxed::Box<P> as Deref>::deref` and `DerefMut::deref_mut`
(`library/alloc/src/boxed.rs:2251-2264`), which are
`&**self` / `&mut **self`: a reference to the boxed value (or slice). -/
noncomputable def evalBoxDeref (m : MemoryState) (reqMut : Mutability)
    (pointee : MirTy) (selfPtr : PtrVal) : Except FaultKind Val :=
  let isMut := Mutability.beq reqMut .mut
  match readBoxFromRef m isMut pointee selfPtr with
  | .error k => .error k
  | .ok b =>
    match b.pointee, b.len with
    | .slice _, some len =>
      let res := Val.slicePtr b.ptr len
      match refValidInMem m reqMut b.pointee res with
      | .error k => .error k
      | .ok () => .ok res
    | pt, none =>
      if isUnsizedTy pt then
        .error .unsupported
      else
        let res := Val.ptr b.ptr
        match refValidInMem m reqMut pt res with
        | .error k => .error k
        | .ok () => .ok res
    | _, _ => .error .unsupported

/-- `<alloc::boxed::Box<P> as Clone>::clone(&self)`
(`library/alloc/src/boxed.rs:2043-2049` for sized `P`, `:2077-2081` for
`P = [T]`):

> "let mut boxed = Self::new_uninit_in(self.1.clone());"

> "self.to_vec_in(alloc).into_boxed_slice()"

Both allocate a fresh buffer of exactly the boxed size (the `into_boxed_slice`
shrink is a no-op because `to_vec_in` allocates `len` elements) and copy the
boxed bytes, so the clone never shares the original's allocation. Only data
pointees and elements (`isCopiedDataTyV2`) are admitted, as for
`evalVecResizeOutcome`. -/
noncomputable def evalBoxClone (m : MemoryState) (pointee : MirTy)
    (selfPtr : PtrVal) : Except FaultKind (Val × MemoryState) :=
  match readBoxFromRef m false pointee selfPtr with
  | .error k => .error k
  | .ok b =>
    let elemAndCount : Except FaultKind (LayoutData × Nat) :=
      match b.pointee, b.len with
      | .slice elem, some len =>
        if !isCopiedDataTyV2 elem then
          .error .unsupported
        else
          match layoutOfTyV2 elem with
          | none => .error .unsupported
          | some lay => .ok (lay, len.toNat)
      | pt, none =>
        if isUnsizedTy pt || !isCopiedDataTyV2 pt then
          .error .unsupported
        else
          match layoutOfTyV2 pt with
          | none => .error .unsupported
          | some lay => .ok (lay, 1)
      | _, _ => .error .unsupported
    match elemAndCount with
    | .error k => .error k
    | .ok (lay, count) =>
      let totalBytes := count * lay.size
      if Nat.beq totalBytes 0 then
        .ok (.boxPtr (danglingAligned lay.alignLog2) b.len, m)
      else
        match b.ptr.allocId with
        | none => .error .undefined
        | some srcAid =>
          match readBytes m ⟨srcAid, b.ptr.offsetBytes.toNat⟩ totalBytes
              lay.alignLog2 with
          | .error k => .error k
          | .ok copiedBytes =>
            let (m1, newPtr) := allocHeapBuffer m totalBytes lay.alignLog2
            match newPtr.allocId with
            | none => .error .undefined
            | some newAid =>
              match writeBytes m1 ⟨newAid, 0⟩ lay.alignLog2 copiedBytes with
              | .error k => .error k
              | .ok m2 => .ok (.boxPtr newPtr b.len, m2)

/-- `alloc::boxed::Box::<T>::new(x: T)` (`library/alloc/src/boxed.rs:284-291`):

> "let ptr = box_new_uninit(<T as SizedTypeProperties>::LAYOUT) as *mut T;
> ...
> unsafe { core::intrinsics::write_via_move(ptr, x) };"

`box_new_uninit` (`:247-252`) calls `Global.allocate(layout)`, which for a
zero-sized `T` returns a dangling pointer without allocating, and calls
`handle_alloc_error` on failure, which is not modeled. -/
noncomputable def evalBoxNew (m : MemoryState) (pointee : MirTy)
    (value : Val) : Except FaultKind (Val × MemoryState) :=
  if isUnsizedTy pointee || !isOwnedDataTyV2 pointee ||
      !checkValV2 value pointee then
    .error .unsupported
  else
    match layoutOfTyV2 pointee,
        encodeValV2 profileV2TargetEndian pointee value with
    | none, _ => .error .unsupported
    | _, .error k => .error k
    | some lay, .ok valBytes =>
      if Nat.beq lay.size 0 then
        .ok (.boxPtr (danglingAligned lay.alignLog2) none, m)
      else
        let (m1, newPtr) := allocHeapBuffer m lay.size lay.alignLog2
        match newPtr.allocId with
        | none => .error .undefined
        | some newAid =>
          match writeBytes m1 ⟨newAid, 0⟩ lay.alignLog2 valBytes with
          | .error k => .error k
          | .ok m2 => .ok (.boxPtr newPtr none, m2)

/-! ## Drop Glue

After drop elaboration, a `Drop` terminator on a type with drop glue runs that
glue (`compiler/rustc_middle/src/mir/syntax.rs:744-746`, `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

> "After drop elaboration: `Drop` terminators are a complete nop for types
> that have no drop glue. For other types, `Drop` terminators behave exactly
> like a call to `core::mem::drop_glue` with a reference to the given place."

The Reference (`src/destructors.md:8-15`, `rust-lang/reference`
`ad35aca481751a06afeb23820a672b0f3b11a476`) gives the structure of that glue:

> "The destructor of a type `T` consists of:
>
> 1. If `T: Drop`, calling
> [`<T as core::ops::Drop>::drop`](core::ops::Drop::drop)
> 2. Recursively running the destructor of all of its fields.
>     * The fields of a [struct] are dropped in declaration order.
>     * The fields of the active [enum variant] are dropped in declaration
> order.
>     * The fields of a [tuple] are dropped in order.
>     * The elements of an [array] or owned [slice] are dropped from the first
> element to the last."

(Three lines are wrapped here. The list continues with closures, trait
objects, and other types.) The only `Drop` impls the model admits are those of
`Vec` and `Box`, which `dropVecV2` and `dropBoxV2` model. Capture refuses every
other type with a `Drop` impl anywhere in it. -/

mutual
  /-- Whether a value of type `ty` has drop glue in the model. This mirrors
  `needs_drop_components` (`compiler/rustc_middle/src/ty/util.rs:1498-1558`,
  `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) for the types
  the model represents:

  > "ty::Pat(ty, _) | ty::Slice(ty) => needs_drop_components_with_async(tcx,
  > ty, asyncness),
  > ty::Array(elem_ty, size) => {
  > ...
  >             // Arrays of size zero don't need drop, even if their element
  >             // type does.
  >             Some(0) => Ok(SmallVec::new()),
  > ...
  > // If any field needs drop, then the whole tuple does."

  (Dedented by eight spaces; the first line is wrapped here.) Scalars, `char`,
  `!`, `str`, references, and raw pointers have none. `Vec` and `Box` have
  `Drop` impls and always have drop glue. Structs, `Option`, and payload enums
  (`.adtEnum`) have it exactly when a field, the payload, or a field of some
  variant does, because capture refuses ADTs with any other `Drop` impl.
  Fieldless enums have none for the same reason. The state of a `vec::Drain`
  (`drainItemV2`) has drop glue although its fields have none, so
  `dropGlueV2` refuses it instead of skipping its `Drop` impl. A recursive
  struct or payload enum (`.recAdt`) and its `.recSelf` occurrences
  conservatively have drop glue (`dropGlueV2` runs it through the fuelled
  `dropGlueFuelV2`), so a recursive value is never dropped as though it owned
  nothing. `rustc-capture`
  checks this predicate against `rustc`'s `Ty::needs_drop` for every admitted
  `Drop` terminator and refuses on disagreement. `.unsupported` conservatively
  has drop glue. -/
  noncomputable def tyNeedsDropV2 : MirTy → Bool
    | .opaqueBoxedError | .opaqueHandle _ => true
    | .vec _ | .box _ | .unsupported => true
    | .recAdt _ _ | .recSelf _ => true
    | .tuple fs => tyNeedsDropV2List fs
    | .struct_ l fs =>
      (drainItemV2 (.struct_ l fs)).isSome || tyNeedsDropV2List fs
    -- A payload enum has drop glue when some variant's payload does.
    | .adtEnum _ vs => tyNeedsDropV2List vs
    | .array elem n => !Nat.beq n 0 && tyNeedsDropV2 elem
    | .slice elem | .option elem | .rangeTo elem | .rangeFrom elem
    | .range elem | .unsafeCell elem => tyNeedsDropV2 elem
    | .atomic _ => false
    | .bool
    | .int _ _
    | .nonZero _ _
    | .float _
    | .simd _ _ _
    | .unit
    | .never
    | .char
    | .ordering
    | .enum _
    | .str
    | .ref _ _
    | .rawPtr _ _
    | .dynTrait _
    | .dynMetadata _
    | .fmtFormatter | .opaquePanicLocation
    | .fnDef _
    | .fnPtr _
    | .union_ _ _ => false

  noncomputable def tyNeedsDropV2List : List MirTy → Bool
    | [] => false
    | t :: ts => tyNeedsDropV2 t || tyNeedsDropV2List ts
end

/-- Run `glue` on `count` consecutive values of type `elem` stored in
allocation `aid` from byte offset `off` with stride `size`, first to last, as
`drop_in_place` on an owned slice does (`dropGlueV2`). A missing or
uninitialized element faults. -/
noncomputable def dropStoredElemsV2
    (glue : MemoryState → Val → Except FaultKind MemoryState) (elem : MirTy)
    (aid : AllocId) (size : Nat) (m : MemoryState) :
    Nat → Nat → Except FaultKind MemoryState
  | 0, _ => .ok m
  | n + 1, off =>
    match loadIndirectV2 m elem ⟨aid, off⟩ with
    | .error k => .error k
    | .ok none => .error .undefined
    | .ok (some v) =>
      match glue m v with
      | .error k => .error k
      | .ok m1 => dropStoredElemsV2 glue elem aid size m1 n (off + size)

/-- Run `glue` on each value of `vs` in order (`dropGlueV2` on array
elements). -/
noncomputable def dropValsV2
    (glue : MemoryState → Val → Except FaultKind MemoryState)
    (m : MemoryState) : List Val → Except FaultKind MemoryState
  | [] => .ok m
  | v :: vs =>
    match glue m v with
    | .error k => .error k
    | .ok m1 => dropValsV2 glue m1 vs

/-- Drop the `count` elements of type `elem` of an owned heap buffer at `ptr`
with element layout `lay`, using `glue` for each element, unless `elem` has no
drop glue or `count` is `0`. Zero-sized elements with drop glue fault with
`.unsupported` (a zero-sized type has drop glue only through a `Drop` impl,
which capture refuses). -/
noncomputable def dropOwnedElemsV2
    (glue : MemoryState → Val → Except FaultKind MemoryState) (m : MemoryState)
    (elem : MirTy) (lay : LayoutData) (ptr : PtrVal) (count : Nat) :
    Except FaultKind MemoryState :=
  if !tyNeedsDropV2 elem || Nat.beq count 0 then
    .ok m
  else if Nat.beq lay.size 0 then
    .error .unsupported
  else
    match ptr.allocId with
    | none => .error .undefined
    | some aid =>
      dropStoredElemsV2 glue elem aid lay.size m count ptr.offsetBytes.toNat

/-- Drop glue of an owned `Vec<elem>` handle `(ptr, cap, len)`: drop the `len`
elements with `glue`, then free the buffer
(`library/alloc/src/vec/mod.rs:4286-4296`):

> "unsafe impl<#[may_dangle] T, A: Allocator> Drop for Vec<T, A> {
>     fn drop(&mut self) {
>         unsafe {
> ...
>             ptr::drop_in_place(ptr::slice_from_raw_parts_mut(
> self.as_mut_ptr(), self.len))
>         }
>         // RawVec handles deallocation
>     }
> }"

(Three comment lines are elided and the call is wrapped here.) The buffer
field's `RawVec` then deallocates through `RawVecInner::deallocate`, which frees
only what `current_memory` returns
(`library/alloc/src/raw_vec/mod.rs:420-426,633-647,872-879`):

> "const unsafe fn current_memory(&self, elem_layout: Layout) ->
> Option<(NonNull<u8>, Layout)> {
>     if elem_layout.size() == 0 || self.cap.as_inner() == 0 {
>         None"

(Dedented by four spaces; the signature is wrapped here.) So the model frees
the buffer exactly when the element size and the capacity are both nonzero,
after which every pointer into it dangles. -/
noncomputable def dropVecV2
    (glue : MemoryState → Val → Except FaultKind MemoryState) (m : MemoryState)
    (elem : MirTy) (ptr : PtrVal) (cap len : UInt64) :
    Except FaultKind MemoryState :=
  -- An owning iterator over Copy pairs retains its original buffer.
  -- Release it even if there are no elements left. Borrowed elements
  -- never free their referents. Only an owned Cow payload has glue.
  match vecRefValidInMem m true ⟨elem, ptr, cap, len⟩, layoutOfTyV2 elem with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok (), some lay =>
    match dropOwnedElemsV2 glue m elem lay ptr len.toNat with
    | .error k => .error k
    | .ok m1 =>
      if Nat.beq lay.size 0 || Nat.beq cap.toNat 0 then
        .ok m1
      else
        match ptr.allocId with
        | none => .error .undefined
        | some _ => retireHeapBuffer m1 ptr

/-- Drop glue of an owned `Box<pointee>` handle `(ptr, optLen)`: drop the
pointee (each element, for `Box<[T]>`) with `glue`, then free its allocation
unless it is zero-sized (`library/alloc/src/boxed.rs:1950-1961`):

> "fn drop(&mut self) {
>     // the T in the Box is dropped by the compiler before the destructor is
> run
>
>     let ptr = self.0;
>
>     unsafe {
>         let layout = Layout::for_value_raw(ptr.as_ptr());
>         if layout.size() != 0 {
>             self.1.deallocate(From::from(ptr.cast()), layout);
>         }
>     }
> }"

(Dedented by four spaces; one comment line is wrapped here.) For `Box<[T]>`
the size is `len` times the element size. -/
noncomputable def dropBoxV2
    (glue : MemoryState → Val → Except FaultKind MemoryState) (m : MemoryState)
    (pointee : MirTy) (ptr : PtrVal) (optLen : Option UInt64) :
    Except FaultKind MemoryState :=
  let elemTy : MirTy :=
    match pointee with
    | .slice elem => elem
    | pt => pt
  let count : Nat :=
    match optLen with
    | some n => n.toNat
    | none => 1
  match boxValidInMem m true ⟨pointee, ptr, optLen⟩, layoutOfTyV2 elemTy with
  | .error k, _ => .error k
  | _, none => .error .unsupported
  | .ok (), some lay =>
    match dropOwnedElemsV2 glue m elemTy lay ptr count with
    | .error k => .error k
    | .ok m1 =>
      if Nat.beq (count * lay.size) 0 then
        .ok m1
      else
        match ptr.allocId with
        | none => .error .undefined
        | some _ => retireHeapBuffer m1 ptr

mutual
  /-- One heap buffer's worth of the drop glue of a value of a type that may
  contain a self-recursive binder (`.recAdt`), mirroring the validity walk
  `recOwnedWalkV2`. It runs the same glue as `dropGlueV2` (fields in order,
  the payload of a `Some`, the active variant of a payload enum, array
  elements, then a `Vec`'s or `Box`'s elements or pointee before its buffer
  is freed), recursing on the type within one buffer and switching `self` to
  the innermost binder at a `.recAdt`. The element or pointee type of every
  handle is closed with `recResolveV2` (a back edge becomes the closed
  binder), and its glue is `heapRec`, the walk at one less fuel
  (`dropGlueFuelV2`). An inline `.recSelf` or an unbound back edge faults
  with `.unsupported`. -/
  noncomputable def dropGlueRecV2
      (heapRec : MemoryState → MirTy → Val → Except FaultKind MemoryState)
      (self : Option (Nat × MirTy)) (m : MemoryState) :
      MirTy → Val → Except FaultKind MemoryState
    | .recAdt j defn, v => dropGlueRecV2 heapRec (some (j, defn)) m defn v
    | .vec elem, .vec ptr cap len =>
      match recResolveV2 self elem with
      | none => .error .unsupported
      | some e => dropVecV2 (fun m' v' => heapRec m' e v') m e ptr cap len
    | .box (.slice elem), .boxPtr ptr optLen =>
      match recResolveV2 self elem with
      | none => .error .unsupported
      | some e =>
        dropBoxV2 (fun m' v' => heapRec m' e v') m (.slice e) ptr optLen
    | .box pointee, .boxPtr ptr optLen =>
      match recResolveV2 self pointee with
      | none => .error .unsupported
      | some pt => dropBoxV2 (fun m' v' => heapRec m' pt v') m pt ptr optLen
    | .tuple ts, .tuple vs => dropGlueRecFieldsV2 heapRec self m ts vs
    | .struct_ l ts, .tuple vs =>
      -- No recursive type of the model holds one of these iterators.
      if isOwningIteratorV2 (.struct_ l ts) then .error .unsupported
      else dropGlueRecFieldsV2 heapRec self m ts vs
    | .option _, .optionVal none => .ok m
    | .option inner, .optionVal (some v) => dropGlueRecV2 heapRec self m inner v
    | .adtEnum _ vs, .adtVal i p => dropGlueRecNthV2 heapRec self m vs i p
    | .unsafeCell inner, v => dropGlueRecV2 heapRec self m inner v
    | .array elem n, .array vs =>
      if !tyNeedsDropV2 (.array elem n) then
        .ok m
      else if !Nat.beq vs.length n then
        .error .unsupported
      else
        dropValsV2 (fun m' v' => dropGlueRecV2 heapRec self m' elem v') m vs
    | .recSelf _, _ => .error .unsupported
    | ty, _ => if !tyNeedsDropV2 ty then .ok m else .error .unsupported

  /-- Drop the fields `vs : ts` in order (`dropGlueRecV2`). A length mismatch
  faults with `.unsupported`. -/
  noncomputable def dropGlueRecFieldsV2
      (heapRec : MemoryState → MirTy → Val → Except FaultKind MemoryState)
      (self : Option (Nat × MirTy)) (m : MemoryState) :
      List MirTy → List Val → Except FaultKind MemoryState
    | [], [] => .ok m
    | t :: ts, v :: vs =>
      match dropGlueRecV2 heapRec self m t v with
      | .error k => .error k
      | .ok m1 => dropGlueRecFieldsV2 heapRec self m1 ts vs
    | _, _ => .error .unsupported

  /-- Drop `v` as the payload of variant `i` among `vs` (`dropGlueRecV2`). -/
  noncomputable def dropGlueRecNthV2
      (heapRec : MemoryState → MirTy → Val → Except FaultKind MemoryState)
      (self : Option (Nat × MirTy)) (m : MemoryState) :
      List MirTy → Nat → Val → Except FaultKind MemoryState
    | [], _, _ => .error .unsupported
    | t :: _, 0, v => dropGlueRecV2 heapRec self m t v
    | _ :: ts, i + 1, v => dropGlueRecNthV2 heapRec self m ts i v
end

/-- The drop glue of a value of a self-recursive type, which owns a chain of
heap buffers whose length no type bounds: `dropGlueRecV2` with `fuel` bounding
the depth of nested buffers. When the buffers form an ownership tree, as safe
Rust guarantees, each buffer on the current path is a distinct allocation that
stays live until its glue has run, so `m.allocations.length + 2` fuel
suffices. Running out of fuel (as on a cycle) faults with `.unsupported`; it
never skips the glue of a buffer. -/
noncomputable def dropGlueFuelV2 :
    Nat → MemoryState → MirTy → Val → Except FaultKind MemoryState
  | 0, _, _, _ => .error .unsupported
  | fuel + 1, m, ty, v => dropGlueRecV2 (dropGlueFuelV2 fuel) none m ty v

/-- IntoIter's drop guard uses "self.0.dealloc_only();" after
"ptr::drop_in_place(guard.0.as_raw_mut_slice());". A page path's
unvisited interval contains opaque leases with external destructors.
Stop at that boundary. Never visit a consumed prefix again or free a
path with leases outstanding.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/into_iter.rs:541-559. -/
noncomputable def exhaustedPathV2 (m : MemoryState) (ty : MirTy) (vs : List Val) :
    Except FaultKind (PtrVal × Nat) :=
  match ty, vs with
  | .struct_ _ [.vec elem, _], [.vec p cap len, .scalar first] =>
    if !isPathCursor ty || !checkValV2 (.scalar first) (.int .isize false) ||
        !Nat.beq first.bits.toNat len.toNat then .error .unsupported
    else match ownedValidInMem m true (.vec elem) (.vec p cap len),
        layoutOfTyV2 elem with
      | .ok (), some lay => .ok (p, cap.toNat * lay.size)
      | .error k, _ => .error k
      | _, none => .error .unsupported
  | _, _ => .error .unsupported

mutual
  /-- Run the drop glue of value `v : ty` against `m`:
  - `Vec` and `Box` handles drop their elements or pointee and then free their
    heap allocation (`dropVecV2`, `dropBoxV2`);
  - tuples and structs (whose values are `.tuple` field lists) drop their
    fields in order, and arrays their elements from first to last;
  - a `vec::IntoIter` (`vecIterItemV2`) drops the items that are left, and then
    the buffer, which is its first field (`dropGlueItemsV2`), while a
    `vec::Drain` faults, because capture calls its `Drop` impl instead
    (`IteratorOp.drainDrop`);
  - an `Option` drops its payload when it is `Some` and is a no-op when it
    is `None`, as the compiler-generated glue of an enum without a `Drop`
    impl drops the fields of the active variant (`Option` values carry their
    variant, so no discriminant needs to be read);
  - a payload enum (`.adtEnum`) likewise drops the fields of its active
    variant `i`, the payload struct of `.adtVal i _` (`dropGlueNthV2`). The
    Reference (`src/destructors.md:13`, `rust-lang/reference`
    `ad35aca481751a06afeb23820a672b0f3b11a476`):

    > "The fields of the active [enum variant] are dropped in declaration
    > order."

    A value read from memory carries the variant its tag decodes to
    (`decodeValV2`), so no other variant's fields are touched;
  - a value of a self-recursive type (`.recAdt`) runs the same glue through
    the fuelled walk `dropGlueFuelV2`;
  - a type without drop glue is a no-op.

  A value whose shape does not match a type with drop glue, and
  `.unsupported`, fault with `.unsupported`.

  The recursion is structural on `ty`: element and pointee glue recurse on the
  `elem`/`pointee` subterm through the `glue` argument of the helpers above.
  Which of these types can reach a `Drop` terminator is decided by the local
  type fragment (`isSupportedV2LocalTy`), not here. -/
  noncomputable def dropGlueV2 (m : MemoryState) :
      MirTy → Val → Except FaultKind MemoryState
    | .vec elem, .vec ptr cap len =>
      dropVecV2 (fun m' v' => dropGlueV2 m' elem v') m elem ptr cap len
    | .box (.slice elem), .boxPtr ptr optLen =>
      dropBoxV2 (fun m' v' => dropGlueV2 m' elem v') m (.slice elem) ptr optLen
    | .box pointee, .boxPtr ptr optLen =>
      dropBoxV2 (fun m' v' => dropGlueV2 m' pointee v') m pointee ptr optLen
    | .tuple ts, .tuple vs => dropGlueFieldsV2 m ts vs
    | .struct_ l ts, .tuple vs =>
      if (drainItemV2 (.struct_ l ts)).isSome then .error .unsupported
      else if (vecIterItemV2 (.struct_ l ts)).isSome then
        match dropGlueItemsV2 m vs ts with
        | .error k => .error k
        | .ok m1 => dropGlueFieldsV2 m1 ts vs
      else if !isPathCursor (.struct_ l ts) then dropGlueFieldsV2 m ts vs
      else match exhaustedPathV2 m (.struct_ l ts) vs with
        | .error k => .error k
        | .ok (ptr, size) =>
          if Nat.beq size 0 then .ok m else retireHeapBuffer m ptr
    | .option _, .optionVal none => .ok m
    | .option inner, .optionVal (some v) => dropGlueV2 m inner v
    | .adtEnum _ vs, .adtVal i p => dropGlueNthV2 m vs i p
    | .array elem n, .array vs =>
      if !tyNeedsDropV2 (.array elem n) then
        .ok m
      else if !Nat.beq vs.length n then
        .error .unsupported
      else
        dropValsV2 (fun m' v' => dropGlueV2 m' elem v') m vs
    | .recAdt j defn, v =>
      dropGlueFuelV2 (m.allocations.length + 2) m (.recAdt j defn) v
    | .unsafeCell inner, v => dropGlueV2 m inner v
    | ty, _ => if tyNeedsDropV2 ty then .error .unsupported else .ok m

  /-- Drop the fields `vs : ts` in order (`dropGlueV2`). A length mismatch
  faults with `.unsupported`. -/
  noncomputable def dropGlueFieldsV2 (m : MemoryState) :
      List MirTy → List Val → Except FaultKind MemoryState
    | [], [] => .ok m
    | t :: ts, v :: vs =>
      match dropGlueV2 m t v with
      | .error k => .error k
      | .ok m1 => dropGlueFieldsV2 m1 ts vs
    | _, _ => .error .unsupported

  /-- Drop `v` as the payload of variant `i` among `vs` (`dropGlueV2`). A
  variant index outside `vs` faults with `.unsupported`. -/
  noncomputable def dropGlueNthV2 (m : MemoryState) :
      List MirTy → Nat → Val → Except FaultKind MemoryState
    | [], _, _ => .error .unsupported
    | t :: _, 0, v => dropGlueV2 m t v
    | _ :: ts, i + 1, v => dropGlueNthV2 m ts i v

  /-- Drop the items that a `vec::IntoIter` with the fields `vs : ts` has left
  (`library/alloc/src/vec/into_iter.rs:553-558`, `rust-lang/rust`
  `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):

  > "let guard = DropGuard(self);
  > // destroy the remaining elements
  > unsafe {
  >     ptr::drop_in_place(guard.0.as_raw_mut_slice());
  > }
  > // now `guard` will be dropped and do the rest"

  The guard frees the buffer (`dealloc_only`). -/
  noncomputable def dropGlueItemsV2 (m : MemoryState) (vs : List Val) :
      List MirTy → Except FaultKind MemoryState
    | [_, _, .array elem _] =>
      match vs, layoutOfTyV2 elem with
      | [.vec p _ stop, .scalar next, _], some lay =>
        let first := p.offsetBytes.toNat + next.bits.toNat * lay.size
        dropOwnedElemsV2 (fun m' v' => dropGlueV2 m' elem v') m elem lay
          { p with offsetBytes := UInt64.ofNat first }
          (stop.toNat - next.bits.toNat)
      | _, _ => .error .unsupported
    | _ => .error .unsupported
end

/-! ## Panics That Own a Value -/

/-- The outcome of a call that panics while it owns `v : ty`. When the panic
unwinds, the call drops `v`, but `CoreCallOutcome.panicked` cannot say that this
freed a buffer. So the panic is modeled only for a `v` that owns no buffer: one
that can be dropped in a memory without allocations. -/
noncomputable def panicOwningV2 (ty : MirTy) (v : Val) : CoreCallOutcome :=
  match dropGlueV2 MemoryState.empty ty v with
  | .ok _ => .panicked
  | .error _ => .fault .unsupported

/-- `alloc::vec::Vec::<T>::push(&mut self, value: T)`, which calls `push_mut`
(`library/alloc/src/vec/mod.rs:1035-1049`):

> "let len = self.len;
> ...
> if len == self.buf.capacity() {
>     self.buf.grow_one();
> }
> unsafe {
>     let end = self.as_mut_ptr().add(len);
>     ptr::write(end, value);
>     self.len = len + 1;"

`grow_one` is `grow_amortized(cap, 1)` (`raw_vec/mod.rs:490-494`), modeled by
`ensureVecCapacityOutcome` with `minCap = len + 1`. It panics if the new
capacity is too large, and then the call drops `value` (`panicOwningV2`). -/
noncomputable def evalVecPushOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (value : Val) : CoreCallOutcome :=
  if !checkValV2 value elem then
    .fault .unsupported
  else if !pushLoansOkV2 m elem selfPtr value then
    .fault (valuesFaultV2 [] m [.ref .mut (.vec elem), elem]
      [.ptr selfPtr, value])
  else
    match readVecFromRef m true elem selfPtr, layoutOfTyV2 elem,
        encodeValV2 profileV2TargetEndian elem value with
    | .error k, _, _ => .fault k
    | _, none, _ => .fault .unsupported
    | _, _, .error k => .fault k
    | .ok v, some lay, .ok valBytes =>
      let newLen := v.len.toNat + 1
      match ensureVecCapacityOutcome m lay v newLen with
      | none => panicOwningV2 elem value
      | some (.error k) => .fault k
      | some (.ok (m1, v1)) =>
        let writeRes : Except FaultKind MemoryState :=
          if Nat.beq lay.size 0 then
            .ok m1
          else
            match v1.ptr.allocId with
            | none => .error .undefined
            | some aid =>
              let off := v1.ptr.offsetBytes.toNat + v1.len.toNat * lay.size
              writeBytes m1 ⟨aid, off⟩ lay.alignLog2 valBytes
        match writeRes with
        | .error k => .fault k
        | .ok m2 =>
          unitOutcomeOfExcept
            (writeVecToRef m2 selfPtr { v1 with len := UInt64.ofNat newLen })

/-! ## `CoreCallOp` Dispatch Entrypoint -/

/-- "Index::index(&**self, index)" for Index<RangeFull> on Vec<u8>
delegates to the slice implementation which returns "slice". Require
the captured empty RangeFull argument. The view has length len, even
if the vector has spare capacity.
library/alloc/src/vec/mod.rs:3866-3873 and
library/core/src/slice/index.rs:631-658, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def isFullByteIndex : List (MirTy × Val) → Bool
  | [(.ref .shared (.vec (.int .i8 false)), .ptr _),
      (.struct_ l [], .tuple [])] =>
    Nat.beq l.size 0 && Nat.beq l.alignLog2 0 && l.fieldOffsets.isEmpty
  | _ => false

/-- The only defaultable batch fields are empty vectors, an empty
range queue and optional owners. A default never fabricates a page
or allocates memory. rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1, library/alloc/src/vec/mod.rs:4304
"Vec::new()", library/alloc/src/collections/vec_deque/mod.rs:165
"VecDeque::new()", library/core/src/option.rs:2313 "None". -/
noncomputable def batchDefaultV2 (ty : MirTy) : Except FaultKind Val :=
  match ty with
  | .vec e =>
    if MirTy.beq e (.int .i8 false) || MirTy.beq e (.int .isize false) then evalVecNew e
    else .error .unsupported
  | .option t => if isPendingInsert t then .ok (.optionVal none) else .error .unsupported
  | .adtEnum l vs =>
    match vs with
    | [.struct_ _ [], .struct_ _ [t]] =>
      if (isPathPosition t || isLeafRun t) && natListBeq l.discriminants [0, 1] &&
          (layoutOfTyV2 ty).isSome then .ok (.adtVal 0 (.tuple [])) else .error .unsupported
    | _ => .error .unsupported
  | _ =>
    if (dequeSlotV2 ty).isSome then
      .ok (.tuple [.vec (danglingAligned 3) 0 0, usizeScalarVal 0])
    else .error .unsupported

/-- "self.len() == 0" need not inspect the elements, even for a
vector of owning path frames. Clearing indices sets "self.len = 0;"
before dropping a slice of usize, which has no drop glue. Taking the
entire vector runs "replace(dest, T::default())" instead, transferring
the original allocation to the result. rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/mod.rs:3028-3046,3085-3087 and
library/core/src/mem/mod.rs:849-851. -/
noncomputable def execIndexVectorV2 (m : MemoryState) (op : CoreCallOp)
    (elem : MirTy) (p : PtrVal) (dst : MirTy) : Except FaultKind (Val × MemoryState) :=
  let word := MirTy.int .isize false
  match op with
  | .vecIsEmpty =>
    if !(MirTy.beq elem word || isPathElement elem) || !MirTy.beq dst .bool then
      .error .unsupported
    else match readVecFromRef m false elem p with
      | .error k => .error k
      | .ok v => .ok (.bool (Nat.beq v.len.toNat 0), m)
  | .vecClearWord =>
    if !MirTy.beq elem word || !MirTy.beq dst .unit then .error .unsupported
    else match readVecFromRef m true elem p with
      | .error k => .error k
      | .ok v =>
        match writeVecToRef m p { v with len := 0 } with
        | .error k => .error k
        | .ok next => .ok (.unit, next)
  | .vecTakeWord =>
    if !MirTy.beq elem word || !MirTy.beq dst (.vec elem) then .error .unsupported
    else match evalVecNew elem with
      | .error k => .error k
      | .ok v => execMemReplace m (.vec elem) p v
  | _ => .error .unsupported

/-- A stored pair yields an immediate tuple. Records and ranges
retain their concrete layout. A path transfers ownership of the
lease to the caller. The cursor always retains the allocation. -/
noncomputable def recordItemV2 (ty dst : MirTy) (v : Option Val) (m : MemoryState) :
    CoreCallOutcome :=
  match dst with
  | .adtEnum _ vs =>
    if !(isStorageRecord ty || isPathElement ty) || !adtOptionShapeV2 ty vs then .fault .unsupported
    else match v with
      | none => .ok (.adtVal 0 (.tuple [])) m
      | some item => .ok (.adtVal 1 (.tuple [item])) m
  | .option t =>
    let elem := match ty with
      | .struct_ _ fs => if isBytePairV2 ty then MirTy.tuple fs else ty
      | _ => ty
    if !MirTy.beq t elem then .fault .unsupported else .ok (.optionVal v) m
  | _ => .fault .unsupported

/-- Advance the owned iterator once per successful read. The stored
pair uses the compiler's actual offsets. A path drains the remaining
interval before freeing the allocation including spare capacity.
"let old = self.ptr;" "old.add(1)" "ptr.read()" (rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/into_iter.rs:262-269). Rev delegates to
"self.iter.next_back()" (library/core/src/iter/adapters/rev.rs:53).
On nonempty paths "self.end = self.end.sub(1);" precedes
"Some(ptr::read(self.end))" (into_iter.rs:438-444, same pin). -/
noncomputable def nextRecordV2 (back : Bool) (m : MemoryState)
    (args : List (MirTy × Val)) (dst : MirTy) : CoreCallOutcome :=
  match args with
  | [(.ref .mut ty, .ptr p)] =>
    match ty, p.allocId with
    | .struct_ _ [.vec elem, _], some aid =>
      if !(isReversibleCursorV2 ty || (!back && (isPairCursorV2 ty || isRecordIntoIter ty))) then
        .fault .unsupported
      else match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
        | .error k => .fault k
        | .ok none => .fault .undefined
        | .ok (some (.tuple [.vec q _ len, .scalar i])) =>
          if Nat.beq i.bits.toNat len.toNat then recordItemV2 elem dst none m
          else if Nat.blt len.toNat i.bits.toNat then .fault .undefined
          else match q.allocId, layoutOfTyV2 elem with
            | none, _ => .fault .undefined
            | _, none => .fault .unsupported
            | some bid, some l =>
              let index := if back then len.toNat - 1 else i.bits.toNat
              let pos := usizeScalarVal (if back then index else index + 1)
              let field := if back then vecLenOffsetV2 else 24
              let slot := p.offsetBytes.toNat + field
              match storeIndirectV2 m (.int .isize false) ⟨aid, slot⟩ pos with
              | .error k => .fault k
              | .ok m1 =>
                let start := q.offsetBytes.toNat + l.size * index
                match loadIndirectV2 m1 elem ⟨bid, start⟩ with
                | .error k => .fault k
                | .ok none => .fault .undefined
                | .ok (some v) => recordItemV2 elem dst (some v) m1
        | .ok _ => .fault .unsupported
    | _, _ => .fault .unsupported
  | _ => .fault .unsupported

/-- Execute an allocation `CoreCallOp` without a modeled panic path in `m`,
returning `none` when `op` is not such an operation. -/
noncomputable def execAllocCoreCallInfallible (m : MemoryState)
    (op : CoreCallOp) (args : List (MirTy × Val)) (dstTy : MirTy) :
    Option (Except FaultKind (Val × MemoryState)) :=
  match op, args with
  | .vecIsEmpty, [(.ref .shared (.vec elem), .ptr p)]
  | .vecClearWord, [(.ref .mut (.vec elem), .ptr p)]
  | .vecTakeWord, [(.ref .mut (.vec elem), .ptr p)] =>
    some (execIndexVectorV2 m op elem p dstTy)
  | .defaultVal ty, [] =>
    match ty with
    | .vec _ | .option _ | .adtEnum _ _ | .struct_ _ _ =>
      if !MirTy.beq ty dstTy then some (.error .unsupported)
      else some (match batchDefaultV2 ty with
        | .error k => .error k
        | .ok v => .ok (v, m))
    | _ => none
  | .vecNew elem, [] =>
    if !MirTy.beq dstTy (.vec elem) then
      some (.error .unsupported)
    else
      some (match evalVecNew elem with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .vecNew _, _ => some (.error .unsupported)
  | .vecLen, [(.ref _ (.vec elem), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.int .isize false) then
      some (.error .unsupported)
    else
      some (match evalVecLen m elem selfPtr with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .vecLen, _ => some (.error .unsupported)
  | .vecAsPtr _ _, _ => some (.error .unsupported)
  -- "Included(x) => Included(f(x))," and likewise for Excluded.
  -- The authenticated Vec::as_slice item reads the header only for
  -- a present bound. library/core/src/ops/range.rs:751-757 and
  -- library/alloc/src/vec/mod.rs:1854-1873, rust-lang/rust
  -- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
  | .boundMapBytes, [(src, v)] =>
    some (match endpointPayloadV2 src, endpointPayloadV2 dstTy with
      | some (.ref .shared (.vec (.int .i8 false))),
          some (.ref .shared (.slice (.int .i8 false))) =>
        if !checkValV2 v src then .error .undefined
        else match v with
          | .adtVal 2 (.tuple []) => .ok (v, m)
          | .adtVal i (.tuple [.ptr p]) =>
            if !Nat.blt i 2 then .error .unsupported
            else match evalVecDeref m .shared (.int .i8 false) p with
              | .error k => .error k
              | .ok view => .ok (.adtVal i (.tuple [view]), m)
          | _ => .error .undefined
      | _, _ => .error .unsupported)
  | .boundMapBytes, _ => some (.error .unsupported)
  | .vecDeref, [(.ref _ (.vec elem), .ptr selfPtr)]
  | .vecIndexFull, [(.ref .shared (.vec elem), .ptr selfPtr), _] =>
    let full := match op with | .vecIndexFull => true | _ => false
    if (full && !isFullByteIndex args) ||
        !MirTy.beq dstTy (.ref .shared (.slice elem)) then
      some (.error .unsupported)
    else
      some (match evalVecDeref m .shared elem selfPtr with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .vecDeref, _ | .vecIndexFull, _ => some (.error .unsupported)
  | .vecDerefMut, [(.ref .mut (.vec elem), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.ref .mut (.slice elem)) then
      some (.error .unsupported)
    else
      some (match evalVecDeref m .mut elem selfPtr with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .vecDerefMut, _ => some (.error .unsupported)
  | .boxFromVec, [(.vec elem, .vec ptr cap len)] =>
    if !MirTy.beq dstTy (.box (.slice elem)) then
      some (.error .unsupported)
    else
      some (evalBoxFromVec m elem ptr cap len)
  | .boxFromVec, _ => some (.error .unsupported)
  | .boxDeref, [(.ref _ (.box pointee), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.ref .shared pointee) then
      some (.error .unsupported)
    else
      some (match evalBoxDeref m .shared pointee selfPtr with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .boxDeref, _ => some (.error .unsupported)
  | .boxDerefMut, [(.ref .mut (.box pointee), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.ref .mut pointee) then
      some (.error .unsupported)
    else
      some (match evalBoxDeref m .mut pointee selfPtr with
        | .error k => .error k
        | .ok v => .ok (v, m))
  | .boxDerefMut, _ => some (.error .unsupported)
  | .boxClone, [(.ref _ (.box pointee), .ptr selfPtr)] =>
    if !MirTy.beq dstTy (.box pointee) then
      some (.error .unsupported)
    else
      some (evalBoxClone m pointee selfPtr)
  | .boxClone, _ => some (.error .unsupported)
  | .boxNew pointee, [(valTy, val)] =>
    if !MirTy.beq valTy pointee || !MirTy.beq dstTy (.box pointee) then
      some (.error .unsupported)
    else
      some (evalBoxNew m pointee val)
  | .boxNew _, _ => some (.error .unsupported)
  | _, _ => none

/-- Both String operations reach from_utf8_unchecked. A str value
may contain arbitrary initialized bytes, but the conversion to String
requires "that the bytes passed to it are valid UTF-8." A view through
as_str also requires "The bytes passed in must be valid UTF-8."
See library/alloc/src/string.rs:1000-1006,1061-1065 and
library/core/src/str/converts.rs:153-155, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def validateStringView (m : MemoryState) :
    Val → Except FaultKind Unit
  | .slicePtr p n =>
    if !IntWidth.beq p.width .isize then .error .unsupported
    else match refValidInMem m .shared .str (.slicePtr p n) with
      | .error k => .error k
      | .ok () =>
        if strSliceUtf8InMem m p n then .ok () else .error .undefined
  | _ => .error .unsupported

/-- The TrivialClone specialization of `to_vec` on bytes and indexes
allocates exactly the slice length and copies the
initialized bytes. Even an empty input produces the Vec dangling pointer.
"let mut v = Vec::with_capacity_in(len, alloc);" followed by
"s.as_ptr().copy_to_nonoverlapping(v.as_mut_ptr(), len);" and
"v.set_len(len);" (library/alloc/src/slice.rs:446-458,838-843,
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1). -/
noncomputable def copyScalarVecV2 (words : Bool) (m : MemoryState)
    (p : PtrVal) (n : UInt64) : CoreCallOutcome :=
  let elem := if words then MirTy.int .isize false else MirTy.int .i8 false
  match sliceFromRawPartsCheck m false (if words then 8 else 1) (if words then 3 else 0) p n with
  | .error k => .fault k
  | .ok _ =>
    match evalVecWithCapacityOutcome m elem n with
    | .fault k => .fault k
    | .panicked => .panicked
    | .ok (.vec dest cap _) m1 =>
      if Nat.beq n.toNat 0 then .ok (.vec dest cap n) m1
      else match execPtrCopyNonoverlapping m1 elem p dest n.toNat with
        | .error k => .fault k
        | .ok (_, m2) => .ok (.vec dest cap n) m2
    | .ok _ _ => .fault .unsupported

noncomputable def copyByteVecV2 := copyScalarVecV2 false

/-- Reading the last element moves its value. The old bytes are spare
capacity, inaccessible through a slice of the shortened vector. The
unchanged pointer and capacity still belong to the vector. Rust performs
"self.len -= 1;" and "Some(ptr::read(self.as_ptr().add(self.len())))".
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/mod.rs:2850-2860. -/
noncomputable def popStoredV2 (m : MemoryState) (p : PtrVal) (v : VecModel)
    (dst : MirTy) : CoreCallOutcome :=
  let ret := fun x mem => sharedItemOption v.elem dst (.ok (.optionVal x) mem)
  if !(isStorageRecord v.elem || isSplicedChild v.elem || isPathElement v.elem) then .fault .unsupported
  else if Nat.beq v.len.toNat 0 then ret none m
  else
    let n := v.len.toNat - 1
    match writeVecToRef m p { v with len := UInt64.ofNat n }, v.ptr.allocId,
        layoutOfTyV2 v.elem with
    | .error k, _, _ => .fault k
    | .ok mem, some bid, some lay =>
      match loadIndirectV2 mem v.elem ⟨bid, v.ptr.offsetBytes.toNat + lay.size * n⟩ with
      | .error k => .fault k
      | .ok none => .fault .undefined
      | .ok (some x) => ret (some x) mem
    | _, _, _ => .fault .unsupported

/-- For the optional owned upper bound, "self.as_ref().map(Deref::deref)"
borrows the initialized prefix. "Some(x) => Some(x.clone())," clones
that prefix with "<[T]>::to_vec_in(&**self, alloc)". None leaves the
inactive storage untouched and allocates nothing.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/core/src/option.rs:1387-1392,2277-2282 and
library/alloc/src/vec/mod.rs:3812-3816. -/
noncomputable def readOptionalVecV2 (m : MemoryState) (p : PtrVal) :
    Except FaultKind (Option Val) :=
  let ty := MirTy.option (.vec (.int .i8 false))
  match refValidInMem m .shared ty (.ptr p), p.allocId with
  | .error k, _ => .error k
  | _, none => .error .undefined
  | .ok (), some aid =>
    match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
    | .error k => .error k
    | .ok (some (.optionVal v)) => .ok v
    | _ => .error .undefined

noncomputable def evalOptionalVecV2 (m : MemoryState) (clone : Bool)
    (p : PtrVal) (dst : MirTy) : CoreCallOutcome :=
  let inner := if clone then MirTy.vec (.int .i8 false)
    else MirTy.ref .shared (.slice (.int .i8 false))
  if !MirTy.beq dst (.option inner) then .fault .unsupported
  else match readOptionalVecV2 m p with
    | .error k => .fault k
    | .ok none => .ok (.optionVal none) m
    | .ok (some (.vec q _ n)) =>
      if !clone then .ok (.optionVal (some (.slicePtr q n))) m
      else match copyByteVecV2 m q n with
        | .ok v m1 => .ok (.optionVal (some v)) m1
        | other => other
    | _ => .fault .unsupported

/-- Clone preserves "Borrowed(b) => Borrowed(b)" and uses
"Owned(b.to_owned())" for Owned. Deref returns "Borrowed(borrowed) =>
borrowed," or "Owned(ref owned) => owned.borrow()," and AsRef returns
"self" through Deref. These views expose only the initialized prefix.
library/alloc/src/borrow.rs:196-205,343-354,459-466, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def evalByteCowRef (m : MemoryState) (clone : Bool)
    (ty : MirTy) (p : PtrVal) (dstTy : MirTy) : CoreCallOutcome :=
  let bytes := MirTy.ref .shared (.slice (.int .i8 false))
  if !isByteCow ty || !MirTy.beq dstTy (if clone then ty else bytes) then
    .fault .unsupported
  else match readByteKeyEnumV2 m ty p with
    | .error k => .fault k
    | .ok (.adtVal 0 (.tuple [v])) =>
      if clone then .ok (.adtVal 0 (.tuple [v])) m else .ok v m
    | .ok (.adtVal 1 (.tuple [.vec q _ n])) =>
      if !clone then .ok (.slicePtr q n) m
      else match copyByteVecV2 m q n with
        | .ok v m1 => .ok (.adtVal 1 (.tuple [v])) m1
        | other => other
    | .ok _ => .fault .unsupported

/-- Moving a Vec into or out of a Cow preserves the pointer, capacity and
length. Only the borrowed arm of into_owned copies: "Borrowed(borrowed) =>
borrowed.to_owned()," and "Owned(owned) => owned,". The two From impls
return "Cow::Borrowed(s)" or "Cow::Owned(v)".
library/alloc/src/borrow.rs:331-336, vec/cow.rs:5-15,31-41, rust-lang/rust
f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1. -/
noncomputable def evalByteCowMove (m : MemoryState) (op : CoreCallOp)
    (arg : MirTy × Val) (dstTy : MirTy) : CoreCallOutcome :=
  let vec := MirTy.vec (.int .i8 false)
  match op, arg with
  -- "Cow::Borrowed(v.as_slice())" for a shared Vec, library/alloc/src/
  -- vec/cow.rs:44-54 at the same pin. The Vec keeps its allocation.
  | .cowFromSlice, (.ref .shared (.vec (.int .i8 false)), .ptr p) =>
    if !isByteCow dstTy then .fault .unsupported
    else match evalVecDeref m .shared (.int .i8 false) p with
      | .error k => .fault k
      | .ok v => .ok (.adtVal 0 (.tuple [v])) m
  | .cowFromSlice, (.ref .shared (.slice (.int .i8 false)), .slicePtr p n) =>
    if !isByteCow dstTy then .fault .unsupported
    else match sliceFromRawPartsCheck m false 1 0 p n with
      | .error k => .fault k
      | .ok v => .ok (.adtVal 0 (.tuple [v])) m
  -- The reflexive Into preserves the discriminant, provenance,
  -- length and capacity. There is no clone of an owned key.
  -- "U::from(self)" and "fn from(t: T) -> T { t }" in
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/convert/mod.rs:767-791.
  | .cowIdentity, (ty, v) =>
    if !isByteCow dstTy || !MirTy.beq ty dstTy then .fault .unsupported
    else if !checkValV2 v ty || !tryPayloadValidV2 m ty v then
      .fault (valuesFaultV2 [] m [ty] [v])
    else .ok v m
  | .cowFromVec, (.vec (.int .i8 false), v) =>
    if !isByteCow dstTy then .fault .unsupported
    else match ownedValidInMem m true vec v with
      | .error k => .fault k
      | .ok () => .ok (.adtVal 1 (.tuple [v])) m
  | .cowIntoOwned, (ty, .adtVal i (.tuple [v])) =>
    if !isByteCow ty || !MirTy.beq dstTy vec then .fault .unsupported
    else match i, v with
      | 0, .slicePtr p n => copyByteVecV2 m p n
      | 1, .vec _ _ _ =>
        match ownedValidInMem m true vec v with
        | .error k => .fault k
        | .ok () => .ok v m
      | _, _ => .fault .unsupported
  | _, _ => .fault .unsupported

/-- An immediate Rust pair and its stored form have the same two
shared slice fields in declaration order. The tuple temporary has no
layout. Only the destination element supplies the verified offsets for
encoding its bytes. See isBytePairV2 and the push contract above. -/
noncomputable def pushElementMatchesV2 (elem actual : MirTy) : Bool :=
  MirTy.beq actual elem || (isBytePairV2 elem &&
    MirTy.beq actual (.tuple [.ref .shared (.slice (.int .i8 false)),
      .ref .shared (.slice (.int .i8 false))]))

/-- In-place, one-for-one collection. Read each source element before
overwriting that slot, and leave every slot beyond len alone. Both
types occupy 24 bytes with alignment 8. The IntoIter ratios are one,
and Map forwards them. There is no alignment change or remainder.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/vec/into_iter.rs:566-569 "NonZero::new(1)"
library/core/src/iter/adapters/map.rs:225-228 "I::EXPAND_BY", "I::MERGE_BY"
library/alloc/src/vec/in_place_collect.rs:168-211,232-270,298-331
"if in_place_collectible::<T, I::Src>(I::MERGE_BY, I::EXPAND_BY)"
"inner.cap.unchecked_mul(size_of::<I::Src>()) / size_of::<T>()"
"Vec::from_parts(dst_buf, len, dst_cap)"
The profile-specific step performs the read, conversion and write. -/
noncomputable def collectKeySlots {σ : Type}
    (step : σ → MemPlace → CoreCallOutcome × σ)
    (v : Val) (mem : σ → MemoryState) (buf : PtrVal) :
    Nat → Nat → σ → CoreCallOutcome × σ
  | 0, _, s => (.ok v (mem s), s)
  | n + 1, i, s =>
    match buf.allocId with
    | none => (.fault .undefined, s)
    | some aid =>
      match step s ⟨aid, buf.offsetBytes.toNat + 24 * i⟩ with
      | (.ok _ _, s1) => collectKeySlots step v mem buf n (i + 1) s1
      | other => other

/-- Validate the full input before reusing its storage. The original
Vec remains the owner of the same allocation throughout. All borrowed
key ranges must be valid and disjoint from every owned buffer. -/
noncomputable def collectOwnedKeys {σ : Type} (mem : σ → MemoryState)
    (step : MirTy → σ → MemPlace → CoreCallOutcome × σ)
    (s : σ) (args : List (MirTy × Val)) (dst : MirTy) : CoreCallOutcome × σ :=
  match args, dst with
  | [(.struct_ l [.vec e, .fnDef item], .tuple [.vec p cap n, .unit])],
      .vec (.vec (.int .i8 false)) =>
    let it := MirTy.struct_ l [.vec e, .fnDef item]
    let v := Val.vec p cap n
    let m := mem s
    if !isOwnedKeyCursor it then (.fault .unsupported, s)
    else if !checkValV2 v (.vec e) || !ownedTreeOkV2 m [.vec e] [v] then
      (.fault .undefined, s)
    else match ownedValidInMem m true (.vec e) v, keyBufferLoansV2 m (.vec e) v with
      | .error k, _ | _, .error k => (.fault k, s)
      | .ok _, .ok _ =>
        if !spansPairwiseDisjoint (valueAccessSpans m (.vec e) v) then
          (.fault .undefined, s)
        else collectKeySlots (step e) v mem p n.toNat 0 s
  | _, _ => (.fault .unsupported, s)

/-- The mapper uses the same byte-copy or owned move as the direct
Cow::into_owned call. See evalByteCowMove for the pinned match. -/
noncomputable def collectKeyV2 (e : MirTy) (m : MemoryState) (place : MemPlace) :
    CoreCallOutcome × MemoryState :=
  let out := MirTy.vec (.int .i8 false)
  match loadIndirectV2 m e place with
  | .error k => (.fault k, m)
  | .ok none => (.fault .undefined, m)
  | .ok (some key) =>
    match evalByteCowMove m .cowIntoOwned (e, key) out with
    | .ok v m1 =>
      match storeIndirectV2 m1 out place v with
      | .error k => (.fault k, m1)
      | .ok m2 => (.ok .unit m2, m2)
    | other => (other, m)

/-- The last two words of VecDeque are the head and the count.
"`self[0]`, if it exists, is `buf[head]`." The raw buffer contains
uninitialized slots outside that interval. Its element is a union of
unit and four words, so even the prefix before the head need not be
initialized. The pointer, capacity and head use the same physical
order as the three words of Vec, verified by capture. The head uses
the len field in VecModel.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/collections/vec_deque/mod.rs:104-116,1705-1707. -/
noncomputable def readDequeV2 (m : MemoryState) (req : Mutability)
    (ty : MirTy) (p : PtrVal) : Except FaultKind (VecModel × Nat) :=
  match dequeSlotV2 ty, p.allocId with
  | none, _ => .error .unsupported
  | _, none => .error .undefined
  | some slot, some aid =>
    match refValidInMem m req ty (.ptr p) with
    | .error k => .error k
    | .ok () =>
      match loadIndirectV2 m ty ⟨aid, p.offsetBytes.toNat⟩ with
      | .error k => .error k
      | .ok (some (.tuple [.vec q cap head, .scalar n])) =>
        if !Nat.ble n.bits.toNat cap.toNat ||
            !(Nat.blt head.toNat cap.toNat || Nat.beq head.toNat 0)
        then .error .undefined
        else .ok (⟨slot, q, cap, head⟩, n.bits.toNat)
      | .ok _ => .error .undefined

/-- "Iter::new(a.iter(), b.iter())". The full range splits at the
physical end, with "(0..0, 0..0)" on empty. The wrapped portion
always begins at offset zero. See "let tail_len = len - head_len;"
and "(wrapped_start.as_index()..self.capacity(), 0..tail_len)" at
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/collections/vec_deque/mod.rs:1571-1574,1635-1640,1738-1767. -/
noncomputable def ringIterV2 (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (dstTy : MirTy) : CoreCallOutcome :=
  if !isRingCursorV2 dstTy then .fault .unsupported
  else match readDequeV2 m .shared ty p with
    | .error k => .fault k
    | .ok (v, n) =>
      let start := if Nat.beq n 0 then 0 else v.len.toNat
      let first := Nat.min n (v.cap.toNat - start)
      match ptrAdvanceElem m 32 v.ptr start with
      | .error k => .fault k
      | .ok q =>
        let parts := Val.tuple [.slicePtr q (UInt64.ofNat first),
          .slicePtr v.ptr (UInt64.ofNat (n - first))]
        if !tryPayloadValidV2 m dstTy parts then
          .fault (valuesFaultV2 [] m [dstTy] [parts])
        else .ok parts m

/-- Copy the shorter section when a wrapped buffer grows. The
second section can stay at the front if the first one moves to the
new end. "if head_len > tail_len && new_capacity - old_capacity >=
tail_len" selects the other case. "self.copy(self.head, new_head,
head_len)" permits overlap. Snapshot the bytes before writing.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/collections/vec_deque/mod.rs:671-719. -/
noncomputable def growDequeV2 (m : MemoryState) (v : VecModel)
    (n need : Nat) : Option (Except FaultKind (MemoryState × VecModel)) :=
  let cap := v.cap.toNat
  let head := v.len.toNat
  if Nat.ble need cap then some (.ok (m, v))
  else match ensureVecCapacityOutcome m ⟨32, 3⟩ { v with len := v.cap } need with
    | none => none
    | some (.error k) => some (.error k)
    | some (.ok (m1, w)) => some (
      if Nat.ble (head + n) cap then .ok (m1, { w with len := v.len })
      else match w.ptr.allocId with
        | none => .error .undefined
        | some aid =>
          let first := cap - head
          let last := n - first
          let tail := Nat.blt last first && Nat.ble last (w.cap.toNat - cap)
          let src := if tail then 0 else head
          let dst := if tail then cap else w.cap.toNat - first
          let count := if tail then last else first
          match readBytes m1 ⟨aid, src * 32⟩ (count * 32) 3 with
          | .error k => .error k
          | .ok bs =>
            match writeBytes m1 ⟨aid, dst * 32⟩ 3 bs with
            | .error k => .error k
            | .ok m2 =>
              .ok (m2, { w with len := if tail then v.len else UInt64.ofNat dst }))

/-- Copy a consecutive sequence of range pairs into its one or two
physical portions. "self.copy_slice(self.to_wrapped_index(self.len),
slice)" is followed by "self.len += slice.len();" and
"iterator.forget_remaining_elements_and_dealloc();".
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/collections/vec_deque/spec_extend.rs:80-90. -/
noncomputable def writeRingV2 (m : MemoryState) (v : VecModel)
    (start : Nat) (data : List AllocByte) : Except FaultKind MemoryState :=
  if data.isEmpty then .ok m
  else match v.ptr.allocId with
    | none => .error .undefined
    | some aid =>
      let room := (v.cap.toNat - start) * 32
      match writeBytes m ⟨aid, start * 32⟩ 3 (data.take room) with
      | .error k => .error k
      | .ok m1 =>
        if Nat.ble data.length room then .ok m1
        else writeBytes m1 ⟨aid, 0⟩ 3 (data.drop room)

/-- "let new_cap = self.len.checked_add(additional).expect(\"capacity
overflow\");" grows only when necessary. For a prepend,
"self.head = self.wrap_sub(self.head, 1);" and "self.len += 1;"
precede "self.buffer_write(self.head, value)". No stored element can
drop, run user code or observe the intermediate header.
rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
library/alloc/src/collections/vec_deque/mod.rs:1109-1120,2252-2262. -/
noncomputable def updateDequeV2 (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (extra : Nat) (front : Bool) (data : List AllocByte) : CoreCallOutcome :=
  match readDequeV2 m .mut ty p, p.allocId with
  | .error k, _ => .fault k
  | _, none => .fault .undefined
  | .ok (v, n), some aid =>
    match growDequeV2 m v n (n + extra) with
    | none => .panicked
    | some (.error k) => .fault k
    | some (.ok (m1, w)) =>
      let head := w.len.toNat
      let cap := w.cap.toNat
      let start := if front then Nat.mod (head + cap - 1) cap else Nat.mod (head + n) cap
      let newHead := if front then UInt64.ofNat start else w.len
      let count := if data.isEmpty then n else n + extra
      let hdr := Val.tuple [.vec w.ptr w.cap newHead, usizeScalarVal count]
      match storeIndirectV2 m1 ty ⟨aid, p.offsetBytes.toNat⟩ hdr with
      | .error k => .fault k
      | .ok m2 => unitOutcomeOfExcept (writeRingV2 m2 w start data)

/-- The source is a distinct owned vector with no pointer fields.
The transfer consumes even an empty vector with spare capacity. If the
destination cannot grow, the panic drops the source (`panicOwningV2`). -/
noncomputable def extendDequeV2 (m : MemoryState) (ty : MirTy) (p : PtrVal)
    (e : MirTy) (q : PtrVal) (cap len : UInt64) : CoreCallOutcome :=
  let src := Val.vec q cap len
  if !isRangePairV2 e then .fault .unsupported
  else if !spansPairwiseDisjoint (valueAccessSpansList m
      [.ref .mut ty, .vec e] [.ptr p, src]) then .fault .undefined
  else match ownedValidInMem m true (.vec e) src with
    | .error k => .fault k
    | .ok () =>
      if Nat.beq cap.toNat 0 then updateDequeV2 m ty p 0 false []
      else match q.allocId with
        | none => .fault .undefined
        | some aid =>
          match readBytes m ⟨aid, 0⟩ (len.toNat * 32) 3 with
          | .error k => .fault k
          | .ok bs =>
            if !unionBytesNoProv bs then .fault .unsupported
            else match updateDequeV2 m ty p len.toNat false bs with
              | .ok _ m1 => unitOutcomeOfExcept (retireHeapBuffer m1 q)
              | .panicked => panicOwningV2 (.vec e) src
              | other => other

/-- Execute an allocation `CoreCallOp` in `m`, returning `none` when `op` is
not an allocation contract operation (so `Step.lean` falls back to
`execCoreCallWithMemOutcome`). Safe unconditional panics (`Vec` index out of
bounds and capacity overflow) return `some .panicked`. -/
noncomputable def execAllocCoreCallOutcome (m : MemoryState) (op : CoreCallOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : Option CoreCallOutcome :=
  match op, args with
  | .vecIntoIterNext, _ => some (nextRecordV2 false m args dstTy)
  | .vecIntoIterNextBack, _ => some (nextRecordV2 true m args dstTy)
  | .dequeLen, [(.ref .shared ty, .ptr p)] =>
    if !MirTy.beq dstTy (.int .isize false) then some (.fault .unsupported)
    else some (match readDequeV2 m .shared ty p with
      | .error k => .fault k
      | .ok (_, n) => .ok (usizeScalarVal n) m)
  | .dequeReserve, [(.ref .mut ty, .ptr p), (.int .isize false, .scalar n)] =>
    if !MirTy.beq dstTy .unit ||
        !checkValV2 (.scalar n) (.int .isize false) then some (.fault .unsupported)
    else some (updateDequeV2 m ty p n.bits.toNat false [])
  | .dequePushFront, [(.ref .mut ty, .ptr p), (e, v)] =>
    if !MirTy.beq dstTy .unit || !isRangePairV2 e || !checkValV2 v e then
      some (.fault .unsupported)
    else some (match encodeValV2 profileV2TargetEndian e v with
      | .error k => .fault k
      | .ok bs => updateDequeV2 m ty p 1 true bs)
  | .dequeExtend, [(.ref .mut ty, .ptr p), (.vec e, .vec q cap len)] =>
    if !MirTy.beq dstTy .unit then some (.fault .unsupported)
    else some (extendDequeV2 m ty p e q cap len)
  | .dequeLen, _ | .dequeReserve, _ | .dequePushFront, _
  | .dequeExtend, _ => some (.fault .unsupported)
  -- "self.iter()" borrows only the initialized slice. The
  -- allocation and every owned key stay with the caller.
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/alloc/src/vec/mod.rs:3977-3984.
  | .sliceZip, [(it, .tuple [left]), (.ref .shared (.vec e), .ptr p)] =>
    some (match evalVecDeref m .shared e p with
      | .error k => .fault k
      | .ok right => makePathZip m it dstTy e left right)
  | .sliceIter, [(.ref .shared (.vec elem), .ptr p)] =>
    if !isSharedRecordCursor dstTy then some (.fault .unsupported)
    else some (match evalVecDeref m .shared elem p with
      | .error k => .fault k
      | .ok s => makeSliceIterator m dstTy [.ref .shared (.slice elem)] [s])
  | .sliceIter, [(.ref .shared (.struct_ l fields), .ptr p)] =>
    some (ringIterV2 m (.struct_ l fields) p dstTy)
  | .vecCollectOwned, _ =>
    some (collectOwnedKeys (fun s => s) collectKeyV2 m args dstTy).1
  -- For str the ToString specialization runs "let s: &str = self;"
  -- then "String::from(s)", which calls "s.to_owned()" and
  -- "String::from_utf8_unchecked(self.as_bytes().to_owned())".
  -- library/alloc/src/string.rs:2904-2909,3051-3085,3121-3129 and
  -- library/alloc/src/str.rs:246-252, rust-lang/rust
  -- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
  | .strToString, [(.ref .shared .str, .slicePtr p n)] =>
    if !isOwnedStringV2 dstTy then some (.fault .unsupported)
    else
      match validateStringView m (.slicePtr p n) with
      | .error k => some (.fault k)
      | .ok () =>
        match copyByteVecV2 m p n with
        | .ok v m1 => some (.ok (.tuple [v]) m1)
        | other => some other
  -- Deref returns "self.as_str()", which borrows the initialized
  -- prefix via "str::from_utf8_unchecked(self.vec.as_slice())".
  -- library/alloc/src/string.rs:1061-1065,2831-2838, rust-lang/rust
  -- f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1.
  | .stringAsStr, [(.ref .shared ty, .ptr p)] =>
    if !isOwnedStringV2 ty || !MirTy.beq dstTy (.ref .shared .str) then
      some (.fault .unsupported)
    else
      match evalVecDeref m .shared (.int .i8 false) p with
      | .error k => some (.fault k)
      | .ok view =>
        match validateStringView m view with
        | .error k => some (.fault k)
        | .ok () => some (.ok view m)
  | .strToString, _ | .stringAsStr, _ => some (.fault .unsupported)
  | .cowAsBytes, [(.ref .shared ty, .ptr p)] =>
    some (evalByteCowRef m false ty p dstTy)
  | .cowClone, [(.ref .shared ty, .ptr p)] =>
    some (evalByteCowRef m true ty p dstTy)
  -- As for the borrowed arm of Cow::into_owned, copy exactly the
  -- initialized slice. See copyByteVecV2 for the pinned specialization.
  | .vecPop, [(.ref .mut (.vec e), .ptr p)] =>
    match readVecFromRef m true e p with
    | .error k => some (.fault k)
    | .ok v => some (popStoredV2 m p v dstTy)
  | .vecExtendMove, [(.ref .mut (.vec e), .ptr p), (.vec f, .vec q cap len)] =>
    if !MirTy.beq e f || !MirTy.beq dstTy .unit then some (.fault .unsupported)
    else some (match appendOwnedV2 m e p q cap len with
      | .ok v m1 =>
        if Nat.beq cap.toNat 0 then .ok v m1
        else match retireHeapBuffer m1 q with
          | .error k => .fault k
          | .ok m2 => .ok v m2
      | .panicked => panicOwningV2 (.vec f) (.vec q cap len)
      | other => other)
  -- "Some(x) => Some(f(x))," with the inherent to_vec on [u8].
  -- rust-lang/rust f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1,
  -- library/core/src/option.rs:1157-1166 and
  -- library/alloc/src/slice.rs:372-379. See copyByteVecV2.
  | .optionMapToVec, [(.option (.ref .shared (.slice (.int .i8 false))), .optionVal v)] =>
    if !MirTy.beq dstTy (.option (.vec (.int .i8 false))) then some (.fault .unsupported)
    else some (match v with
      | none => .ok (.optionVal none) m
      | some (.slicePtr p n) =>
        match copyByteVecV2 m p n with
        | .ok vec m1 => .ok (.optionVal (some vec)) m1
        | other => other
      | some _ => .fault .unsupported)
  | .vecExtendMove, _ | .optionMapToVec, _ => some (.fault .unsupported)
  | .optionVecAsDeref, [(.ref .shared (.option (.vec (.int .i8 false))), .ptr p)] =>
    some (evalOptionalVecV2 m false p dstTy)
  | .optionCloneVec, [(.ref .shared (.option (.vec (.int .i8 false))), .ptr p)] =>
    some (evalOptionalVecV2 m true p dstTy)
  | .vecPop, _ | .optionVecAsDeref, _ | .optionCloneVec, _ => some (.fault .unsupported)
  | .sliceToVecBytes, [(.ref .shared (.slice (.int .i8 false)), .slicePtr p n)] =>
    if MirTy.beq dstTy (.vec (.int .i8 false)) then some (copyByteVecV2 m p n)
    else some (.fault .unsupported)
  | .sliceToVecUsize, [(.ref .shared (.slice (.int .isize false)), .slicePtr p n)] =>
    if MirTy.beq dstTy (.vec (.int .isize false)) then some (copyScalarVecV2 true m p n)
    else some (.fault .unsupported)
  | .sliceToVecBytes, _ | .sliceToVecUsize, _ => some (.fault .unsupported)
  | .cowFromSlice, [arg] | .cowFromVec, [arg] | .cowIdentity, [arg]
  | .cowIntoOwned, [arg] =>
    some (evalByteCowMove m op arg dstTy)
  | .cowAsBytes, _ | .cowClone, _ | .cowFromSlice, _ | .cowFromVec, _ | .cowIdentity, _
  | .cowIntoOwned, _ => some (.fault .unsupported)
  | .vecWithCapacity elem, [(.int .isize false, .scalar capSv)] =>
    if !MirTy.beq dstTy (.vec elem) then
      some (.fault .unsupported)
    else
      some (evalVecWithCapacityOutcome m elem (UInt64.ofNat capSv.bits.toNat))
  | .vecWithCapacity _, _ => some (.fault .unsupported)
  | .vecPushPath, [(.ref .mut (.vec elem), .ptr selfPtr), (valTy, val)] =>
    if !isPathElement elem || !MirTy.beq dstTy .unit || !MirTy.beq elem valTy then
      some (.fault .unsupported)
    else
      some (evalVecPushOutcome m elem selfPtr val)
  | .vecPushPath, _ => some (.fault .unsupported)
  | .vecPush, [(.ref .mut (.vec elem), .ptr selfPtr), (valTy, val)] =>
    if !MirTy.beq dstTy .unit || !pushElementMatchesV2 elem valTy then
      some (.fault .unsupported)
    else
      some (evalVecPushOutcome m elem selfPtr val)
  | .vecPush, _ => some (.fault .unsupported)
  | .vecResize,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar lenSv),
       (valTy, val)] =>
    if !MirTy.beq dstTy .unit || !MirTy.beq valTy elem then
      some (.fault .unsupported)
    else
      some (evalVecResizeOutcome m elem selfPtr
        (UInt64.ofNat lenSv.bits.toNat) val)
  | .vecResize, _ => some (.fault .unsupported)
  | .vecExtendFromSlice,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.ref _ (.slice sliceElem), .slicePtr srcPtr srcLen)] =>
    if !MirTy.beq dstTy .unit || !MirTy.beq sliceElem elem then
      some (.fault .unsupported)
    else
      some (evalVecExtendFromSliceOutcome m elem selfPtr srcPtr srcLen)
  | .vecExtendFromSlice, _ => some (.fault .unsupported)
  | .vecIndex,
      [(.ref inMut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar idxSv)] =>
    if !MirTy.beq dstTy (.ref .shared elem) then
      some (.fault .unsupported)
    else
      let _ := inMut
      some (evalVecIndexOutcome m .shared elem selfPtr
        (UInt64.ofNat idxSv.bits.toNat))
  | .vecIndex, _ => some (.fault .unsupported)
  | .vecIndexRange, [(.ref .shared (.vec elem), .ptr p), index] =>
    if !(isBytePairV2 elem || MirTy.beq elem (.int .i8 false)) ||
        !MirTy.beq dstTy (.ref .shared (.slice elem)) then
      some (.fault .unsupported)
    else some (match evalVecDeref m .shared elem p with
      | .error k => .fault k
      | .ok (.slicePtr q n) => vecSharedRange m elem q n index
      | .ok _ => .fault .unsupported)
  | .vecIndexRange, _ => some (.fault .unsupported)
  | .vecIndexMut,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar idxSv)] =>
    if !MirTy.beq dstTy (.ref .mut elem) then
      some (.fault .unsupported)
    else
      some (evalVecIndexOutcome m .mut elem selfPtr
        (UInt64.ofNat idxSv.bits.toNat))
  | .vecIndexMut, _ => some (.fault .unsupported)
  | .vecReserve,
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar addSv)] =>
    if !MirTy.beq dstTy .unit then
      some (.fault .unsupported)
    else
      some (evalVecReserveOutcome m elem selfPtr
        (UInt64.ofNat addSv.bits.toNat))
  | .vecReserve, _ => some (.fault .unsupported)
  | _, _ =>
    match execAllocCoreCallInfallible m op args dstTy with
    | some res => some (CoreCallOutcome.ofExcept res)
    | none => none

end Trusted.MirSemantics

end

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
public import Trusted.MirSemantics.CoreContracts
public import Trusted.MirSemantics.AllocContracts
public import Trusted.MirSemantics.VecContracts
public import Trusted.MirSemantics.StructuralContracts

@[expose] public section

namespace Trusted.MirSemantics

open Trusted.MirAst

variable [ByteOrder]
variable [tp : TargetLayoutProfile]

/-!
# Collection Contracts (`Trusted.MirSemantics.CollectionContracts`)

Contracts of `alloc::collections::BTreeSet`. The other `alloc` contracts follow
the code of the library function that they model. `BTreeSet` is thousands of
lines of `unsafe` code over linked nodes, so these contracts state what its
documentation promises instead, and trust `alloc` to keep the promise. Every
`library/` citation is `rust-lang/rust`
`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.

**Representation.** Capture translates `BTreeSet<T>` to a struct whose one
field is a `Vec<T>` that lists the elements in ascending order, with the size
and alignment that `rustc` gives `BTreeSet<T>`. Moving, borrowing, cloning,
comparing, and dropping a set then follow from the type. (A set clones its
elements one by one, which capture says in the operation. The model still copies
the bytes of scalars, but no body can see the difference.) The representation is
not the one in memory, where a set is a pointer to a tree, the height of the
tree, and a length. It is sound only because no body reads or writes the bytes
of a set. Safe code cannot, since the fields of `BTreeSet` are private. What
keeps `unsafe` code from it depends on the program:
- In a sequential Profile v2 program, a body with a reference, a `Box`, or a
  `Vec` in the type of a local has no raw-pointer locals
  (`bodyMixesRefsAndRawPtrsV2`). `tyHasRefV2` finds the `Vec` of a set, also
  inside a struct. So no body can make a raw pointer to a set, or to a field
  next to one, whether it owns the set or refers to it. Of the two exceptions,
  `singleArrayAccessV2` accesses exactly one borrowed array, and the pointer in
  a bounds check only yields a length (`isFakePtrMetadataLocalV2`). Transmutes
  (`evalTransmuteV2`), unions and with them `MaybeUninit`
  (`isSupportedV2DataTy`), and constants (`evalOperandToSlotV2`) admit no value
  that holds a `Vec`. A transmuted function pointer can take a set and pass it
  to a function that takes something else, but the call faults
  (`fnPtrSigCheckV2`). A function that takes raw pointers from its caller is
  verified for all bytes behind them, so its claim does not use this
  representation.
- Under Tree Borrows and in a concurrent program, other rules hold, and a raw
  pointer can reach the memory next to the place that it was made from. Capture
  refuses `BTreeSet` there.

**Entry values.** A verified function that takes a set is checked for every
list of elements, sorted or not and with repeated elements, too. So its proof
covers more values than there are sets. That is sound for a claim that no run
has undefined behavior. But a fault or a panic of the model may need a list that
no set has, so the entry domain licenses no claim that a real run has one.
Nothing accepts such a claim today: `cargo-anneal` refuses a specification with
refutations (`MirEnvelopeSpec.refutations`), and the grade of Profile v2 is
`.unbridged` (`MirProfileV2`).

**Capacity.** The elements of a `Vec` take at most `isize::MAX` bytes. A set
keeps its elements in many allocations, so nothing in Rust gives it that bound.
A claim about every value of the struct leaves larger sets out. In the model
`insert` doubles a full buffer, so it can already panic for a set of more than
half that size. With 64-bit pointers the elements of such a set take `2^62`
bytes or more. No machine has that much memory, and every receipt that relies
on these contracts states the assumption that the elements of a set take at
most `isize::MAX / 2` bytes. (A set has at most one zero-sized element, because
such elements are equal under a derived `Ord`.) A specification that a function
never panics needs a bound on the size of a set that it inserts into. With
narrower pointers larger sets can exist. Capture therefore refuses `BTreeSet`
on such a target, and the operations fault with `.unsupported`.

**Other library types.** Capture refuses the other collections and every type
that shares or synchronizes its contents. The plan for such a type, if its code
is too large to capture, is the one that `BTreeSet` follows: a trusted contract
per operation that states its documentation, over a representation that safe
code cannot tell from the real one, and only in programs where no other code
can. A receipt names each such type that its proof relies on
(`modeled_library_types`).
- `VecDeque<T>` can be the `Vec<T>` of its elements in order.
- `HashSet<T>` and `HashMap<K, V>` can be a `Vec` of their entries in an order
  that the contracts leave open. An operation whose result depends on that
  order, such as iteration, has no contract until the model has results that it
  does not determine.
- `Arc<T>`, `Mutex<T>`, and `OnceLock<T>` first need a model of memory with
  more than one owner. Here every buffer has exactly one (`ownedTreeOkV2`).
-/

/-- Whether `ty` can be the translation of `BTreeSet<elem>`. Any other struct
with a `Vec<elem>` as its only field has the same form. Only capture knows which
one is a set (`BTreeSetOp::types_match`, FIXME(#222)). -/
noncomputable def isBTreeSetTyV2 (elem : MirTy) : MirTy → Bool
  | .struct_ l [.vec t] => MirTy.beq t elem && natListBeq l.fieldOffsets [0]
  | _ => false

/-- Search the elements `elems`, the first of which has index `idx`, for `x`:
the index of the first element that is not less than `x`, and whether it equals
`x` (`library/alloc/src/collections/btree/search.rs:226-230`):

> "match key.cmp(k.borrow()) {
>     Ordering::Greater => {}
>     Ordering::Equal => return IndexResult::KV(start_index + offset),
>     Ordering::Less => return IndexResult::Edge(start_index + offset),
> }" -/
noncomputable def searchSetV2 (m : MemoryState) (elem : MirTy) (x : Val) :
    Nat → List Val → Except FaultKind (Nat × Bool)
  | idx, [] => .ok (idx, false)
  | idx, e :: es =>
    match structCmpV2 m elem x e with
    | .error k => .error k
    | .ok .greater => searchSetV2 m elem x (idx + 1) es
    | .ok .equal => .ok (idx, true)
    | .ok .less => .ok (idx, false)

/-- `BTreeSet::<T>::contains(&self, value: &T) -> bool`
(`library/alloc/src/collections/btree/set.rs:590`):

> "/// Returns `true` if the set contains an element equal to the value." -/
noncomputable def evalBTreeSetContains (m : MemoryState) (elem : MirTy)
    (selfPtr xPtr : PtrVal) : Except FaultKind Val :=
  match readVecFromRef m false elem selfPtr, readOwnedRefV2 m elem xPtr with
  | .error k, _ => .error k
  | _, .error k => .error k
  | .ok v, .ok x =>
    match heapElemsOfV2 m elem v.ptr v.len.toNat with
    | .error k => .error k
    | .ok elems =>
      match searchSetV2 m elem x 0 elems with
      | .error k => .error k
      | .ok (_, found) => .ok (.bool found)

/-- `BTreeSet::<T>::insert(&mut self, value: T) -> bool`
(`library/alloc/src/collections/btree/set.rs:878-881`):

> "/// - If the set did not previously contain an equal value, `true` is
> ///   returned.
> /// - If the set already contained an equal value, `false` is returned, and
> ///   the entry is not updated."

In the second case `value` is dropped. -/
noncomputable def evalBTreeSetInsertOutcome (m : MemoryState) (elem : MirTy)
    (selfPtr : PtrVal) (value : Val) : CoreCallOutcome :=
  match readVecFromRef m true elem selfPtr with
  | .error k => .fault k
  | .ok v =>
    match heapElemsOfV2 m elem v.ptr v.len.toNat with
    | .error k => .fault k
    | .ok elems =>
      match searchSetV2 m elem value 0 elems with
      | .error k => .fault k
      | .ok (_, true) =>
        match dropGlueV2 m elem value with
        | .error k => .fault k
        | .ok m1 => .ok (.bool false) m1
      | .ok (idx, false) =>
        match evalVecInsertOutcome m elem selfPtr (UInt64.ofNat idx) value with
        | .ok _ m1 => .ok (.bool true) m1
        | res => res

/-- Execute the operation `op` in `m`. Arguments or a destination of unexpected
types fault with `.unsupported`, and so does every operation on a target with
pointers narrower than 64 bits. `BTreeSet::new` is an empty set, which allocates
nothing, and `BTreeSet::len` is the number of its elements
(`library/alloc/src/collections/btree/set.rs:331,1249`):

> "/// Does not allocate anything on its own."

> "/// Returns the number of elements in the set." -/
noncomputable def execBTreeSetOpOutcome (m : MemoryState) (op : BTreeSetOp)
    (args : List (MirTy × Val)) (dstTy : MirTy) : CoreCallOutcome :=
  if !Nat.beq tp.ptrBits 64 then
    .fault .unsupported
  else match op, args with
  | .new elem, [] =>
    if !isBTreeSetTyV2 elem dstTy then
      .fault .unsupported
    else
      match evalVecNew elem with
      | .error k => .fault k
      | .ok v => .ok (.tuple [v]) m
  | .len elem, [(.ref .shared setTy, .ptr p)] =>
    if !isBTreeSetTyV2 elem setTy || !MirTy.beq dstTy (.int .isize false) then
      .fault .unsupported
    else
      match evalVecLen m elem p with
      | .error k => .fault k
      | .ok v => .ok v m
  | .contains elem,
      [(.ref .shared setTy, .ptr p), (.ref .shared xTy, .ptr xPtr)] =>
    if !isBTreeSetTyV2 elem setTy || !MirTy.beq xTy elem ||
        !MirTy.beq dstTy .bool then
      .fault .unsupported
    else
      match evalBTreeSetContains m elem p xPtr with
      | .error k => .fault k
      | .ok v => .ok v m
  | .insert elem, [(.ref .mut setTy, .ptr p), (valTy, value)] =>
    if !isBTreeSetTyV2 elem setTy || !MirTy.beq valTy elem ||
        !MirTy.beq dstTy .bool then
      .fault .unsupported
    else
      evalBTreeSetInsertOutcome m elem p value
  | _, _ => .fault .unsupported

end Trusted.MirSemantics

end

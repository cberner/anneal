-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.RunEndTb
import RunEndTbSanity

/-!
# Negative Refutations for the End of a Tree Borrows Run

A run can end without undefined behavior of its own and leave its caller
references with which safe code causes some. Each theorem refuses such an end,
and accepts a similar one that is sound.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

/-! ## The references that the caller passed -/

/-- Whether a run may end that had the arguments `flag: &mut bool`,
`p: &mut &u8`, and `v: Box<u8>`, set `*flag` to `byte`, made `*p` point to
allocation `aid`, and freed `v`. They point to the allocations 1, 2, and 3. At
the start, `*p` points to `start`, which is 6 for a caller of safe code.
Allocation 4 is that of a local and allocation 5 a constant, and the caller gets
neither. -/
private noncomputable def endsWith (byte : UInt8) (aid : AllocId)
    (start : AllocId := 6) (breaks : Bool := true) : Bool :=
  let memory (byte : UInt8) (p : AllocId) (live : Bool) :=
    [endMemory 1 [byte], endSlot 2 p, endMemory 3 [1] .mut live,
      endMemory 6 [1]]
  let after := memory byte aid false
  let st := endState [endMut .bool, endMut (endShared endByte), .box endByte]
    [endPtr 1, endPtr 2, endBox 3] (memory 1 start true)
    (after ++ [endMemory 4 [1], endMemory 5 [1] .shared])
  tbCallerSafe [] { st with run := { st.run with mayBreakRefs := breaks } } none
    ⟨after⟩

/-- Guards `end_run_args`, `end_run_constants`, and `end_run_kept_ty`: a `bool`
is 0 or 1, and `p` may point neither to a local nor to memory that the run has
freed. It may point to a constant, which stays. That `v` itself is gone is no
problem. -/
theorem refute_end_run_args :
    endsWith 0 6 = true ∧ endsWith 2 6 = false ∧ endsWith 1 4 = false ∧
      endsWith 1 3 = false ∧ endsWith 1 5 = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_gate`: the end asks nothing of a run without code that can
break references. -/
theorem refute_end_run_gate :
    endsWith 2 6 (breaks := false) = true ∧
      endsWith 1 4 (breaks := false) = true :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_clash` and `end_run_clash_moved`: the end asks nothing of a
run whose caller had two places of which one excludes the other, here `*flag`
and `**p`, or `*v` and `**p`. The entry domain admits such callers, and
otherwise no function with these parameters could write to `flag` or free
`v`. -/
theorem refute_end_run_impossible_start :
    endsWith 2 1 (start := 1) = true ∧ endsWith 1 3 (start := 3) = true :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_clash_unique`, `end_run_clash_shares`, and
`end_run_clash_only_shared`: two places exclude each other if they have a byte
in common and one of them is the only way to it. A safe caller can have a
mutable reference to a byte that others reach through a shared cell, from the
guard of a `RefCell`. -/
theorem refute_end_run_clash :
    let place (unique cell : Bool) (off : Nat) : TbPlace :=
      { path := { unique := unique, borrowed := true }
        span := some (1, off, 2), ty := .slice endByte
        facts := { isFreeze := !cell } }
    let clash (p q : TbPlace) := (tbPlacesClash p q, tbPlacesClash q p)
    clash (place true false 0) (place false false 1) = (true, true) ∧
      clash (place true false 0) (place false false 2) = (false, false) ∧
      clash (place true false 0) (place true false 1) = (true, true) ∧
      clash (place false false 0) (place false false 1) = (false, false) ∧
      clash (place true false 0) (place false true 1) = (false, false) ∧
      clash (place true true 0) (place true true 1) = (true, true) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_clash_unknown`: a place that the model does not know excludes
no other one. Here it is behind a value of a recursive type, next to
`flag: &mut bool`, into which the run writes a 2. -/
theorem refute_end_run_clash_unknown :
    let node : MirTy := .recAdt 4 (.struct_
      { id := 4, size := 8, alignLog2 := 3, fieldOffsets := [0] }
      [.option (.box (.recSelf 4))])
    let memory (flag : UInt8) :=
      [endMemory 1 [flag], endMemory 2 [0, 0, 0, 0, 0, 0, 0, 0]]
    let ends (ty : MirTy) :=
      tbCallerSafe [] (endState [endMut ty, endMut .bool] [endPtr 2, endPtr 1]
        (memory 1) (memory 2)) none ⟨memory 2⟩
    ends (.int .i64 false) = false ∧ ends node = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_kept_ty_tuple` and `end_run_kept_ty_owned`: only the `Vec`
in a tuple is gone. A function cannot have a parameter with the type of this
struct, and it stays as it is. -/
theorem refute_end_run_kept_ty :
    let pair : List MirTy := [.vec endByte, endMut .bool]
    let mixed : MirTy :=
      .struct_ { id := 1, size := 32, alignLog2 := 3, fieldOffsets := [0, 24] }
        pair
    tbKeptTy (.tuple [.tuple pair, endByte]) =
        .tuple [.tuple [.unit, endMut .bool], endByte] ∧
      tbKeptTy mixed = mixed :=
  ⟨rfl, rfl⟩

/-- Every byte is in an `UnsafeCell`. -/
private def inCell : MiriTypeFacts := { isFreeze := false }

/-- Guards `end_run_cells` and `end_run_cells_returned`: a run that starts with
a valid value in each `UnsafeCell` leaves one there. The entry domain also has
other values, of which nothing is asked. -/
theorem refute_end_run_cell_value :
    let ends (before after : UInt8) (arg : MirTy) (ret : Option MirTy) :=
      let memory (byte : UInt8) := [endMemory 1 [byte]]
      let st := endState [endShared arg] [endPtr 1] (memory before)
        (memory after) { localFacts := [(0, inCell), (1, inCell)] }
      tbArgsValidAfter [] st (ret.map fun ty => (ty, endPtr 1, .none))
        ⟨memory after⟩
    ends 1 0 .bool none = true ∧ ends 1 2 .bool none = false ∧
      ends 2 2 .bool none = true ∧
      ends 1 1 endByte (some (endShared .bool)) = true ∧
      ends 1 2 endByte (some (endShared .bool)) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The permission to use a place -/

/-- `st` after a run that made references to allocation 1, which has `size`
bytes. Each of `refs` is the tag of one, the tag that it was made from, and its
permission now. The root of the allocation has the tag 1. The references that
are stored in other allocations have the tags `stored`. -/
private def withRefs (st : StateTb) (refs : List (Nat × Nat × MiriPerm))
    (stored : List MemPtrTag := []) (size : Nat := 1) : StateTb :=
  let nodes := (1, none, .unique) ::
    refs.map (fun x => (x.1, some x.2.1, x.2.2))
  let tree : MiriAllocTree := {
    allocId := 1
    tree := nodes.map fun x => {
      tag := x.1, parent := x.2.1
      children := (refs.filter (fun y => y.2.1 == x.1)).map (fun y => y.1) }
    segments := [{
      offset := 0, size := size
      entries := nodes.map fun x =>
        { tag := x.1, loc := ⟨x.2.2, true, .none⟩ } }] }
  { st with
    memTags := stored ++ st.memTags
    tbState := { st.tbState with
      allocTrees := miriUpsertAllocTree tree st.tbState.allocTrees } }

/-- Guards `end_run_usable` and `end_run_usable_write`: a run may not return a
mutable reference that it made from a shared one. Here tag 2 is a shared
reference to allocation 1, which the run has made. -/
theorem refute_end_run_shared_to_mutable :
    let st : StateTb :=
      { endState [] [] [] [endMemory 1 [1]] with
        tbState := {
          frames := []
          allocTrees := [{
            allocId := 1
            tree := [{ tag := 1, parent := none, children := [2] },
              { tag := 2, parent := some 1, children := [] }]
            segments := [{
              offset := 0, size := 1
              entries := [
                { tag := 1, loc :=
                    { perm := .unique, accessed := true, sifa := .none } },
                { tag := 2, loc :=
                    { perm := .frozen, accessed := true, sifa := .none } }] }]
            }] } }
    let returns (tag : Nat) :=
      tbCallerSafe [] st (some (endMut .bool, endPtr 1, .ptrTag (some tag)))
        ⟨[endMemory 1 [1]]⟩
    returns 1 = true ∧ returns 2 = false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_usable_cell`: the caller can read through a returned shared
reference, and write to a cell. A run with the argument `x: &mut u8` may return
neither a reference that an access through another one has disabled, like number
3, nor a cell that it made from a shared reference, like number 5. -/
theorem refute_end_run_permission :
    let returns (facts : MiriTypeFacts) (tag : Nat) :=
      let memory := [endMemory 1 [1]]
      let st := withRefs (endState [endMut endByte] [endPtr 1] memory memory
          { localFacts := [(0, facts)] })
        [(2, 1, .frozen), (3, 1, .disabled), (4, 1, .cell), (5, 2, .cell)]
      tbCallerSafe [] st
        (some (endShared endByte, endPtr 1, .ptrTag (some tag))) ⟨memory⟩
    returns {} 2 = true ∧ returns {} 3 = false ∧ returns inCell 4 = true ∧
      returns inCell 5 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_usable_behind_cell`: a caller that gets a `&Cell<Box<u8>>`
can write to what the `Box` owns. So the pointer in it must permit writes. -/
theorem refute_end_run_permission_behind_cell :
    let returns (tag : Nat) :=
      let memory := [endMemory 1 [1], endSlot 2 1]
      let st := withRefs (endState [] [] [] memory
          { localFacts := [(0, inCell)] })
        [(3, 1, .reservedFrz false), (4, 1, .frozen)] [⟨2, 0, tag⟩]
      tbCallerSafe [] st
        (some (endShared (.box endByte), endPtr 2, .ptrTag (some 2))) ⟨memory⟩
    returns 3 = true ∧ returns 4 = false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_usable_stored`: the same holds for what a run stores, here
`x: &mut u8` behind `p: &mut &mut u8`. -/
theorem refute_end_run_stored_permission :
    let stores (tag : Nat) :=
      let memory (p : AllocId) :=
        [endMemory 1 [1], endSlot 2 p, endMemory 6 [1]]
      let st := withRefs (endState [endMut (endMut endByte), endMut endByte]
          [endPtr 2, endPtr 1] (memory 6) (memory 1))
        [(2, 1, .frozen), (3, 1, .unique), (4, 1, .disabled)] [⟨2, 0, tag⟩]
      tbCallerSafe [] st none ⟨memory 1⟩
    stores 3 = true ∧ stores 2 = false ∧ stores 4 = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `end_run_made_from` and `end_run_root_tag`: a run stores `x: &mut u8`
behind `p: &mut &mut u8`, with the tag 2, and returns it too. The caller can use
both only if the returned reference borrows from the stored one, like number
3. -/
theorem refute_end_run_siblings :
    let returns (tag : Nat) :=
      let memory (p : AllocId) :=
        [endMemory 1 [1], endSlot 2 p, endMemory 6 [1]]
      let st := withRefs (endState [endMut (endMut endByte), endMut endByte]
          [endPtr 2, endPtr 1] (memory 6) (memory 1))
        [(2, 1, .reservedFrz false), (3, 2, .reservedFrz false),
          (4, 1, .reservedFrz false)] [⟨2, 0, 2⟩]
      tbCallerSafe [] st
        (some (endMut endByte, endPtr 1, .ptrTag (some tag))) ⟨memory 1⟩
    returns 3 = true ∧ returns 4 = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_cell_permission` and `end_run_cell_twice`: a run returns a
second reference to the cell `c: &Cell<u8>`. The caller writes through one, then
through the other one, and again. Reference 3 permits only the first write,
since it was made from the mutable reference 2. -/
theorem refute_end_run_cell_permission :
    let returns (tag : Nat) :=
      let memory := [endMemory 1 [1]]
      let st := withRefs (endState [endShared endByte] [endPtr 1] memory memory
          { localFacts := [(0, inCell), (1, inCell)] })
        [(2, 1, .unique), (3, 2, .cell), (4, 1, .cell)]
      tbCallerSafe [] st
        (some (endShared endByte, endPtr 1, .ptrTag (some tag))) ⟨memory⟩
    returns 4 = true ∧ returns 3 = false :=
  ⟨rfl, rfl⟩

/-! ## The places that a run gives its caller -/

/-- Whether a run with the arguments `args : tys` may change the memory from
`before` to `after` and return `v : ret`, as far as other places are
concerned. -/
private noncomputable def keeps (tys : List MirTy) (args : List Val)
    (before after : List Allocation) (ret : MirTy) (v : Val)
    (tmeta : TbTypeMeta := {}) (vtables : List VTableDesc := []) : Bool :=
  let st := endState tys args before after tmeta
  tbPlacesKept vtables st
    (some (ret, v, tbStampValFromRoots st.allocRootTags v)) ⟨after⟩

/-- Whether a run may return `v : ret` to a caller with the argument `arg : ty`
and eight bytes of memory in allocation 1. -/
private noncomputable def mayReturn (ty : MirTy) (arg : Val) (ret : MirTy)
    (v : Val) (facts retFacts : MiriTypeFacts := {}) : Bool :=
  let memory := [endMemory 1 [1, 0, 0, 0, 0, 0, 0, 0]]
  keeps [ty] [arg] memory memory ret v
    { localFacts := [(0, retFacts), (1, facts)] }

private def bytes (len : UInt64) (off : UInt64 := 0) : Val :=
  .slicePtr ⟨some 1, off, .isize⟩ len

/-- `struct Header { flag: bool, len: u16 }` with a padding byte. -/
private def header : MirTy :=
  .struct_ { id := 1, size := 4, alignLog2 := 1, fieldOffsets := [0, 2] }
    [.bool, .int .i16 false]

/-- Guards `end_run_places`, `end_run_later`, and `end_run_leaf_type`: a
returned `&mut u8` could write a 2 into the `bool` of the caller. A `&mut bool`
cannot, nor can one to an integer. -/
theorem refute_end_run_retyped :
    let st := endState [endMut .bool] [endPtr 1] [endMemory 1 [1]]
      [endMemory 1 [1]]
    let safe (ret : MirTy) :=
      tbCallerSafe [] st (some (endMut ret, endPtr 1, .ptrTag (some 1)))
        ⟨[endMemory 1 [1]]⟩
    let bools := endMut (.slice .bool)
    safe .bool = true ∧ safe endByte = false ∧
    mayReturn (endMut (.slice endByte)) (bytes 4) (endMut .bool)
      (endPtr 1) = true ∧
    mayReturn (endMut (.slice endByte)) (bytes 4) (endMut (.int .i32 false))
      (endPtr 1) = true ∧
    mayReturn bools (bytes 4) bools (bytes 2 1) = true ∧
    mayReturn bools (bytes 4) (endMut (.slice endByte)) (bytes 2 1) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_leaf_position`: the parts of a struct count, not the whole.
Byte 1 is padding. A `char` may not consist of the halves of two others. -/
theorem refute_end_run_retyped_field :
    let returns (arg ret : MirTy) (off : UInt64) :=
      mayReturn (endMut arg) (endPtr 1) (endMut ret) (endPtr 1 off)
    returns header .bool 0 = true ∧ returns header (.int .i16 false) 2 = true ∧
      returns header endByte 1 = true ∧ returns header endByte 0 = false ∧
      returns header header 0 = true ∧
      returns header (.int .i32 false) 0 = false ∧
      returns (.array .char 2) .char 4 = true ∧
      returns (.array .char 2) .char 2 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `end_run_leaf_lane`, `end_run_leaf_range`, and `end_run_leaf_str`:
some types have more than one value of the same kind in them. -/
theorem refute_end_run_retyped_parts :
    let word : MirTy := .int .i32 false
    mayReturn (endMut (.simd (.int .i32 false) 2 3)) (endPtr 1) (endMut word)
        (endPtr 1 4) = true ∧
      mayReturn (endMut (.range (.int .isize false))) (endPtr 1)
        (endMut (.int .isize false)) (endPtr 1) = true ∧
      mayReturn (endMut .str) (bytes 4) (endMut .str) (bytes 2 1) = true ∧
      mayReturn (endMut .str) (bytes 4) (endMut endByte) (endPtr 1) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_unknown`: the model does not know the size of a `Formatter`,
so a returned reference could point into one. Here the run returns its other
argument. -/
theorem refute_end_run_unknown_place :
    let memory := [endMemory 1 [1, 0, 0, 0, 0, 0, 0, 0], endMemory 2 [1]]
    let returns (other : MirTy) :=
      keeps [endMut other, endMut endByte] [endPtr 1, endPtr 2] memory memory
        (endMut endByte) (endPtr 2)
    returns endByte = true ∧ returns .fmtFormatter = false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_leaf_uninit`: a returned `&mut MaybeUninit<u8>` could leave
the bytes of an integer uninitialized. The other way around, any byte is
fine. -/
theorem refute_end_run_uninit :
    let maybe : MirTy := .union_
      { id := 2, size := 1, alignLog2 := 0, fieldOffsets := [0, 0] }
      [.unit, endByte]
    mayReturn (endMut endByte) (endPtr 1) (endMut maybe) (endPtr 1) = false ∧
      mayReturn (endMut maybe) (endPtr 1) (endMut endByte) (endPtr 1) = true :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_leaf_other`: nor may a returned reference to the bytes of
integers permit to write `None`, which has a payload without a value, or a part
of a pointer. -/
theorem refute_end_run_not_integers :
    let returns (ret : MirTy) :=
      mayReturn (endMut (.slice endByte)) (bytes 8) (endMut ret) (endPtr 1)
    returns (.int .i64 false) = true ∧
      returns (.option (.int .i16 false)) = false ∧
      returns (.rawPtr .shared endByte) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `end_run_shared_unique`, `end_run_shared_cell`, `end_run_ref_shared`,
and `end_run_had_cell`: next to a shared reference that the caller still has, a
run may return neither a mutable one nor one through which the caller can write.
A mutable reference to a cell permits both. -/
theorem refute_end_run_shared_place :
    let returns (arg ret : Mutability) (facts retFacts : MiriTypeFacts) :=
      mayReturn (.ref arg endByte) (endPtr 1) (.ref ret endByte) (endPtr 1)
        facts retFacts
    returns .shared .shared {} {} = true ∧
    returns .shared .mut {} {} = false ∧
    returns .shared .shared {} inCell = false ∧
    returns .shared .shared inCell {} = false ∧
    returns .shared .shared inCell inCell = true ∧
    returns .shared .mut inCell {} = false ∧
    returns .mut .mut inCell {} = true ∧
    returns .mut .shared {} inCell = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_later_facts`: each argument has its own cells. Here the run
returns the second one as a `&u8`. -/
theorem refute_end_run_second_argument :
    let returns (facts : MiriTypeFacts) :=
      let memory := [endMemory 1 [1], endMemory 6 [1]]
      keeps [endShared endByte, endShared endByte] [endPtr 1, endPtr 6] memory
        memory (endShared endByte) (endPtr 6) { localFacts := [(2, facts)] }
    returns {} = true ∧ returns inCell = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_cell_from`, `end_run_cell_to`, and `end_run_later_cell`: a
cell of another type can give the memory of the caller an invalid value, or get
one from there. -/
theorem refute_end_run_cell_types :
    let returns (arg ret : MirTy) (facts : MiriTypeFacts) :=
      mayReturn arg (endPtr 1) (endShared ret) (endPtr 1) facts inCell
    returns (endShared .bool) .bool inCell = true ∧
      returns (endShared .bool) endByte inCell = false ∧
      returns (endShared endByte) .bool inCell = false ∧
      returns (endMut endByte) .bool {} = true ∧
      returns (endMut .bool) endByte {} = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_ref_unique`: a mutable reference behind a shared one is not
the only way to its target, because the caller can have copies of the shared
one. -/
theorem refute_end_run_behind_shared :
    let returns (k : Mutability) :=
      let memory := [endSlot 2 1, endMemory 1 [1]]
      keeps [.ref k (endMut endByte)] [endPtr 2] memory memory (endMut endByte)
        (endPtr 1)
    returns .mut = true ∧ returns .shared = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_had_type`, `end_run_had_from`, `end_run_had_to`, and
`end_run_had_alloc`: a caller can have a cell `c: &[Cell<u8>]` and references to
some of its bytes, from guards. It may get these back, and no others. Here it
has `x: &[u8]` to the bytes 2 and 3, and a reference `y` to allocation 2. -/
theorem refute_end_run_had :
    let returns (ty : MirTy) (off : UInt64) :=
      let memory := [endMemory 1 [1, 0, 0, 0, 0, 0], endMemory 2 [1, 0]]
      keeps [endShared (.slice endByte), endShared (.slice endByte), endShared
          endByte] [bytes 6, bytes 2 2, endPtr 2] memory memory (endShared ty)
        (endPtr 1 off) { localFacts := [(1, inCell)] }
    returns endByte 2 = true ∧ returns endByte 3 = true ∧
      returns .bool 2 = false ∧ returns endByte 1 = false ∧
      returns endByte 4 = false ∧ returns endByte 0 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `end_run_later_had` and `end_run_cell_had`: a caller can get back
what it had, whatever else it had. No safe caller has a `bool` and a `Cell<u8>`
in the same byte, but a function cannot know that. -/
theorem refute_end_run_had_types :
    let returns (k : Mutability) (args : List MirTy) :=
      let memory := [endMemory 1 [1]]
      keeps (.ref k .bool :: args) (endPtr 1 :: args.map fun _ => endPtr 1)
        memory memory (endShared endByte) (endPtr 1)
        { localFacts := [(0, inCell), (1, inCell), (2, inCell)] }
    returns .mut [endShared endByte] = true ∧ returns .mut [] = false ∧
      returns .shared [endShared endByte] = true ∧
      returns .shared [] = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `struct Two { a: &T, b: &U }`, where one or both of the references may be
mutable. -/
private def two (a b : MirTy) : MirTy :=
  .struct_ { id := 7, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
    [a, b]

/-- Guards `end_run_had_unique` and `end_run_had_two`: a mutable reference to a
cell may go back to a caller that had one, but not together with a shared one.
Only a caller that had both, one of them from a guard, may get both. -/
theorem refute_end_run_had_both :
    let returns (args : List Mutability) (k : Mutability) :=
      let memory := [endMemory 1 [1]]
      keeps (args.map (.ref · endByte)) (args.map fun _ => endPtr 1) memory
        memory (two (.ref k endByte) (endShared endByte))
        (.tuple [endPtr 1, endPtr 1])
        { localFacts := [(1, inCell), (2, inCell)]
          structFieldFacts := [((7, 0), inCell), ((7, 1), inCell)] }
    returns [.mut] .shared = true ∧ returns [.mut] .mut = false ∧
      returns [.shared] .mut = false ∧ returns [.mut, .shared] .mut = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_returned_pairs`: the caller can use all that it gets at the
same time. -/
theorem refute_end_run_returned_pairs :
    let returns (first second : MirTy) (off : UInt64) :=
      mayReturn (endMut (.slice endByte)) (bytes 4) (.tuple [first, second])
        (.tuple [endPtr 1, endPtr 1 off])
    returns (endMut endByte) (endMut endByte) 1 = true ∧
      returns (endMut endByte) (endMut endByte) 0 = false ∧
      returns (endShared endByte) (endMut endByte) 0 = false ∧
      returns (endShared endByte) (endShared endByte) 0 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_owned`: a returned `Box` shares its memory with no other
place, not even with one that the caller borrowed from it. -/
theorem refute_end_run_owned :
    let returns (aid : AllocId) :=
      let memory := [endMemory 1 [1]]
      keeps [endMut endByte] [endPtr 1] memory (memory ++ [endMemory 7 [1]])
        (.box endByte) (endBox aid)
    returns 7 = true ∧ returns 1 = false :=
  ⟨rfl, rfl⟩

/-- Whether a run may return a `Vec<elem>` with one element and the capacity
`cap` in the new allocation 7, and store a `&mut u8` to byte `off` of that
behind `p: &mut &mut u8`. -/
private noncomputable def returnsVec (elem : MirTy) (cap : UInt64)
    (off : UInt8) : Bool :=
  let memory (to : AllocId) (off : UInt8) :=
    [endSlot 2 to off, endMemory 6 [1]]
  keeps [endMut (endMut endByte)] [endPtr 2] (memory 6 0)
    (memory 7 off ++ [endMemory 7 [1, 0, 0, 0]]) (.vec elem)
    (.vec ⟨some 7, 0, .isize⟩ cap 1)

/-- Guard `end_run_spare`: all of its buffer belongs to a `Vec`, and not only
the part with elements. -/
theorem refute_end_run_spare_capacity :
    returnsVec endByte 2 2 = true ∧ returnsVec endByte 3 2 = false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_spare_size`: the same with elements of two bytes. -/
theorem refute_end_run_spare_elements :
    returnsVec (.int .i16 false) 1 3 = true ∧
      returnsVec (.int .i16 false) 2 3 = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_vec` and `end_run_box`: the buffer of a `Vec` or a `Box`
behind a reference is a place of the caller. -/
theorem refute_end_run_buffers :
    let returns (elem : MirTy) :=
      let memory : List Allocation :=
        [{ endSlot 2 1 with
            bytes := encodeVecHandleV2 .little ⟨some 1, 0, .isize⟩ 2 2 },
          endSlot 3 6, endMemory 1 [1, 1], endMemory 6 [1]]
      let from_ (to : AllocId) :=
        keeps [endMut (.vec elem), endMut (.box elem)] [endPtr 2, endPtr 3]
          memory memory (endMut endByte) (endPtr to)
      (from_ 1, from_ 6)
    returns endByte = (true, true) ∧ returns .bool = (false, false) :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_in_tuple`, `end_run_in_struct`, `end_run_in_array`,
`end_run_in_option`, `end_run_in_enum`, `end_run_in_vec`, `end_run_in_box`, and
`end_run_in_slice`: a value leads to the places behind the references in it,
wherever these are. Here each value has a reference to allocation 1, and the run
returns a `&mut u8` to it. -/
theorem refute_end_run_containers :
    let ends (k : Mutability) : List Bool :=
      let ref := .ref k endByte
      let v := endPtr 1
      let choice : MirTy := .adtEnum
        { id := 9, size := 16, alignLog2 := 3
          discrWidth := .i8, discrSigned := false, discriminants := [0, 1]
          tagOffset := 0, tagWidth := .i8, tagSigned := false
          tagValidStart := 0, tagValidEnd := 1, encoding := .direct }
        [.unit, ref]
      let values : List (MirTy × Val) :=
        [(.tuple [.bool, ref], .tuple [.bool true, v]),
          (two .bool ref, .tuple [.bool true, v]),
          (.array ref 2, .array [endPtr 6, v]),
          (.option ref, .optionVal (some v)),
          (choice, .adtVal 1 v), (.vec ref, .vec ⟨some 2, 0, .isize⟩ 1 1),
          (.box ref, endBox 2),
          (endMut (.slice ref), .slicePtr ⟨some 2, 0, .isize⟩ 1)]
      let memory := [endMemory 1 [1], endSlot 2 1, endMemory 6 [1]]
      values.map fun x =>
        keeps [x.1] [x.2] memory memory (endMut endByte) v
    ends .mut = List.replicate 8 true ∧
      ends .shared = List.replicate 8 false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_stored`: what holds for a returned reference holds for one
that the run stores. Here it stores `q: &u8` behind `p: &mut &T` or
`p: &mut &mut T`. -/
theorem refute_end_run_stored :
    let stores (k : Mutability) :=
      let memory (p : AllocId) :=
        [endMemory 1 [1], endSlot 2 p, endMemory 6 [1]]
      keeps [endShared endByte, endMut (.ref k endByte)] [endPtr 1, endPtr 2]
        (memory 6) (memory 1) .unit .unit
    stores .shared = true ∧ stores .mut = false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_stored_pairs`: the caller can use all stored references at
the same time. Here a run stores two behind `t: &mut Two`, or copies one of
those that are there, which also copies its tag. -/
theorem refute_end_run_stored_pairs :
    let stores (a b : Mutability) (toA toB : AllocId) :=
      let memory (toA toB : AllocId) : List Allocation :=
        [{ endSlot 2 1 with bytes := endPtrBytes toA ++ endPtrBytes toB },
          endMemory 1 [1], endMemory 6 [1]]
      keeps [endMut (two (.ref a endByte) (.ref b endByte))] [endPtr 2]
        (memory 1 6) (memory toA toB) .unit .unit
    stores .mut .mut 6 1 = true ∧ stores .shared .shared 1 1 = true ∧
      stores .mut .mut 1 1 = false ∧ stores .mut .shared 1 1 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_stored_in`: a stored reference may borrow from an argument,
but not from the place that it is stored in. Here a run stores a reference
behind `t: &mut Two`, to the first word of `*x` or of `*t` itself. -/
theorem refute_end_run_stored_in :
    let stores (to : AllocId) :=
      let word : MirTy := .int .i64 false
      let memory (to : AllocId) : List Allocation :=
        [{ endSlot 2 6 with
            bytes := (endMemory 0 [1, 0, 0, 0, 0, 0, 0, 0]).bytes ++
              endPtrBytes to },
          endMemory 1 [1, 0, 0, 0, 0, 0, 0, 0],
          endMemory 6 [1, 0, 0, 0, 0, 0, 0, 0]]
      keeps [endMut (two word (endShared word)), endMut word]
        [endPtr 2, endPtr 1] (memory 6) (memory to) .unit .unit
    stores 1 = true ∧ stores 2 = false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_before`: the places that the caller had count, even if it
does not have them any more. Here the run makes `p: &mut &u8` point to new
memory, but others can still have a copy of the old `*p`. -/
theorem refute_end_run_before :
    let returns (k : Mutability) :=
      let memory (p : AllocId) := [endMemory 1 [1], endSlot 2 p]
      keeps [endMut (endShared endByte)] [endPtr 2] (memory 1)
        (memory 7 ++ [endMemory 7 [1]]) (.ref k endByte) (endPtr 1)
    returns .shared = true ∧ returns .mut = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_now` and `end_run_stored_now`: the places that the caller
has only since the run count too. Here the run gives `b: &mut Box<bool>` new
memory and returns a reference to that, or stores it behind `p: &mut &mut T`. -/
theorem refute_end_run_new_place :
    let ends (stored ret : MirTy) (to : AllocId) :=
      let memory (b p : AllocId) :=
        [endSlot 2 b, endSlot 3 p, endMemory 6 [1], endMemory 8 [1]]
      keeps [endMut (.box .bool), endMut (endMut stored)] [endPtr 2, endPtr 3]
        (memory 6 8) (memory 7 to ++ [endMemory 7 [1]]) (endMut ret)
        (endPtr 7)
    ends .bool .bool 8 = true ∧ ends .bool endByte 8 = false ∧
      ends endByte .bool 8 = true ∧ ends endByte .bool 7 = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_later_shared`: only from a place that others cannot change
may a returned reference borrow. Here the run gives `b: &Cell<Box<u8>>` or
`b: &mut Cell<Box<u8>>` new memory and returns a `&u8` to that. -/
theorem refute_end_run_new_place_in_cell :
    let returns (k : Mutability) :=
      let memory (b : AllocId) := [endSlot 2 b, endMemory 6 [1]]
      keeps [.ref k (.box endByte)] [endPtr 2] (memory 6)
        (memory 7 ++ [endMemory 7 [1]]) (endShared endByte) (endPtr 7)
        { localFacts := [(1, inCell)] }
    returns .mut = true ∧ returns .shared = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_cell_behind` and `end_run_cell_ref`: through a shared
`UnsafeCell<Box<u8>>`, others can change what the `Box` owns, but not what a
shared reference in the cell points to. -/
theorem refute_end_run_behind_cell :
    let returns (inner : MirTy) (facts : MiriTypeFacts) :=
      let memory := [endSlot 2 1, endMemory 1 [1]]
      keeps [endShared inner] [endPtr 2] memory memory (endShared endByte)
        (endPtr 1) { localFacts := [(1, facts)] }
    returns (.box endByte) {} = true ∧ returns (.box endByte) inCell = false ∧
      returns (endMut endByte) inCell = false ∧
      returns (endShared endByte) inCell = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `end_run_cell_in_box`, `end_run_cell_in_vec`,
`end_run_cell_in_array`, `end_run_cell_in_option`, and `end_run_cell_in_enum`:
that goes for each place of the `Box`, and for a `Vec`. Here a run with the
argument `x: &T` returns a `&u8` to memory that `*x` owns, or has a mutable
reference to. Only the second element of the array is in a cell. -/
theorem refute_end_run_cell_containers :
    let choice : MirTy := .adtEnum
      { id := 9, size := 16, alignLog2 := 3
        discrWidth := .i8, discrSigned := false, discriminants := [0, 1]
        tagOffset := 0, tagWidth := .i8, tagSigned := false
        tagValidStart := 0, tagValidEnd := 1, encoding := .direct }
      [.struct_ { id := 10, size := 16, alignLog2 := 3, fieldOffsets := [] }
          [],
        .struct_ { id := 11, size := 16, alignLog2 := 3, fieldOffsets := [8] }
          [endMut endByte]]
    let second : MiriTypeFacts :=
      { isFreeze := false, freezeSpans := [⟨0, 8, true⟩, ⟨8, 8, false⟩] }
    let owners : List (MirTy × List AllocByte × MiriTypeFacts) :=
      [(.box endByte, endPtrBytes 1, inCell),
        (.vec endByte, encodeVecHandleV2 .little ⟨some 1, 0, .isize⟩ 1 1,
          inCell),
        (.array (.box endByte) 2, endPtrBytes 6 ++ endPtrBytes 1, second),
        (.option (.box endByte), endPtrBytes 1, inCell),
        (choice, .init 1 none :: List.replicate 7 (.init 0 none) ++
          endPtrBytes 1, inCell)]
    let returns (cell : Bool) : List Bool :=
      owners.map fun (ty, bytes, facts) =>
        let memory := [{ endSlot 2 1 with bytes := bytes }, endMemory 1 [1],
          endMemory 6 [1]]
        keeps [endShared ty] [endPtr 2] memory memory (endShared endByte)
          (endPtr 1) { localFacts := [(1, if cell then facts else {})] }
    returns false = List.replicate 5 true ∧
      returns true = List.replicate 5 false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_cell_field`: only a part of a value may be in an
`UnsafeCell`. Here `s: &S` with
`struct S { a: Box<u8>, b: UnsafeCell<Box<u8>> }`. -/
theorem refute_end_run_cell_field :
    let returns (to : AllocId) :=
      let memory : List Allocation :=
        [{ endSlot 2 1 with bytes := endPtrBytes 1 ++ endPtrBytes 6 },
          endMemory 1 [1], endMemory 6 [1]]
      keeps [endShared (two (.box endByte) (.box endByte))] [endPtr 2] memory
        memory (endShared endByte) (endPtr to)
        { localFacts := [(1, {
            isFreeze := false
            freezeSpans := [⟨0, 8, true⟩, ⟨8, 8, false⟩] })] }
    returns 1 = true ∧ returns 6 = false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_stored_facts`: a cell behind a stored reference is one too.
Here `s: &mut S` with `struct S { cell: &UnsafeCell<u8> }`. -/
theorem refute_end_run_stored_facts :
    let returns (facts : MiriTypeFacts) :=
      let memory := [endSlot 2 1, endMemory 1 [1]]
      let ty : MirTy := .struct_
        { id := 3, size := 8, alignLog2 := 3, fieldOffsets := [0] }
        [endShared endByte]
      keeps [endMut ty] [endPtr 2] memory memory (endShared endByte) (endPtr 1)
        { structFieldFacts := [((3, 0), facts)] }
    returns {} = true ∧ returns inCell = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_dyn_type`, `end_run_dyn_trait`, and `end_run_dyn_cell`: a
trait object hides the type of its value, but the caller may still have the
value itself. The model does not know whether the value has an `UnsafeCell`. -/
theorem refute_end_run_trait_object :
    let vtable (ty : MirTy) (traitId : Nat) : VTableDesc :=
      { traitId := traitId, concreteTy := ty, size := 1, alignLog2 := 0
        methods := [] }
    let vtables := [vtable .bool 0, vtable endByte 0, vtable .bool 1]
    let object (vtable : Nat) : Val := .dynPtr ⟨some 1, 0, .isize⟩ vtable
    let returns (k : Mutability) (ret : MirTy) (v : Val) :=
      let memory := [endMemory 1 [1]]
      keeps [.ref k (.dynTrait 0)] [object 0] memory memory (.ref k ret) v {}
        vtables
    returns .mut (.dynTrait 0) (object 0) = true ∧
      returns .mut (.dynTrait 0) (object 1) = false ∧
      returns .mut (.dynTrait 0) (object 2) = false ∧
      returns .mut .bool (endPtr 1) = true ∧
      returns .mut endByte (endPtr 1) = false ∧
      returns .shared (.dynTrait 0) (object 0) = true ∧
      returns .shared .bool (endPtr 1) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_unknown_value`: the model does not look into a value of a
recursive type, here behind `n: &mut Node` with
`struct Node { next: Option<Box<Node>> }`. It refuses a run that got one and
returns a reference, also one to other memory. -/
theorem refute_end_run_recursive_type :
    let node : MirTy := .recAdt 4 (.struct_
      { id := 4, size := 8, alignLog2 := 3, fieldOffsets := [0] }
      [.option (.box (.recSelf 4))])
    let returns (first : MirTy) :=
      let memory := [endMemory 2 [0, 0, 0, 0, 0, 0, 0, 0], endMemory 7 [1]]
      keeps [endMut first, endMut endByte] [endPtr 2, endPtr 7] memory memory
        (endMut endByte) (endPtr 7)
    returns (.int .i64 false) = true ∧ returns node = false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_unknown_kept`: a run that got such a value, behind a
reference or not, may have stored any reference in it. -/
theorem refute_end_run_unknown_kept :
    let node : MirTy := .recAdt 4 (.struct_
      { id := 4, size := 8, alignLog2 := 3, fieldOffsets := [0] }
      [.option (endShared (.recSelf 4))])
    let ends (ty : MirTy) (v : Val) :=
      let memory := [endMemory 2 [0, 0, 0, 0, 0, 0, 0, 0]]
      keeps [ty] [v] memory memory .unit .unit
    ends (endMut (.int .i64 false)) (endPtr 2) = true ∧
      ends (endMut node) (endPtr 2) = false ∧
      ends node (.tuple [.optionVal none]) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `end_run_usable_unknown` and `end_run_place_had_unknown`: nor may a
run return such a value. Two rules refuse it. -/
theorem refute_end_run_unknown_returned :
    let node : MirTy := .recAdt 4 (.struct_
      { id := 4, size := 8, alignLog2 := 3, fieldOffsets := [0] }
      [.option (.box (.recSelf 4))])
    let st := endState [] [] [] []
    keeps [] [] [] [] (.option (.box endByte)) (.optionVal none) = true ∧
      keeps [] [] [] [] node (.tuple [.optionVal none]) = false ∧
      tbPlaceUsable st (.unknown {} node) = false ∧
      tbPlaceHad st [] (.unknown {} node) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_depth`: 33 references in a row. The model knows the places
behind 32, and not the one behind the last. -/
theorem refute_end_run_depth :
    let nested (n : Nat) : MirTy :=
      (List.replicate n ()).foldl (fun ty _ => endMut ty) endByte
    let ends (n : Nat) :=
      let memory := (List.range n).map (fun i => endSlot (i + 1) (i + 2)) ++
        [endMemory (n + 1) [1]]
      keeps [nested n] [endPtr 1] memory memory .unit .unit
    ends 32 = true ∧ ends 33 = false :=
  by decide +kernel

/-! ## The memory beside the places of the caller -/

/-- Guards `end_run_place_had`, `end_run_place_had_bytes`,
`end_run_place_from`, `end_run_place_to`, and `end_run_place_alloc`: a run may
return a reference to a place of its caller or to new memory. Here the caller
has the bytes 2 and 3 of allocation 1 and byte 0 of allocation 2. -/
theorem refute_end_run_place_had :
    let returns (aid : AllocId) (off len : UInt64) :=
      let memory := [endMemory 1 [1, 1, 1, 1, 1], endMemory 2 [1]]
      let ty := endShared (.slice endByte)
      keeps [ty, endShared endByte] [bytes 2 2, endPtr 2] memory
        (memory ++ [endMemory 7 [1, 1]]) ty
        (.slicePtr ⟨some aid, off, .isize⟩ len)
    returns 1 2 2 = true ∧ returns 7 0 2 = true ∧ returns 1 0 1 = false ∧
      returns 1 1 1 = false ∧ returns 1 3 2 = false ∧ returns 1 4 1 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `st` with a borrow tree for allocation 1. Its root has the tag 1. The other
tags are `tags`, all made from the root, and `loc x i` is the state of the tag
`x` for byte `i`. Each of the `size` bytes has a segment of its own. -/
private noncomputable def withBytes (st : StateTb) (tags : List Nat)
    (size : Nat) (loc : Nat → Nat → MiriLocState) : StateTb :=
  let tree : MiriAllocTree := {
    allocId := 1
    tree := { tag := 1, parent := none, children := tags } ::
      tags.map (fun x => { tag := x, parent := some 1, children := [] })
    segments := (List.range size).map (fun i => {
      offset := i, size := 1
      entries := { tag := 1, loc := ⟨.unique, true, .none⟩ } ::
        tags.map (fun x => { tag := x, loc := loc x i }) }) }
  { st with tbState := { st.tbState with
      allocTrees := miriUpsertAllocTree tree st.tbState.allocTrees } }

/-- The end of a run with the arguments `y: &u8`, allocation 2 with the tag 2,
and `x: &mut u8`, which is byte 1 of allocation 1. The run used the tag 3 for
the bytes in `used`, and `x` has the tag `tag`. -/
private noncomputable def usedArgument (used : List Nat) (tag : Nat := 3) :
    StateTb :=
  let memory := [endMemory 1 [1, 1, 1], endMemory 2 [1]]
  let st := withBytes (endState [endShared endByte, endMut endByte]
      [endPtr 2, endPtr 1 1] memory memory) [3] 3
    (fun _ i => ⟨.unique, used.any (Nat.beq i), .none⟩)
  { st with run := { st.run with
      argTags := [.ptrTag (some 2), .ptrTag (some tag)] } }

private noncomputable def endsSafe (st : StateTb) : Bool :=
  tbCallerSafe [] st none st.callerMem

/-- Guards `end_run_uses`, `end_run_pointers`, `end_run_arg_tags`,
`end_run_used_refs`, `end_run_used_from`, `end_run_used_to`, and
`end_run_used_accessed`: a run may use an argument only for its place, here
byte 1. -/
theorem refute_end_run_used_beside :
    endsSafe (usedArgument [1]) = true ∧ endsSafe (usedArgument []) = true ∧
      endsSafe (usedArgument [0, 1]) = false ∧
      endsSafe (usedArgument [1, 2]) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `end_run_uses_gate` and `end_run_uses_clash`: that asks nothing of a
run without code that can break references, nor of one that no safe caller can
start. The second run here gets `x: &mut u8` as its first argument too. -/
theorem refute_end_run_used_exempt :
    let ends (breaks clash : Bool) :=
      let st := usedArgument [0, 1]
      tbUsesKept [] { st with run := { st.run with
        args := if clash then [endPtr 1 1, endPtr 1 1] else st.run.args
        mayBreakRefs := breaks } }
    ends true false = false ∧ ends false false = true ∧
      ends true true = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `end_run_used_tag`, `end_run_used_tree`, and `end_run_used_unknown`:
a reference for which the model cannot tell what the run used it for counts as
used for other bytes. That is so for one to memory that the run has freed. -/
theorem refute_end_run_used_unknown :
    let unknown (ty : MirTy) :=
      let memory := [endMemory 1 [1]]
      tbPointersKept [] (endState [endMut ty] [endPtr 1] memory memory)
    let st := usedArgument [1]
    tbPointersKept [] (usedArgument [1] 4) = false ∧
      tbPointersKept [] { st with
        tbState := { st.tbState with allocTrees := [] } } = false ∧
      unknown endByte = true ∧ unknown .fmtFormatter = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Whether a run may end that had the arguments `x: &mut u8`,
`y: &mut &mut u8`, and `p: *mut u8` and used each tag for the bytes that `used`
lists with it. `*x`, `**y`, and `*p` are the bytes 0, 1, and 2 of allocation 1,
and the pointers to them have the tags 3, 5, and 6. The function was unsafe or
not. -/
private noncomputable def usedPointers (isUnsafe : Bool)
    (used : List (Nat × Nat)) : Bool :=
  let memory := [endMemory 1 [1, 1, 1], endSlot 2 1 1]
  let st := withBytes (endState [endMut endByte, endMut (endMut endByte),
      .rawPtr .mut endByte] [endPtr 1, endPtr 2, endPtr 1 2] memory memory)
    [3, 5, 6] 3 (fun tag i => ⟨.cell, used.any (· == (tag, i)), .none⟩)
  tbPointersKept [] { st with run := { st.run with
    argTags := [.ptrTag (some 3), .ptrTag (some 2), .ptrTag (some 6)]
    memTags := [⟨2, 0, 5⟩], tracked := [(1, 5), (1, 6)]
    isUnsafe := isUnsafe } }

/-- Guards `end_run_before_tags` and `end_run_used_tracked`: a run may use a
stored reference for its place, and for no other byte. -/
theorem refute_end_run_used_stored :
    usedPointers false [(3, 0), (5, 1)] = true ∧
      usedPointers false [(5, 0)] = false ∧
      usedPointers false [(5, 2)] = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `end_run_used_raw`, `end_run_used_same_tag`, `end_run_used_contract`,
and `end_run_used_safe`: a safe function may not use a raw pointer of its
caller. An unsafe one may use it for any byte, as far as the model knows. But
that goes only for this pointer, and not for the references of the caller. -/
theorem refute_end_run_used_raw :
    usedPointers false [(6, 2)] = false ∧
      usedPointers true [(6, 0), (6, 1), (6, 2)] = true ∧
      usedPointers true [(6, 2), (3, 2)] = false ∧
      usedPointers true [(6, 2), (5, 2)] = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `end_run_used_owned`, `end_run_used_owned_ref`, and
`end_run_used_owned_unknown`: the run may use all of the buffer of a `Vec`, here
three bytes of which one is an element. What a reference in the buffer leads to
does not belong to the `Vec`, nor does what the model does not know. -/
theorem refute_end_run_used_buffer :
    let ends (elem : MirTy) (used : List Nat) :=
      let memory (buffer : List AllocByte) : List Allocation :=
        [{ endMemory 1 [] with bytes := buffer }, endMemory 6 [1, 1]]
      let (cap, buffer) : UInt64 × List AllocByte := match elem with
        | .int _ _ => (3, List.replicate 3 (.init 1 none))
        | .ref _ _ => (1, endPtrBytes 6)
        | _ => (1, List.replicate 8 (.init 0 none))
      let st := endState [.vec elem] [.vec ⟨some 1, 0, .isize⟩ cap 1]
        (memory buffer) (memory buffer)
      let tree : MiriAllocTree := {
        allocId := 6
        tree := [⟨6, none, [3]⟩, ⟨3, some 6, []⟩]
        segments := [0, 1].map fun i =>
          ⟨i, 1, [⟨6, ⟨.unique, true, .none⟩⟩,
            ⟨3, ⟨.cell, used.any (Nat.beq i), .none⟩⟩]⟩ }
      tbPointersKept [] { st with
        tbState := { st.tbState with
          allocTrees := miriUpsertAllocTree tree st.tbState.allocTrees }
        run := { st.run with memTags := [⟨1, 0, 3⟩] } }
    let node : MirTy := .recAdt 4 (.struct_
      { id := 4, size := 8, alignLog2 := 3, fieldOffsets := [0] }
      [.option (endShared (.recSelf 4))])
    ends endByte [] = true ∧ ends (endMut endByte) [0] = true ∧
      ends (endMut endByte) [0, 1] = false ∧ ends node [] = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_place_origin`: a run may give the caller a byte only through
a reference that it made from one with this byte. Here the caller has
`x: &Cell<u8>` and `y: &Cell<u8>`, the two bytes of allocation 1, with the tags
3 and 4, and a raw pointer with the tag 7. The run returns a `&Cell<u8>` to the
byte of `y`. -/
theorem refute_end_run_place_origin :
    let returns (from_ : Nat) :=
      let memory := [endMemory 1 [1, 1]]
      let ty := endShared endByte
      let st := withRefs (endState [ty, ty, .rawPtr .shared endByte]
          [endPtr 1, endPtr 1 1, endPtr 1 1] memory memory
          { localFacts := [(0, inCell), (1, inCell), (2, inCell)] })
        [(3, 1, .cell), (4, 1, .cell), (7, 1, .cell), (5, from_, .cell)] []
        (size := 2)
      tbPlacesKept [] { st with run := { st.run with
          argTags := [.ptrTag (some 3), .ptrTag (some 4), .ptrTag (some 7)] } }
        (some (ty, endPtr 1 1, .ptrTag (some 5))) ⟨memory⟩
    returns 4 = true ∧ returns 3 = false ∧ returns 7 = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## The function pointers that a run leaves -/

private def fnTy : MirTy := .fnPtr 1

/-- The address of a function, or the integer 9. -/
private def fnVal (real : Bool) : Val :=
  if real then endPtr 0 1 else .scalar ⟨.isize, false, BitVec.ofNat 128 9⟩

/-- Allocation `aid` with that. -/
private def fnMemory (aid : AllocId) (real : Bool) : Allocation :=
  if real then endSlot aid 0 1
  else { endMemory aid [9, 0, 0, 0, 0, 0, 0, 0] with alignLog2 := 3 }

/-- Whether a run with the arguments `args : tys` may change the memory from
`before` to `after` and return `v : ret`, as far as the promises of the types
are concerned (`tbPromisesKept`). The program makes the function pointers `made`
and has the conversions `conversions`, as in `TbRun`. -/
private noncomputable def keepsPromises (tys : List MirTy) (args : List Val)
    (before after : List Allocation) (ret : MirTy := .unit) (v : Val := .unit)
    (vtables : List VTableDesc := []) (made : List (Nat × Nat) := [(1, 1)])
    (conversions : List (Nat × Nat) := []) : Bool :=
  let st := endState tys args before after
  tbPromisesKept vtables { st with run := { st.run with
      madeFnPtrs := made, unsafeFnPtrs := conversions } }
    (some (ret, v, .none)) ⟨after⟩

/-- Guards `end_run_promises`, `end_run_promises_now`, and
`end_run_callable_integer`: a run may not write an integer to `g: &mut fn()`
that pointed to a function. If `g` was an integer at the start, the end asks
nothing. -/
theorem refute_end_run_fn_ptr :
    let ends (before after : Bool) :=
      tbCallerSafe [] (endState [endMut fnTy] [endPtr 1] [fnMemory 1 before]
        [fnMemory 1 after]) none ⟨[fnMemory 1 after]⟩
    ends true true = true ∧ ends true false = false ∧ ends false false = true ∧
      ends false true = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `end_run_promises_returned`, `end_run_promises_values`,
`end_run_promises_places`, and `end_run_callable_data`: the same goes for a
function pointer that the run returns, and for one behind a returned reference.
The address of data is no function either. -/
theorem refute_end_run_returned_fn_ptr :
    let returns (ty : MirTy) (v : Val) :=
      let memory := [fnMemory 1 true, fnMemory 2 false]
      keepsPromises [endShared endByte] [endPtr 1] memory memory ty v
    returns fnTy (fnVal true) = true ∧ returns fnTy (fnVal false) = false ∧
      returns fnTy (endPtr 1 1) = false ∧
      returns (endShared fnTy) (endPtr 1) = true ∧
      returns (endShared fnTy) (endPtr 2) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `end_run_callable_signature`, `end_run_made_fn_ptr_type`,
`end_run_made_fn_ptr_function`, `end_run_made_fn_ptrs`, `end_run_had_fn_ptrs`,
`end_run_unsafe_fn_ptr_to`, and `end_run_unsafe_fn_ptr_from`: a run has
`g: &mut fn()`, which pointed to function 1, and `h: &fn(u8)`, which points to
function 2. It may not write the function 2 to `g`, unless the program makes a
`fn()` to it, or converts an `fn(u8)` into an `fn()`. (In Rust, it can only
convert an `fn()` into an `unsafe fn()`.) -/
theorem refute_end_run_fn_ptr_signature :
    let writes (f : UInt8) (made conversions : List (Nat × Nat)) :=
      let memory (f : UInt8) := [endSlot 1 0 f, endSlot 2 0 2]
      keepsPromises [endMut fnTy, endShared (.fnPtr 2)] [endPtr 1, endPtr 2]
        (memory 1) (memory f) (made := made) (conversions := conversions)
    writes 1 [] [] = true ∧ writes 2 [] [] = false ∧
      writes 2 [(1, 2)] [] = true ∧ writes 2 [(2, 2)] [] = false ∧
      writes 2 [(1, 3)] [] = false ∧ writes 2 [] [(2, 1)] = true ∧
      writes 2 [] [(2, 3)] = false ∧ writes 2 [] [(3, 1)] = false ∧
      writes 3 [(3, 3)] [(3, 1)] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guards `end_run_callable_array`, `end_run_callable_field`,
`end_run_callable_option`, `end_run_callable_variant`,
`end_run_callable_cell`, `end_run_callable_no_field`, and
`end_run_callable_no_variant`: each function pointer in a value counts. A value
with fewer fields than its type, or of a variant that the type lacks, is
refused. -/
theorem refute_end_run_fn_ptr_in_value :
    let real := fnVal true
    let integer := fnVal false
    let layout (offsets : List Nat) : StructLayout :=
      { id := 5, size := 16, alignLog2 := 3, fieldOffsets := offsets }
    let either : MirTy := .adtEnum
      { id := 6, size := 16, alignLog2 := 3, discrWidth := .isize
        discrSigned := true, discriminants := [0, 1], tagOffset := 0
        tagWidth := .i8, tagSigned := false, tagValidStart := 0
        tagValidEnd := 1, encoding := .direct }
      [.unit, .struct_ (layout [8]) [fnTy]]
    let returns (ty : MirTy) (v : Val) := keepsPromises [] [] [] [] ty v
    returns (.array fnTy 2) (.array [real, real]) = true ∧
      returns (.array fnTy 2) (.array [real, integer]) = false ∧
      returns (.struct_ (layout [0, 8]) [fnTy, fnTy])
        (.tuple [real, integer]) = false ∧
      returns (.tuple [endByte, fnTy]) (.tuple [.unit, integer]) = false ∧
      returns (.option fnTy) (.optionVal none) = true ∧
      returns (.option fnTy) (.optionVal (some integer)) = false ∧
      returns either (.adtVal 0 .unit) = true ∧
      returns either (.adtVal 1 (.tuple [real])) = true ∧
      returns either (.adtVal 1 (.tuple [integer])) = false ∧
      returns (.unsafeCell fnTy) real = true ∧
      returns (.unsafeCell fnTy) integer = false ∧
      returns (.tuple [endByte, fnTy]) (.tuple [.unit]) = false ∧
      returns either (.adtVal 2 (.tuple [real])) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_promises_slice`: each element of a slice counts, and the
references behind references. -/
theorem refute_end_run_fn_ptr_behind_reference :
    let slice (len : UInt64) :=
      let memory (real : Bool) :=
        [{ endSlot 1 0 1 with bytes :=
          (endSlot 1 0 1).bytes ++ (fnMemory 1 real).bytes }]
      keepsPromises [endMut (.slice fnTy)] [.slicePtr ⟨some 1, 0, .isize⟩ len]
        (memory true) (memory false)
    let nested (after : Bool) :=
      keepsPromises [endMut (endMut fnTy)] [endPtr 2]
        [endSlot 2 1, fnMemory 1 true] [endSlot 2 1, fnMemory 1 after]
    slice 1 = true ∧ slice 2 = false ∧ nested true = true ∧
      nested false = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `end_run_promises_not_loaded`: the end refuses a function pointer that
the model cannot load, here because a union in the same struct has an address
in it. -/
theorem refute_end_run_fn_ptr_not_loaded :
    let word : MirTy := .union_ ⟨5, 8, 3, [0, 0]⟩
      [.int .isize false, .int .i32 false]
    let both : MirTy := .struct_
      { id := 4, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
      [fnTy, word]
    let memory (word : List AllocByte) : List Allocation :=
      [{ endSlot 1 0 1 with bytes := endPtrBytes 0 1 ++ word }]
    let zero := memory (List.replicate 8 (.init 0 none))
    keepsPromises [endMut both] [endPtr 1] zero zero = true ∧
      keepsPromises [endMut both] [endPtr 1] zero (memory (endPtrBytes 1)) =
        false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_promises_hidden`: a trait object can hide a function
pointer. -/
theorem refute_end_run_hidden_fn_ptr :
    let vtable (ty : MirTy) : VTableDesc :=
      { traitId := 0, concreteTy := ty, size := 8, alignLog2 := 3
        methods := [] }
    let ends (ty : MirTy) :=
      keepsPromises [endMut (.dynTrait 0)] [.dynPtr ⟨some 1, 0, .isize⟩ 0]
        [fnMemory 1 true] [fnMemory 1 false] .unit .unit [vtable ty]
    ends (.int .i64 false) = true ∧ ends fnTy = false :=
  ⟨rfl, rfl⟩

/-- Guards `end_run_promises_unknown` and `end_run_promises_unknown_start`: the
model does not look into a value of a recursive type, here behind
`n: &mut Node` with `struct Node { f: fn(), next: Option<Box<Node>> }`. Whatever
it was at the start, the run may have changed it. -/
theorem refute_end_run_unknown_fn_ptr :
    let node (first : MirTy) : MirTy := .recAdt 4 (.struct_
      { id := 4, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
      [first, .option (.box (.recSelf 4))])
    let ends (first : MirTy) :=
      let memory := [{ endSlot 1 0 1 with bytes :=
        (endSlot 1 0 1).bytes ++ List.replicate 8 (.init 0 none) }]
      keepsPromises [endMut (node first)] [endPtr 1] memory memory
    ends (.int .i64 false) = true ∧ ends fnTy = false :=
  ⟨rfl, rfl⟩

/-- Guard `end_run_promises_invalid`: the entry domain has cells whose value is
not even valid, here a null function pointer. No safe caller has one, and the
end asks nothing of its run. -/
theorem refute_end_run_invalid_fn_ptr :
    let memory := [endMemory 1 [0, 0, 0, 0, 0, 0, 0, 0]]
    keepsPromises [endShared (.unsafeCell fnTy)] [endPtr 1] memory memory =
      true :=
  rfl

/-- Guards `end_run_promises_str` and `end_run_str_utf8`: a run may not write
the byte 0xFF into `s: &mut str`, nor return a `&str` with it. If `s` had it at
the start, the end asks nothing. -/
theorem refute_end_run_str :
    let s : Val := .slicePtr ⟨some 1, 0, .isize⟩ 1
    let writes (before after : UInt8) :=
      keepsPromises [endMut .str] [s] [endMemory 1 [before]]
        [endMemory 1 [after]]
    let returns (byte : UInt8) :=
      let memory := [endMemory 1 [byte]]
      keepsPromises [endShared (.slice endByte)] [s] memory memory
        (endShared .str) s
    writes 65 66 = true ∧ writes 65 0xff = false ∧ writes 0xff 0xff = true ∧
      returns 65 = true ∧ returns 0xff = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end GuardMutation

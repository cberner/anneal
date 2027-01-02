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
# Negative Refutations for the Heap Handles of a Run

A Tree Borrows run with raw pointers can change the words of a caller's `Vec`.
Each theorem refuses such a run and accepts a similar one that is sound.
-/

namespace GuardMutation

open Trusted.MirAst Trusted.MirSemantics

private def vecTy : MirTy := .vec endByte

/-- Allocation `aid` with a `Vec` that has the buffer `buf`. -/
private noncomputable def vecSlot (aid buf : AllocId) (cap : UInt64 := 4)
    (len : UInt64 := 2) : Allocation :=
  { allocId := aid, alignLog2 := 3, mutability := .mut
    bytes := encodeVecHandleV2 .little ⟨some buf, 0, .isize⟩ cap len }

/-- Four bytes in each of these allocations. -/
private def buffers (aids : List AllocId) : List Allocation :=
  aids.map fun aid => endMemory aid [7, 7, 7, 7]

/-- A `Vec` by value. -/
private def vecOf (buf : AllocId) : Val := .vec ⟨some buf, 0, .isize⟩ 4 2

/-- The end of a run with raw pointers that had the arguments `args`. The
pointer in the `Vec` of allocation `aid` has the tag `tag` if `(aid, tag)` is in
`tags`. That of a buffer is its number, so another tag belongs to a derived
pointer. -/
private noncomputable def handleState (args : List (MirTy × Val))
    (before after : List Allocation) (tags : List (AllocId × Nat)) : StateTb :=
  let st := endState (args.map (·.1)) (args.map (·.2)) before after
  { st with
    memTags := tags.map fun x => ⟨x.1, 8, x.2⟩
    run := { st.run with rawPtrsUsed := true } }

/-! ## Owners next to raw pointers -/

/-- Guards `closed_owner_box`, `closed_owner_error`, `closed_owner_handle`,
`closed_owner_vec`, `closed_owner_cow`, `closed_owner_string`,
`closed_owner_library`, and `closed_owner_drain`: a body with raw pointers may
have a `Vec` of plain data, also in a struct of the program or behind an
iterator over a slice, and no other owner, also not behind a pointer or in
another type. The last four of these are a `String`, a `VecDeque`, a
`vec::IntoIter`, and a `vec::Drain`. -/
theorem refute_closed_owner :
    let slot : StructLayout := ⟨1, 24, 3, [0]⟩
    let cow : MirTy := .adtEnum ⟨2, 24, 3, .isize, true, [0, 1], 0, .i64, false,
        0, 0, .direct⟩
      [.struct_ slot [.ref .shared (.slice endByte)], .struct_ slot [vecTy]]
    let word : MirTy := .int .isize false
    let entry : MirTy := .union_ ⟨4, 32, 3, [0, 0]⟩ [.unit, .array word 4]
    [vecTy, .ref .mut vecTy, .struct_ slot [vecTy], .slice endByte,
        .struct_ ⟨17179869189, 32, 3, [0, 24]⟩ [vecTy, word],
        .struct_ ⟨4294967303, 16, 3, [0]⟩ [.ref .shared (.slice vecTy)]].any
        tyHasBoxTb = false ∧
      [.box endByte, .opaqueBoxedError, .opaqueHandle ⟨3, 8, 3, []⟩,
          .vec (.ref .shared (.slice endByte)), .vec cow, cow,
          .struct_ ⟨8589934592, 24, 3, [0]⟩ [vecTy],
          .struct_ ⟨8589934594, 32, 3, [0, 24]⟩ [.vec entry, word],
          .struct_ ⟨4294967301, 32, 3, [0, 24]⟩ [.vec (.range word), word],
          .struct_ ⟨4294967302, 40, 3, [0, 8, 16, 24]⟩
            [.ref .mut vecTy, word, word, word]].all
        (fun owner => tyHasBoxTb owner && tyHasBoxTb (.ref .mut owner) &&
          tyHasBoxTb (.option owner)) = true :=
  ⟨rfl, rfl⟩

/-- Guards `handles_closed_owner` and `handles_closed_arc`: no raw pointer may
be next to a `Box`. The pointer in a byte `Arc` may not be next to a `Vec` of
plain data either, but other raw pointers may. -/
theorem refute_handles_closed :
    let arc : MirTy := .struct_
      { id := 8589934593, size := 16, alignLog2 := 3, fieldOffsets := [0] }
      [.rawPtr .shared (.slice endByte)]
    let body (ty : MirTy) : Body :=
      { locals := [ty], argumentCount := 0, identity := "guard::closed"
        basicBlocks := [] }
    let closed (owner user : MirTy) := handlesClosedTb (body owner) (body user)
    closed (.box endByte) (.rawPtr .mut endByte) = true ∧
      closed vecTy arc = true ∧ closed vecTy (.rawPtr .mut endByte) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `handle_slice_ptr_length_only`: a body may have a raw pointer to a
slice of `Vec`s only to read the length for a bounds check. Another raw pointer
may be next to that one. -/
theorem refute_handle_slice_ptr_length_only :
    let slice : MirTy := .slice vecTy
    let body (last : Rvalue) : Body :=
      { locals := [.unit, .ref .mut slice, .rawPtr .mut endByte,
          .rawPtr .shared slice, .int .isize false]
        argumentCount := 2, identity := "guard::handle_slice"
        basicBlocks := [{
          statements := [.assign ⟨3, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩),
            .assign ⟨4, []⟩ last]
          terminator := .return_ }] }
    bodyMixesHeapHandleAndRawPtrTb
        (body (.unaryOp .ptrMetadata (.copy ⟨3, []⟩))) = false ∧
      bodyMixesHeapHandleAndRawPtrTb (body (.use (.copy ⟨3, []⟩))) = true :=
  ⟨rfl, rfl⟩

/-! ## The buffers of the caller -/

private def twoVecs : List (MirTy × Val) :=
  [(endMut vecTy, endPtr 1), (endMut vecTy, endPtr 2)]

/-- The buffers of the caller after a run that got `twoVecs`, which had the
buffers 3 and 4, and left it `a` and `b`. Allocation 5 is a buffer that the
caller already had, and allocation 6 one that the run allocated. -/
private noncomputable def buffersAfter (a b : Allocation) :
    Option (List AllocId) :=
  let before := [vecSlot 1 3, vecSlot 2 4] ++ buffers [3, 4, 5]
  let after := [a, b] ++ buffers [3, 4, 5, 6]
  tbOwnedBuffers (handleState twoVecs before after []) ⟨after⟩
    (twoVecs.map (·.1)) (twoVecs.map (·.2))

/-- Guard `handle_run_valid`: the length may not exceed the capacity, and the
capacity must be that of the buffer. -/
theorem refute_handle_run_valid :
    buffersAfter (vecSlot 1 3) (vecSlot 2 4) = some [3, 4] ∧
      buffersAfter (vecSlot 1 3 4 5) (vecSlot 2 4) = none ∧
      buffersAfter (vecSlot 1 3 8 2) (vecSlot 2 4) = none :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `handle_run_apart`: a run may swap two buffers, but not give one to
two vectors. -/
theorem refute_handle_run_apart :
    buffersAfter (vecSlot 1 4) (vecSlot 2 3) = some [4, 3] ∧
      buffersAfter (vecSlot 1 3) (vecSlot 2 3) = none :=
  ⟨rfl, rfl⟩

/-- Guards `handle_run_new` and `handle_run_owned`: a run may store a buffer
that it allocated, but not memory of the caller that no argument owned. -/
theorem refute_handle_run_owned :
    buffersAfter (vecSlot 1 6) (vecSlot 2 4) = some [6, 4] ∧
      buffersAfter (vecSlot 1 5) (vecSlot 2 4) = none :=
  ⟨rfl, rfl⟩

/-- Guard `handle_run_self`: a `Vec<u64>` may not be stored in its own buffer.
Allocation 2 is another one with the right size. -/
theorem refute_handle_run_self :
    let buffersOf (buf : AllocId) :=
      let ty := endMut (.vec (.int .i64 false))
      let memory := [vecSlot 1 buf 3 0, vecSlot 2 2 3 0]
      tbOwnedBuffers (handleState [(ty, endPtr 1)] memory memory []) ⟨memory⟩
        [ty] [endPtr 1]
    buffersOf 2 = some [2] ∧ buffersOf 1 = none :=
  ⟨rfl, rfl⟩

/-- The end of a run that got `v: &mut Vec<T>`. The `Vec` has the capacity `cap`
and a pointer to allocation 3. -/
private noncomputable def withRoom (elem : MirTy) (cap : UInt64) : StateTb :=
  let memory := [vecSlot 1 3 cap 0, endMemory 3 [7, 7]]
  handleState [(endMut (.vec elem), endPtr 1)] memory memory [(1, 3)]

/-- Guards `handle_run_empty`, `handle_run_empty_size`, and
`handle_run_empty_kept`: a run may read a byte of a buffer through the pointer
in the `Vec`, which has the tag 11 here. But if there is no buffer, that byte
belongs to something else. -/
theorem refute_handle_run_empty :
    let kept (elem : MirTy) (cap : UInt64) (reads : Bool) :=
      let st := tbTrackPointers (withRoom elem cap)
      match if reads then tbAccessMem st (some 3) (some 11) 0 1 .read
        else .ok st with
      | .ok st => tbPointersKept [] st
      | .error _ => false
    kept endByte 2 true = true ∧ kept endByte 0 true = false ∧
      kept endByte 0 false = true ∧ kept .unit 2 true = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guard `handle_run_empty_unknown`: that is also so if this model does not
know the size of the elements. And if the pointer has the root tag, nothing
shows what the run used it for. -/
theorem refute_handle_run_empty_unknown :
    vecIsEmptyTb .unsupported 1 = true ∧
      tbPointersKept [] (withRoom endByte 2) = true ∧
      tbPointersKept [] (withRoom endByte 0) = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## The handles that the caller has -/

/-- Whether the caller can use its vectors after a run with the argument `arg`
that did not change them and returned `ret`. Allocations 1 and 2 have a `Vec`
with the buffers 3 and 4, and the tags of the pointers in them are `tag` and 4.
Allocation 5 is a third buffer. -/
private noncomputable def usable (arg : MirTy × Val) (tag : Nat := 3)
    (ret : Option (MirTy × Val × TbTagVal) := none) : Bool :=
  let memory := [vecSlot 1 3, vecSlot 2 4] ++ buffers [3, 4, 5]
  tbHandlesUsable [] (handleState [arg] memory memory [(1, tag), (2, 4)]) ret
    ⟨memory⟩

private def vec1 : MirTy × Val := (endMut vecTy, endPtr 1)

/-- Guards `handle_run_args` and `handle_run_tag`: the pointer to a buffer must
have the root tag, or safe code can lose it. -/
theorem refute_handle_run_tag :
    usable vec1 = true ∧ usable vec1 (tag := 9) = false :=
  ⟨rfl, rfl⟩

/-- Guard `handle_run_missing_tag`: a pointer without a tag permits nothing. -/
theorem refute_handle_run_missing_tag :
    let memory := vecSlot 1 3 :: buffers [3]
    tbHandlesUsable [] (handleState [vec1] memory memory []) none ⟨memory⟩ =
      false :=
  rfl

/-- Guard `handle_run_missing_root`: a buffer without a root tag cannot have the
pointer that it started with. -/
theorem refute_handle_run_missing_root :
    let ends (roots : List (AllocId × Nat)) :=
      let memory := vecSlot 1 3 :: buffers [3]
      tbHandlesUsable [] { handleState [vec1] memory memory [(1, 3)] with
        allocRootTags := roots } none ⟨memory⟩
    ends [(1, 1), (3, 3)] = true ∧ ends [(1, 1)] = false :=
  ⟨rfl, rfl⟩

/-- Guards `handle_run_returned`, `handle_run_returned_tag`, and
`handle_run_unreached`: the same holds for a `Vec` that the run returns, whose
buffer no `Vec` behind an argument may have. -/
theorem refute_handle_run_returned :
    let returns (arg : MirTy × Val) (buf : AllocId) (tag : Nat) :=
      usable arg (ret := some (vecTy, vecOf buf, .ptrTag (some tag)))
    returns (vecTy, vecOf 5) 5 5 = true ∧ returns (vecTy, vecOf 5) 5 9 = false ∧
      returns vec1 3 3 = false :=
  ⟨rfl, rfl, rfl⟩

/-- Whether the caller can use its `Vec` in allocation 1 after a run whose
pointers got tags of their own. The caller also has a `&&u8` into the buffer.
The pointer in the `Vec` had the tag 7, and the other one the tag 8. Now the one
in the `Vec` has the tag `tag`. -/
private noncomputable def tracked (tag : Nat) : Bool :=
  let memory := [vecSlot 1 3, endSlot 2 3] ++ buffers [3]
  let st := handleState [vec1, (endShared (endShared endByte), endPtr 2)] memory
    memory [(1, tag)]
  tbHandlesUsable [] { st with
    run := { st.run with
      memTags := [⟨1, 8, 7⟩, ⟨2, 0, 8⟩], tracked := [(3, 7), (3, 8)] } } none
    ⟨memory⟩

/-- Guards `handle_run_owner` and `handle_run_owner_other`: the pointer in a
`Vec` can have the tag that it got at the start of the run, but not the one of
another pointer into the buffer. -/
theorem refute_handle_run_owner :
    tracked 7 = true ∧ tracked 3 = true ∧ tracked 8 = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `handle_run_owner_returned`: that is so for a `Vec` that moves through
the run, too. -/
theorem refute_handle_run_owner_returned :
    let returns (tag : Nat) :=
      let memory := buffers [3]
      let st := handleState [(vecTy, vecOf 3)] memory memory []
      tbHandlesUsable [] { st with
        run := { st.run with
          argTags := [.ptrTag (some 7)], tracked := [(3, 7)] } }
        (some (vecTy, vecOf 3, .ptrTag (some tag))) ⟨memory⟩
    returns 7 = true ∧ returns 3 = true ∧ returns 8 = false :=
  ⟨rfl, rfl, rfl⟩

/-- Whether the caller can use its `Vec` after a run that only changed the
capacity in it, from `before` to `now`. The pointer in it leads to two bytes and
got a tag of its own at the start of the run. -/
private noncomputable def resized (before now : UInt64) : Bool :=
  let memory (cap : UInt64) := [vecSlot 1 3 cap 0, endMemory 3 [7, 7]]
  tbHandlesUsable [] (tbTrackPointers (handleState
    [(endMut (.vec endByte), endPtr 1)] (memory before) (memory now) [(1, 3)]))
      none ⟨memory now⟩

/-- Guards `handle_run_taken`, `handle_run_taken_own`, and
`handle_run_taken_empty`: if a `Vec` had no buffer, the two bytes behind its
pointer belong to something else, so the run may not make them its buffer. -/
theorem refute_handle_run_taken :
    resized 2 2 = true ∧ resized 0 2 = false ∧ resized 0 0 = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `handle_run_taken_untracked`: if the run gave no pointer a tag of its
own, a `Vec` without a buffer can have the tag of one that has the buffer. That
is no reason to refuse the handles, but `tbPointersKept` refuses the run. -/
theorem refute_handle_run_taken_untracked :
    let memory := [vecSlot 1 3, vecSlot 2 3 0 0] ++ buffers [3]
    let args := [(endShared vecTy, endPtr 1), (endShared vecTy, endPtr 2)]
    let st := handleState args memory memory [(1, 3), (2, 3)]
    tbHandlesUsable [] st none ⟨memory⟩ = true ∧
      tbPointersKept [] st = false :=
  ⟨rfl, rfl⟩

/-- Whether the caller can go on after a run that got `v: &mut Vec<u8>` and
`out: &mut &[u8; n]`, and stored the pointer in the `Vec` in `*out`. The `Vec`
has no buffer, and its pointer leads to two bytes and got the tag 13 at the
start of the run. -/
private noncomputable def takenRef (n : Nat) : Bool :=
  let memory := [vecSlot 1 3 0 0, endSlot 2 3, endMemory 3 [7, 7]]
  let args := [(endMut vecTy, endPtr 1),
    (endMut (endShared (.array endByte n)), endPtr 2)]
  let slots : List MemPtrTag := [⟨1, 8, 3⟩, ⟨2, 0, 3⟩]
  let st := handleState args memory memory []
  let st := tbTrackPointers { st with run := { st.run with memTags := slots } }
  tbCallerSafe [] { st with memTags := [⟨1, 8, 13⟩, ⟨2, 0, 13⟩] } none ⟨memory⟩

/-- Guard `handle_run_taken_ref`: a reference may have that pointer if it leads
to no bytes. Another one is refused by `tbPlaceHad`. -/
theorem refute_handle_run_taken_ref :
    takenRef 0 = true ∧ takenRef 1 = false :=
  ⟨rfl, rfl⟩

/-- Guards `handle_run_found`, `handle_run_found_raw_ptr`,
`handle_run_found_ref`, and `handle_run_found_slice`: `ownedRootsV2` does not
follow a raw pointer to a `Vec`, a reference behind another one, or one in a
slice, so nothing is known about that `Vec`. One next to a reference in a
returned tuple is refused too. -/
theorem refute_handle_run_found :
    let pair : MirTy := .tuple [vecTy, endShared endByte]
    usable (.rawPtr .mut vecTy, endPtr 1) = false ∧
      usable (endMut (endMut vecTy), endPtr 1) = false ∧
      usable (endMut (.slice (endMut vecTy)),
        .slicePtr ⟨some 1, 0, .isize⟩ 3) = false ∧
      usable (.unit, .unit) (ret := some (pair, .tuple [vecOf 5, endPtr 3],
        .seq [.ptrTag (some 5), .ptrTag (some 3)])) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `handle_run_returned_ref` and `handle_run_returned_ref_gate`: a run
got `a: &mut Vec<u8>` and `v: Vec<Vec<u8>>`, and kept `v` alive. It may return
`a`, but no reference to the element of `v`, because nothing has checked that
this one does not have the buffer of `a`. A run without raw pointers may return
it. -/
theorem refute_handle_run_returned_ref :
    let vecs : MirTy := .vec vecTy
    let memory := [vecSlot 1 3, vecSlot 2 3] ++ buffers [3]
    let st := handleState [vec1, (vecs, .vec ⟨some 2, 0, .isize⟩ 1 1)] memory
      memory [(1, 3), (2, 3)]
    let returns (aid : AllocId) (ty : MirTy) (raw : Bool := true) :=
      tbPlacesKept [] { st with run := { st.run with rawPtrsUsed := raw } }
        (some (endMut ty, endPtr aid, .ptrTag (some aid))) ⟨memory⟩
    returns 1 vecTy = true ∧ returns 2 vecTy = false ∧
      returns 1 (.int .isize false) = false ∧
      returns 2 vecTy (raw := false) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Guards `handle_run_within_from` and `handle_run_within_to`: that argument
must lead to all bytes of the `Vec`. -/
theorem refute_handle_run_within :
    let place (off size : Nat) : TbPlace :=
      { path := {}, span := some (1, off, size), ty := vecTy }
    tbPlaceWithin (place 8 24) (place 0 32) = true ∧
      tbPlaceWithin (place 0 24) (place 8 24) = false ∧
      tbPlaceWithin (place 8 24) (place 0 24) = false :=
  ⟨rfl, rfl, rfl⟩

/-- Guards `handle_run_end` and `handle_run_gate`: `tbCallerSafe` asks for
vectors that the caller can use. Here only the tag in the `Vec` is wrong. It
does not ask for them if the run used no raw pointers. -/
theorem refute_handle_run_end :
    let ends (stored : Nat) (raw : Bool) :=
      let memory := vecSlot 1 3 :: buffers [3]
      let st := handleState [vec1] memory memory [(1, stored)]
      tbCallerSafe [] { st with
        run := { st.run with rawPtrsUsed := raw } } none ⟨memory⟩
    ends 3 true = true ∧ ends 9 true = false ∧ ends 9 false = true :=
  ⟨rfl, rfl, rfl⟩

/-- Guard `handle_run_cells`: a run with raw pointers may not end if its first
body has a `Vec` with an `UnsafeCell` inside or around it. That holds also for
arguments that exclude each other, because the model does not know which ones
do. A run without raw pointers may end. -/
theorem refute_handle_run_cells :
    let memory := vecSlot 1 3 :: buffers [3]
    let ends (args : List (MirTy × Val)) (cells raw : Bool) :=
      let st := handleState args memory memory [(1, 3)]
      tbCallerSafe [] { st with
        run := { st.run with
          tmeta := { cellVecs := cells }, rawPtrsUsed := raw } } none ⟨memory⟩
    let clash := [vec1, (endMut endByte, endPtr 3)]
    ends [vec1] false true = true ∧ ends [vec1] true true = false ∧
      ends [vec1] true false = true ∧ ends clash false true = true ∧
      ends clash true true = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Bodies with raw pointers -/

/-- Guards `handle_run_enter` and `handle_run_enter_keeps`: a run records that
it has entered a body with raw pointers, and keeps that when it enters another
one that can break references without them. -/
theorem refute_handle_run_enter :
    let enter (locals : List MirTy) (st : StateTb) : StateTb :=
      tbEnterBody
        { locals := .unit :: endShared endByte :: locals, argumentCount := 0
          identity := "guard::enter"
          basicBlocks := [{
            statements := [.assign ⟨1, []⟩
              (.cast .transmute (.copy ⟨1, []⟩) (endShared endByte))]
            terminator := .return_ }] } st
    let first := { endState [] [] [] [] with run := {} }
    let raw := enter [.rawPtr .mut endByte] first
    (enter [] first).run.rawPtrsUsed = false ∧ raw.run.rawPtrsUsed = true ∧
      (enter [] raw).run.rawPtrsUsed = true :=
  ⟨rfl, rfl, rfl⟩

end GuardMutation

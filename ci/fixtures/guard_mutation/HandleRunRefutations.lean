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

A Tree Borrows run with raw pointers can change the words of a caller's `Vec`,
or write to a buffer that it only got through a shared reference. Each theorem
refuses such a run and accepts a similar one that is sound.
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

/-- Guards `closed_owner_box`, `closed_owner_opaque`, `closed_owner_vec`, and
`closed_owner_text`: a body with raw pointers may have a `Vec` of plain data,
and no other owner, also not behind a pointer or in another type. -/
theorem refute_closed_owner :
    let slot : StructLayout := ⟨1, 24, 3, [0]⟩
    let cow : MirTy := .adtEnum ⟨2, 24, 3, .isize, true, [0, 1], 0, .i64, false,
        0, 0, .direct⟩
      [.struct_ slot [.ref .shared (.slice endByte)], .struct_ slot [vecTy]]
    [vecTy, .ref .mut vecTy, .struct_ slot [vecTy], .slice endByte].any
        tyHasBoxTb = false ∧
      [.box endByte, .opaqueBoxedError, .opaqueHandle ⟨3, 8, 3, []⟩,
          .vec (.ref .shared (.slice endByte)), .vec cow, cow,
          .struct_ ⟨8589934592, 24, 3, [0]⟩ [vecTy]].all
        (fun owner => tyHasBoxTb owner && tyHasBoxTb (.ref .mut owner) &&
          tyHasBoxTb (.option owner)) = true :=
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

/-! ## The handles that the caller has -/

/-- Whether the caller can use its vectors after a run with the argument `arg`
that did not change them and returned `ret`. Allocations 1 and 2 have a `Vec`
with the buffers 3 and 4, and the tags of the pointers in them are `tag` and 4.
Allocation 5 is a third buffer. -/
private noncomputable def usable (arg : MirTy × Val) (tag : Nat := 3)
    (ret : Option (MirTy × Val × TbTagVal) := none) : Bool :=
  let memory := [vecSlot 1 3, vecSlot 2 4] ++ buffers [3, 4, 5]
  tbHandlesUsable (handleState [arg] memory memory [(1, tag), (2, 4)]) ret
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
    tbHandlesUsable (handleState [vec1] memory memory []) none ⟨memory⟩ =
      false :=
  rfl

/-- Guard `handle_run_missing_root`: a buffer without a root tag cannot have the
pointer that it started with. -/
theorem refute_handle_run_missing_root :
    let ends (roots : List (AllocId × Nat)) :=
      let memory := vecSlot 1 3 :: buffers [3]
      tbHandlesUsable { handleState [vec1] memory memory [(1, 3)] with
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

/-- Guards `handle_run_end`, `handle_run_end_lent`, and `handle_run_gate`:
`tbCallerSafe` asks for vectors that the caller can use and for references into
the buffers that it lent. Here only the tag in the `Vec` or that of the
reference is wrong. It does not ask for them if the run used no raw pointers. -/
theorem refute_handle_run_end :
    let ends (stored lent : Nat) (raw : Bool) :=
      let memory := vecSlot 1 3 :: buffers [3]
      let st := handleState [vec1] memory memory [(1, stored)]
      tbCallerSafe [] { st with
          run := { st.run with lent := [(3, lent)], rawPtrsUsed := raw } }
        none ⟨memory⟩
    ends 3 3 true = true ∧ ends 9 3 true = false ∧ ends 3 9 true = false ∧
      ends 9 9 false = true :=
  ⟨rfl, rfl, rfl, rfl⟩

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

/-! ## The buffers that the caller lends -/

private def rawBody (locals : List MirTy) : Body :=
  { locals := locals ++ [.rawPtr .mut endByte], argumentCount := 1
    identity := "guard::lend", basicBlocks := [] }

/-- The state when a run enters a body with raw pointers. The caller has a `Vec`
with the buffer 3 in allocation 1, and the argument `arg`. -/
private noncomputable def lend (arg : MirTy × Val) : StateTb :=
  let memory := vecSlot 1 3 :: buffers [3]
  let st := handleState [arg] memory memory [(1, 3)]
  tbEnterBody (rawBody [.unit, arg.1])
    { st with run := { st.run with rawPtrsUsed := false } }

private def sharedVec : MirTy × Val := (endShared vecTy, endPtr 1)

/-- Whether the caller can still use its references into the buffer after a run
that accessed byte 1 of it. -/
private noncomputable def lentAfter (arg : MirTy × Val)
    (kind : MiriAccessKind) : Bool :=
  let st := lend arg
  match miriPerformRangedAccess st.tbState 3 3 1 1 kind
      .visitChildrenOfAccessed with
  | .ok tb => tbLentUsable { st with tbState := tb }
  | .err _ _ => false

/-- Guards `handle_run_lend`, `handle_run_lend_slice`, and
`handle_run_lent_read`: a run may only read a buffer that it got through a
shared reference to a `Vec`. It can also write through a mutable one. -/
theorem refute_handle_run_lent :
    let slice := (endShared (.slice vecTy), .slicePtr ⟨some 1, 0, .isize⟩ 1)
    lentAfter sharedVec .read = true ∧ lentAfter sharedVec .write = false ∧
      lentAfter slice .read = true ∧ lentAfter slice .write = false ∧
      lentAfter vec1 .write = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Guard `handle_run_lent_gone`: only a buffer that the caller had can be
lent. -/
theorem refute_handle_run_lent_gone :
    let ends (aid : AllocId) :=
      let memory := vecSlot 1 3 :: buffers [3]
      let st := handleState [sharedVec] memory memory [(1, 3)]
      tbLentUsable { st with run := { st.run with lent := [(aid, 3)] } }
    ends 3 = true ∧ ends 4 = false :=
  ⟨rfl, rfl⟩

/-- Guard `handle_run_lend_none`: if the buffer has no tag from which the caller
can get a reference, the run may not end. -/
theorem refute_handle_run_lend_none :
    let ends (roots : List (AllocId × Nat)) :=
      let memory := vecSlot 1 3 :: buffers [3]
      tbLentUsable (tbLendBuffer
        { handleState [sharedVec] memory memory [(1, 3)] with
          allocRootTags := roots } 3)
    ends [(3, 3)] = true ∧ ends [] = false :=
  ⟨rfl, rfl⟩

/-- Guards `handle_run_enter` and `handle_run_lend_once`: the caller has its
references from the first body with raw pointers on, and a second one does not
renew them. A body without raw pointers does not count. -/
theorem refute_handle_run_lend_once :
    let st := lend sharedVec
    let other : Body := { rawBody [.unit, sharedVec.1] with
      locals := [.unit, sharedVec.1] }
    let safe := { st with run := { st.run with rawPtrsUsed := false, lent := [] } }
    st.run.rawPtrsUsed = true ∧ st.run.lent = [(3, 10)] ∧
      (tbEnterBody (rawBody [.unit]) st).run.lent = [(3, 10)] ∧
      (tbEnterBody other safe).run.lent = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

end GuardMutation

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Init.NotationExtra
public import Init.Data.List.Basic
public import Trusted.Framework.Instances

public section

/-!
# Canaries for the callers that a Tree Borrows claim covers

`MirProfileV3Tb` leaves out three kinds of callers
(`Trusted.MirSemantics.ClaimEntryTb`): one that keeps another pointer where the
function sees nothing but plain bytes and `Vec`s behind its parameters, one with
a `Vec` that has no buffer and leads to other memory, and one that passes
references which safe code cannot make. For every other function, its claims
cover the callers that are valid in Tree Borrows, by reduction. So a proof about
such a function needs no change.
-/

namespace Anneal.MiriTreeBorrows.EntryDomain

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework

@[expose] def byte : MirTy := .int .i8 false

/-- A function with one parameter that does nothing. -/
@[expose] def function (ty : MirTy) (isUnsafe : Bool := false) : Body :=
  { argumentCount := 1
    isUnsafe := isUnsafe
    identity := "anneal::entry_domain"
    locals := [.unit, ty]
    basicBlocks := [{ statements := [], terminator := .return_ }] }

/-- A caller that passes a reference to allocation 1. Its bytes are those of a
pointer to allocation `to`, or of the number 0. -/
@[expose] def caller (to : Option AllocId) : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[
      { allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := List.replicate 8 (.init 0 to), live := true },
      { allocId := 2, alignLog2 := 0, mutability := .mut
        bytes := [.init 5 none], live := true }]⟩ }

/-- `fn(&[u8; 8])` -/
@[expose] def bytes : Body := function (.ref .shared (.array byte 8))

/-- The array of a safe caller can hold the bytes of a pointer. The claims leave
that caller out, although it is valid. -/
theorem canary_entry_domain_plain_bytes :
    MirProfileV3Tb.entryDom bytes (caller none) ∧
      ValidEntryArgsTb bytes (caller (some 2)) ∧
      ¬ MirProfileV3Tb.entryDom bytes (caller (some 2)) := by
  refine ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_⟩
  intro h
  have h : callerBytesPlainTb [.ref .shared (.array byte 8)]
    (caller (some 2)).args (caller (some 2)).callerMem = true := h.2
  cases h

/-- `fn(&mut Vec<u8>)` -/
@[expose] def vector : Body := function (.ref .mut (.vec byte))

/-- A caller that passes a reference to a vector of eight bytes. They are those
of a pointer to allocation `to`, or of the number 0. -/
@[expose] noncomputable def vecCaller (to : Option AllocId) : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[
      { allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := encodeVecHandleV2 profileV2TargetEndian ⟨some 2, 0, .isize⟩ 8 8
        live := true },
      { allocId := 2, alignLog2 := 0, mutability := .mut
        bytes := List.replicate 8 (.init 0 to), live := true },
      { allocId := 3, alignLog2 := 0, mutability := .mut
        bytes := [.init 5 none], live := true }]⟩ }

/-- The memory of a caller stores the pointer of the vector itself. The claims
cover that caller, but not one that keeps another pointer in the vector. -/
theorem canary_entry_domain_vec :
    MirProfileV3Tb.entryDom vector (vecCaller none) ∧
      ValidEntryArgsTb vector (vecCaller (some 3)) ∧
      ¬ MirProfileV3Tb.entryDom vector (vecCaller (some 3)) := by
  refine ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_⟩
  intro h
  have h : callerBytesPlainTb [.ref .mut (.vec byte)] (vecCaller (some 3)).args
    (vecCaller (some 3)).callerMem = true := h.2.1
  cases h

/-- A caller that passes a reference to a vector without capacity. Its pointer
leads to allocation `to`, which is not a buffer, or nowhere. -/
@[expose] noncomputable def emptyVecCaller (to : Option AllocId) : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[
      { allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := encodeVecHandleV2 profileV2TargetEndian ⟨to, 1, .isize⟩ 0 0
        live := true },
      { allocId := 2, alignLog2 := 0, mutability := .mut
        bytes := [.init 5 none, .init 6 none], live := true }]⟩ }

/-- The pointer of a vector without capacity can lead into memory that belongs
to something else, here to the byte 6. The claims leave such a caller out,
because the one with the same address and no provenance stands for it. A
function that uses the pointer has undefined behavior there. -/
theorem canary_entry_domain_empty_vec :
    MirProfileV3Tb.entryDom vector (emptyVecCaller none) ∧
      ValidEntryArgsTb vector (emptyVecCaller (some 2)) ∧
      ¬ MirProfileV3Tb.entryDom vector (emptyVecCaller (some 2)) := by
  refine ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_⟩
  intro h
  have h : emptyVecsPlainTb [.ref .mut (.vec byte)]
    (emptyVecCaller (some 2)).args (emptyVecCaller (some 2)).callerMem =
      true := h.2.2
  cases h

/-- `fn(&mut Option<Vec<u8>>)` -/
@[expose] def optionalVector : Body :=
  function (.ref .mut (.option (.vec byte)))

/-- This is so wherever a type can hold the vector, here for `Some` of it. The
bytes are the same. -/
theorem canary_entry_domain_nested_empty_vec :
    MirProfileV3Tb.entryDom optionalVector (emptyVecCaller none) ∧
      ValidEntryArgsTb optionalVector (emptyVecCaller (some 2)) ∧
      ¬ MirProfileV3Tb.entryDom optionalVector (emptyVecCaller (some 2)) := by
  refine ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_⟩
  intro h
  have h : emptyVecsPlainTb [.ref .mut (.option (.vec byte))]
    (emptyVecCaller (some 2)).args (emptyVecCaller (some 2)).callerMem =
      true := h.2
  cases h

/-- `fn(&mut &mut u64)` -/
@[expose] def nested (isUnsafe : Bool := false) : Body :=
  function (.ref .mut (.ref .mut (.int .i64 false))) isUnsafe

/-- A caller that passes a reference to allocation 1, which holds a reference to
allocation `to`. -/
@[expose] noncomputable def nestedCaller (to : AllocId) : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[
      { allocId := 1, alignLog2 := 3, mutability := .mut
        bytes := List.replicate 8 (.init 0 (some to))
        live := true },
      { allocId := 2, alignLog2 := 3, mutability := .mut
        bytes := .init 5 none :: List.replicate 7 (.init 0 none)
        live := true }]⟩ }

/-- The stored reference can lead to its own bytes. A write through it would
then change the reference. No safe caller has that, so the claims leave such a
caller out, although it is valid. The claims about an unsafe function with the
same type cover it. -/
theorem canary_entry_domain_nested_ref :
    MirProfileV3Tb.entryDom nested (nestedCaller 2) ∧
      ValidEntryArgsTb nested (nestedCaller 1) ∧
      ¬ MirProfileV3Tb.entryDom nested (nestedCaller 1) ∧
      MirProfileV3Tb.entryDom (nested true) (nestedCaller 1) := by
  refine ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_,
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩⟩
  intro h
  have h : safeRefsTb nested (nestedCaller 1) = true := h.2
  cases h

/-- `fn(&Cell<bool>)`, where the type of the parameter is a struct with one
field and all of its bytes are in an `UnsafeCell`. Without `hasCell`, some
values of the type have none, as in an enum. -/
@[expose] def cell (hasCell : Bool := true) : Body :=
  { function (.ref .shared (.struct_
      { id := 1, size := 1, alignLog2 := 0, fieldOffsets := [0] } [.bool])) with
    tbMeta :=
      { localFacts := [(1, { isFreeze := false
                             freezeSpans := [⟨0, 1, false⟩]
                             hasCell := hasCell })]
        pointeeSizes := [(1, 1)] } }

/-- A caller that passes a reference to the byte `value`. -/
@[expose] def cellCaller (value : UInt8) (mutability : Mutability := .mut) :
    Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[
      { allocId := 1, alignLog2 := 0, mutability := mutability
        bytes := [.init value none], live := true }]⟩ }

/-- A valid caller can have any bytes in an `UnsafeCell`, and also a constant.
Safe code reads the cell and writes to it. So the claims cover only the callers
with a valid value there, in memory that can be written. If some values have no
cell, such a value can be a constant. -/
theorem canary_entry_domain_cell :
    MirProfileV3Tb.entryDom cell (cellCaller 1) ∧
      ValidEntryArgsTb cell (cellCaller 3) ∧
      ¬ MirProfileV3Tb.entryDom cell (cellCaller 3) ∧
      ValidEntryArgsTb cell (cellCaller 1 .shared) ∧
      ¬ MirProfileV3Tb.entryDom cell (cellCaller 1 .shared) ∧
      MirProfileV3Tb.entryDom (cell false) (cellCaller 1 .shared) := by
  refine ⟨⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩, rfl⟩,
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_,
    ⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, ?_,
    ⟨⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩, rfl⟩⟩
  · intro h
    have h : safeRefsTb cell (cellCaller 3) = true := h.2
    cases h
  · intro h
    have h : safeRefsTb cell (cellCaller 1 .shared) = true := h.2
    cases h

/-- Without the conditions, the claims about a function cover every valid
caller. -/
theorem canary_entry_domain_default {body : Body}
    (hbytes : asksPlainBytesTb body = false)
    (hvecs : asksPlainVecsTb body = false)
    (hrefs : asksSafeRefsTb body = false) (q : Query) :
    MirProfileV3Tb.entryDom body q = ValidEntryArgsTb body q := by
  change ClaimEntryTb body q = _
  unfold ClaimEntryTb PlainEntryTb
  dsimp only
  rw [hbytes, hvecs, hrefs]

/-- This is so for a function that gets no memory of its caller, for one that
sees a raw pointer there, and for an unsafe one. -/
theorem canary_entry_domain_unchanged (q : Query) :
    MirProfileV3Tb.entryDom (function byte) q =
        ValidEntryArgsTb (function byte) q ∧
      MirProfileV3Tb.entryDom (function (.ref .mut (.rawPtr .shared byte))) q =
        ValidEntryArgsTb (function (.ref .mut (.rawPtr .shared byte))) q ∧
      MirProfileV3Tb.entryDom (function (.ref .shared (.array byte 8)) true) q =
        ValidEntryArgsTb (function (.ref .shared (.array byte 8)) true) q ∧
      MirProfileV3Tb.entryDom (nested true) q =
        ValidEntryArgsTb (nested true) q :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A call that uses the contract of an external function covers every caller
that is valid (`runQueryTb`), while `StubRealizable` asks only about those that
the claims cover. For each signature that such a call accepts, these are the
same. -/
theorem canary_entry_domain_external_function {p : Program} {b : Body}
    (h : readOnlyQueryTb p b = true) (q : Query) :
    MirProfileV3Tb.entryDom b q = ValidEntryArgsTb b q := by
  have hexternal (hb : b.isExternal = false) :
      StubBodyStaticAdmittedTb p b = false := by
    unfold StubBodyStaticAdmittedTb
    simp only [hb, Bool.and_false, Bool.false_and]
  have hasks : asksPlainBytesTb b = false ∧ asksPlainVecsTb b = false ∧
    asksSafeRefsTb b = false := ?_
  · exact canary_entry_domain_default hasks.1 hasks.2.1 hasks.2.2 q
  let ⟨argumentCount, locals, _, isUnsafe, _, _, isExternal, _, _, _⟩ := b
  unfold readOnlyQueryTb at h
  unfold asksPlainBytesTb asksPlainVecsTb asksSafeRefsTb
  dsimp only at h
  dsimp only
  cases locals with
  | nil => cases h
  | cons result rest =>
    cases result with
    | int width signed =>
      cases rest with
      | nil => cases width <;> cases signed <;> cases h
      | cons param rest =>
        cases param with
        | ref mutability pointee =>
          cases pointee with
          | opaqueHandle layout =>
            cases rest with
            | nil =>
              cases argumentCount with
              | zero =>
                cases isUnsafe <;> cases mutability <;> cases isExternal <;>
                  first
                  | exact ⟨rfl, rfl, rfl⟩
                  | (cases width <;> cases signed <;> cases h)
                  | (rw [hexternal rfl] at h
                     simp only [Bool.and_false] at h
                     cases width <;> cases signed <;> cases h)
              | succ n =>
                cases n <;> cases isUnsafe <;> cases mutability <;>
                  cases isExternal <;>
                  first
                  | exact ⟨rfl, rfl, rfl⟩
                  | (cases width <;> cases signed <;> cases h)
                  | (rw [hexternal rfl] at h
                     simp only [Bool.and_false] at h
                     cases width <;> cases signed <;> cases h)
            | cons _ _ =>
              cases width <;> cases signed <;> cases mutability <;> cases h
          | _ => cases width <;> cases signed <;> cases mutability <;> cases h
        | _ => cases width <;> cases signed <;> cases h
    | _ => cases h

end Anneal.MiriTreeBorrows.EntryDomain

end

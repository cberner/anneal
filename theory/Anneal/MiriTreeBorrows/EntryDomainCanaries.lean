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

`MirProfileV3Tb` leaves out a caller only if the function sees nothing but plain
bytes behind its parameters and the caller keeps a pointer there
(`Trusted.MirSemantics.ClaimEntryTb`). For every other function, its claims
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
  have h : callerBytesPlainTb (caller (some 2)).callerMem = true := h.2
  cases h

/-- Without the condition, the claims about a function cover every valid caller.
-/
theorem canary_entry_domain_default {body : Body}
    (h : asksPlainBytesTb body = false) (q : Query) :
    MirProfileV3Tb.entryDom body q = ValidEntryArgsTb body q := by
  change ClaimEntryTb body q = _
  unfold ClaimEntryTb
  rw [h]

/-- This is so for a function that gets no memory of its caller, for one that
sees a pointer there, and for an unsafe one. -/
theorem canary_entry_domain_unchanged (q : Query) :
    MirProfileV3Tb.entryDom (function byte) q =
        ValidEntryArgsTb (function byte) q ∧
      MirProfileV3Tb.entryDom (function (.ref .mut (.ref .shared byte))) q =
        ValidEntryArgsTb (function (.ref .mut (.ref .shared byte))) q ∧
      MirProfileV3Tb.entryDom (function (.ref .shared (.array byte 8)) true) q =
        ValidEntryArgsTb (function (.ref .shared (.array byte 8)) true) q :=
  ⟨rfl, rfl, rfl⟩

/-- A call that uses the contract of an external function covers every caller
that is valid (`runQueryTb`), while `StubRealizable` asks only about those that
the claims cover. For each signature that such a call accepts, these are the
same. -/
theorem canary_entry_domain_external_function {p : Program} {b : Body}
    (h : readOnlyQueryTb p b = true) (q : Query) :
    MirProfileV3Tb.entryDom b q = ValidEntryArgsTb b q := by
  refine canary_entry_domain_default ?_ q
  let ⟨argumentCount, locals, _, isUnsafe, _, _, _, _, _, _⟩ := b
  unfold readOnlyQueryTb at h
  unfold asksPlainBytesTb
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
              cases argumentCount <;> cases isUnsafe <;> cases mutability <;>
                first
                | rfl
                | (cases width <;> cases signed <;> cases h)
            | cons _ _ =>
              cases width <;> cases signed <;> cases mutability <;> cases h
          | _ => cases width <;> cases signed <;> cases mutability <;> cases h
        | _ => cases width <;> cases signed <;> cases h
    | _ => cases h

end Anneal.MiriTreeBorrows.EntryDomain

end

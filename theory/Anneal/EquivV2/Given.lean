-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp.V2Memory.RefValidCore
public import Anneal.AutoV2.EntryArgs
public import Anneal.AutoV2.Memory
public import Anneal.EquivV2.Enter
public import Anneal.EquivV2.Inv

public section

/-!
# The arguments of an execution (`Anneal.EquivV2.Given`)

A valid reference points into an allocation that exists. The arguments of an
execution therefore point into memory that is older than all locals.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.AutoV2

/-- A check that finds no allocation fails. -/
theorem sliceRaw_alloc {m : MemoryState} {b : Bool} {n al : Nat} {p : PtrVal}
    {len : UInt64} {o : Option Allocation} {a : AllocId}
    (h : sliceRefRawCheck m b n al p len = .ok o) (ha : p.allocId = some a) :
    look m a ≠ none := by
  intro hl
  have hl : findAllocation a m.allocations = none := hl
  unfold sliceRefRawCheck at h
  dsimp only at h
  rw [ha] at h
  have h := (ok_check h).2
  dsimp only at h
  rw [hl] at h
  injection h

theorem sliceParts_alloc {m : MemoryState} {b : Bool} {n al : Nat} {p : PtrVal}
    {len : UInt64} {v : Val} {a : AllocId}
    (h : sliceFromRawPartsCheck m b n al p len = .ok v)
    (ha : p.allocId = some a) : look m a ≠ none := by
  unfold sliceFromRawPartsCheck at h
  dsimp only at h
  cases hR : sliceRefRawCheck m b n al p len with
  | error k => rw [hR] at h; injection h
  | ok o => exact sliceRaw_alloc hR ha

/-- A check of a pointer fails if its allocation does not exist. -/
theorem no_alloc {m : MemoryState} {p : PtrVal} {a : AllocId} {c : Bool}
    {e' : FaultKind} {x r : Except FaultKind Unit}
    {f : AllocId → Allocation → Except FaultKind Unit}
    (ha : p.allocId = some a) (hl : findAllocation a m.allocations = none)
    (hx : x ≠ .ok ()) :
    (if c = true then x
      else match p.allocId with
        | none => r
        | some aid =>
          match findAllocation aid m.allocations with
          | none => .error e'
          | some al => f aid al) ≠ .ok () := by
  rw [ha]
  dsimp only
  rw [hl]
  exact either_error hx (fun h => by injection h)

/-- A valid slice points into an allocation that exists. -/
theorem slice_alloc {m : MemoryState} {mu : Mutability} {t : MirTy}
    {p : PtrVal} {len : UInt64} {a : AllocId}
    (h : refValidInMem m mu (.slice t) (.slicePtr p len) = .ok ())
    (ha : p.allocId = some a) : look m a ≠ none := by
  change (if !isSizedNoRefV2Ty t && !isOwnedDataTyV2 t then
    sharedBufferValidV2 m mu t p len else _) = _ at h
  cases hB : !isSizedNoRefV2Ty t && !isOwnedDataTyV2 t with
  | true =>
    rw [hB] at h
    cases p with
    | mk ao o w =>
      have ha : ao = some a := ha
      subst ha
      exact match MirWp.V2Memory.Internal.sharedBufferValidV2_alloc h with
      | ⟨_, hF⟩ => fun hl => nomatch hl.symm.trans hF
  | false =>
  rw [hB] at h
  have h : (match layoutOfTyV2 t with
    | none => _
    | some lay => _) = Except.ok () := h
  cases hL : layoutOfTyV2 t with
  | none => rw [hL] at h; injection h
  | some lay =>
    rw [hL] at h
    dsimp only at h
    cases hT : asInt t with
    | some r =>
      cases r with
      | mk w s =>
        have hE := asInt_eq hT
        subst hE
        cases hR : sliceFromRawPartsCheck m (Mutability.beq mu .mut) lay.size
          lay.alignLog2 p len with
        | error k => dsimp only at h; rw [hR] at h; injection h
        | ok w => exact sliceParts_alloc hR ha
    | none =>
      have h := (match_other (fun t _ _ h => by
        cases t <;> first | rfl | injection h) hT).symm.trans h
      have h := (ok_check h).2
      cases hR : sliceRefRawCheck m (Mutability.beq mu .mut) lay.size
        lay.alignLog2 p len with
      | error k => rw [hR] at h; injection h
      | ok o => exact sliceRaw_alloc hR ha

/-- A valid reference points into an allocation that exists. -/
theorem refValid_alloc {m : MemoryState} {mu : Mutability} {pt : MirTy}
    {v : Val} {a : AllocId} (h : refValidInMem m mu pt v = .ok ())
    (ha : homeOf v = some a) : look m a ≠ none := by
  cases v with
  | ptr p =>
    have ha : p.allocId = some a := ha
    intro hl
    have hl : findAllocation a m.allocations = none := hl
    have hx : refHolderValidV2 m mu pt p ≠ .ok () := fun h =>
      match holder_live h ha with
      | ⟨_, h1, _⟩ => nomatch hl.symm.trans h1
    cases hS : isThinShape pt with
    | true =>
      cases p with
      | mk ao o w =>
        have ha : ao = some a := ha
        subst ha
        rw [refValid_ptr hS, hl] at h
        refine either_error hx (fun h => ?_) h
        cases hL : layoutOfTyV2 pt with
        | none => rw [hL] at h; injection h
        | some lay => rw [hL] at h; injection h
    | false =>
      cases pt with
      | ref mu' pt' =>
        cases mu' <;> cases pt' <;> exact no_alloc ha hl hx h
      | str => nomatch h
      | fmtFormatter =>
        exact no_alloc (x := .error .unsupported) ha hl (fun h => nomatch h) h
      | adtEnum l vs =>
        cases p with
        | mk ao o w =>
          have ha : ao = some a := ha
          subst ha
          exact match MirWp.V2Memory.Internal.refPtrBody_found
              (pt := .adtEnum l vs) h with
          | ⟨_, hF⟩ => nomatch hl.symm.trans hF
      | _ => injection hS
  | slicePtr p len =>
    cases pt with
    | str =>
      change (match sliceFromRawPartsCheck m (Mutability.beq mu .mut) 1 0 p
        len with | .ok _ => Except.ok () | .error k => .error k) = _ at h
      cases hR : sliceFromRawPartsCheck m (Mutability.beq mu .mut) 1 0 p
        len with
      | error k => rw [hR] at h; injection h
      | ok w => exact sliceParts_alloc hR ha
    | slice t => exact slice_alloc h ha
    | ref mu' pt' => cases mu' <;> cases pt' <;> nomatch h
    | _ => nomatch h
  | _ => injection ha

/-- References in valid arguments point into allocated memory. -/
theorem known_args {m : MemoryState} (hWf : MemWf m) :
    ∀ {tys : List MirTy} {vals : List Val},
      refsValidInMemList m tys vals = true → KnownArgs m tys vals
  | [], _, _, _, _, _, _, _, ht, _, _ => by injection ht
  | _ :: _, [], h, _, _, _, _, _, _, _, _ => by injection h
  | t :: tys, v :: vals, h, i, mu, pt, w, a, ht, hw, ha => by
    cases i with
    | succ i =>
      exact known_args hWf (tys := tys) (vals := vals) (bool_and_right h)
        (i := i) ht hw ha
    | zero =>
      injection ht with ht
      injection hw with hw
      subst ht
      subst hw
      have h1 : refsValidInMem m (.ref mu pt) v = true := bool_and_left h
      rw [AutoV2.refsValid_ref] at h1
      cases hR : refValidInMem m mu pt v with
      | error k => rw [hR] at h1; injection h1
      | ok u =>
        cases hl : look m a with
        | none => exact absurd hl (refValid_alloc hR ha)
        | some al => exact (hWf a al hl).1

/-- The arguments of an execution are older than all memory that it
allocates. -/
theorem entry_known {cm : CallerMemory} {tys : List MirTy} {vals : List Val}
    (hc : validCallerMemory cm = true)
    (h : refsValidInMemList (entryMemoryWithCaller cm) tys vals = true) :
    KnownArgs (entryMemoryForArgsV2 cm tys vals) tys vals := by
  have hLe : (entryMemoryWithCaller cm).nextAllocId ≤
      (entryMemoryForArgsV2 cm tys vals).nextAllocId := by
    unfold entryMemoryForArgsV2
    dsimp only
    cases !tyListHasRawPtrV2 tys with
    | true => exact Nat.le_refl _
    | false => exact nat_le_max_left _ _
  intro i mu pt v a ht hv ha
  exact Nat.lt_of_lt_of_le
    (known_args (entryMemory_wf hc) h (i := i) ht hv ha) hLe

end Anneal.EquivV2

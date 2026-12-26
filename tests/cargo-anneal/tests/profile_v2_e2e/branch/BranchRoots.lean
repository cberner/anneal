-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchReady

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Entry

abbrev types := [receiver,slice]
abbrev args (d : Placement) (q : PtrVal) (l : UInt64) := [d.accessor,Val.slicePtr q l]

noncomputable abbrev seeded (cm : CallerMemory) (d : Placement) (q : PtrVal) (l : UInt64) :=
  tbSeedEntryMemTags (SharedBorrow.rooted cm).allocRootTags (entryMemoryWithCaller cm)
    types (args d q l) [] []

noncomputable abbrev opened (cm : CallerMemory) (d : Placement) (q : PtrVal) (l : UInt64) :=
  Caller.start cm (seeded cm d q l)

abbrev nested (d : Placement) (page inner : Nat) : List MemPtrTag :=
  [⟨d.pid,d.pos.toNat,inner⟩,⟨d.aid,d.off.toNat+16,page⟩]

variable {d : Placement} {m : MemoryState} {w : Option Nat} {n : Nat} {raw : Bytes}
  {roots : List (Nat × Nat)} {page inner : Nat} {cm : CallerMemory}

theorem apart (d : Placement) (h : d.Separate) (same : d.aid = d.pid) {i : Nat} (hi : i < 32) :
    d.off.toNat+i ≠ d.pos.toNat := by
  intro eq
  cases h with
  | inl ne => exact ne same
  | inr rest =>
    cases rest with
    | inl low =>
      have lt : d.off.toNat + i < d.off.toNat + 32 := Nat.add_lt_add_left hi _
      exact Nat.not_lt_of_le low (eq ▸ lt)
    | inr high =>
      have le : d.off.toNat ≤ d.pos.toNat := eq ▸ Nat.le_add_right _ _
      exact Nat.not_lt_of_le (Nat.le_trans high le) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ _))

theorem ac_fresh (h : d.Separate) :
    (Nat.beq d.aid d.pid && Nat.beq d.off.toNat d.pos.toNat) = false := by
  cases id : Nat.beq d.aid d.pid with
  | false => rfl
  | true =>
    cases eq : Nat.beq d.off.toNat d.pos.toNat with
    | false => rfl
    | true => exact False.elim (apart d h ((nat_beq_iff _ _).mp id) (i := 0) (by decide)
        ((nat_beq_iff _ _).mp eq))

theorem slot_fresh (h : d.Separate) :
    (Nat.beq d.pid d.aid && Nat.beq d.pos.toNat (d.off.toNat+16)) = false := by
  cases id : Nat.beq d.pid d.aid with
  | false => rfl
  | true =>
    cases eq : Nat.beq d.pos.toNat (d.off.toNat+16) with
    | false => rfl
    | true =>
      exact False.elim (apart d h ((nat_beq_iff _ _).mp id).symm (i := 16) (by decide)
        ((nat_beq_iff _ _).mp eq).symm)

private theorem inner_tag (h : Image m d w n raw) (fuel : Nat)
    (found : tbLookupRootTag d.inner roots = some inner) :
    tbSeedDecodedPointeeAt roots m (fuel+1) [(d.aid,d.off.toNat)] d.pid d.pos.toNat ty_2
      [⟨d.aid,d.off.toNat+16,page⟩] = nested d page inner := by
  let ⟨a,base,dec,_⟩ := h.object
  rw [tbSeedDecodedPointeeAt,base.find]
  have skip : [(d.aid,d.off.toNat)].any (fun x =>
      Nat.beq x.1 d.pid && Nat.beq x.2 d.pos.toNat) = false := by
    change ((Nat.beq d.aid d.pid && Nat.beq d.off.toNat d.pos.toNat) || false) = false
    rw [ac_fresh h.separate]
    rfl
  rw [skip]
  let walk := tbSeedDecodedPointeeAt roots m fuel
    [(d.pid,d.pos.toNat),(d.aid,d.off.toNat)]
  change (match decodeValV2 .little ty_2 ((a.bytes.drop d.pos.toNat).take 32) with
    | .ok (some v) => tbSeedPointeePtrTags roots walk d.pid d.pos.toNat v ty_2
        [⟨d.aid,d.off.toNat+16,page⟩]
    | _ => [⟨d.aid,d.off.toNat+16,page⟩]) = _
  rw [dec]
  change (match tbLookupRootTag d.inner roots with
    | some k => nested d page k
    | none => [⟨d.aid,d.off.toNat+16,page⟩]) = _
  rw [found]

private theorem fields (h : Image m d w n raw) (fuel : Nat)
    (first : tbLookupRootTag d.pid roots = some page)
    (second : tbLookupRootTag d.inner roots = some inner) (q : PtrVal) (l : UInt64) :
    tbSeedEntryMemTagsList [] roots m (fuel+2) (args d q l) types [] =
      nested d page inner := by
  let ⟨a,base,dec⟩ := h.decode
  change tbSeedDecodedPointeeAt roots m (fuel+2) [] d.aid d.off.toNat ty_4 [] = _
  rw [tbSeedDecodedPointeeAt,base.find]
  let walk := tbSeedDecodedPointeeAt roots m (fuel+1) [(d.aid,d.off.toNat)]
  change (match decodeValV2 .little ty_4 ((a.bytes.drop d.off.toNat).take 32) with
    | .ok (some v) => tbSeedPointeePtrTags roots walk d.aid d.off.toNat v ty_4 []
    | _ => []) = _
  rw [dec]
  have loan : walk d.pid d.pos.toNat ty_2
      [⟨d.aid,d.off.toNat+16,page⟩] = nested d page inner := inner_tag h fuel second
  have here : tbSeedPointeePtrTags roots walk d.aid (d.off.toNat+16) d.page pageRef [] =
      nested d page inner := by
    change walk d.pid d.pos.toNat ty_2 (match tbLookupRootTag d.pid roots with
      | some t => [⟨d.aid,d.off.toNat+16,t⟩]
      | none => []) = _
    rw [first]
    exact loan
  cases w <;> exact here

theorem budget (a b : Nat) : 2 ≤ Nat.max (a+2) b := by
  dsimp only [Nat.max,max]
  cases Nat.decLe (a+2) b with
  | isTrue le => exact Nat.le_trans (Nat.le_add_left _ _) le
  | isFalse _ => exact Nat.le_add_left _ _

theorem seeded_exact (h : Image (entryMemoryWithCaller cm) d w n raw)
    (first : tbLookupRootTag d.pid (SharedBorrow.rooted cm).allocRootTags = some page)
    (second : tbLookupRootTag d.inner (SharedBorrow.rooted cm).allocRootTags = some inner)
    (q : PtrVal) (l : UInt64) : seeded cm d q l = nested d page inner := by
  have enough (fuel : Nat) (le : 2 ≤ fuel) :
      tbSeedEntryMemTagsList [] (SharedBorrow.rooted cm).allocRootTags
        (entryMemoryWithCaller cm) fuel (args d q l) types [] = nested d page inner := by
    cases fuel with
    | zero => cases le
    | succ i =>
      cases i with
      | zero => exact False.elim ((by decide : ¬2 ≤ 1) le)
      | succ j => exact fields h j first second q l
  unfold seeded tbSeedEntryMemTags
  apply enough
  exact budget _ _

end Entry
end Branch

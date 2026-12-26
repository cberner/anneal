-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchMakeResult
public import BranchRoots

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

/-- Caller data for the constructor needs a PageImpl only. There is
no caller-side BranchAccessor allocation or separation premise. -/
structure PageBacking (m : MemoryState) (d : Placement) (raw : Bytes) : Prop where
  arc : Anneal.Redb.LeafField.Field m d.pid d.pos 0 16 ty_0 (handle d.ptr d.len) 32
  object : ∃ a, SharedBorrow.InMemory m d.pid d.pos.toNat 32 3 a ∧
    decodeValV2 .little ty_2 ((a.bytes.drop d.pos.toNat).take 32) = .ok (some d.object)
  valid : tbByteArcValid m d.ptr d.len = true
  backing : ∃ a, findAllocation d.inner m.allocations = some a ∧ a.live = true ∧
    Fits a.bytes.length ∧ d.start.toNat + tbByteArcSize d.len ≤ a.bytes.length
  plain : KeyOrder.PlainSlice m (advance d.ptr 16,d.len) raw
  check : checkValV2 (data d.ptr d.len) slice = true
  page_valid : refValidInMemTb m .shared ty_2 d.page {} none [] = .ok ()

theorem Image.backing_only {m : MemoryState} {d : Placement} {raw : Bytes} {w : Option Nat} {n : Nat}
    (h : Image m d w n raw) : PageBacking m d raw := by
  let ⟨a,base,dec,_⟩ := h.object
  exact ⟨h.arc,⟨a,base,dec⟩,h.valid,h.backing,h.plain,h.check,h.page_valid⟩

namespace Constructor

abbrev types := [pageRef,widthTy]
abbrev args (d : Placement) (w : Option Nat) := [d.page,optWidth w]
abbrev widthTag (w : Option Nat) := if w.isSome then TbTagVal.some .none else .none
abbrev source (d : Placement) (w : Option Nat) (t : TbTagVal) : Build :=
  ⟨9,Caller.root,d.pid,d.pos,t,w,widthTag w⟩
noncomputable abbrev prog := entryProgForBody program 9
noncomputable abbrev seeded (cm : CallerMemory) (d : Placement) (w : Option Nat) :=
  tbSeedEntryMemTags (SharedBorrow.rooted cm).allocRootTags (entryMemoryWithCaller cm)
    types (args d w) [] []

noncomputable abbrev opened (cm : CallerMemory) (d : Placement) (w : Option Nat) :=
  Caller.start cm (seeded cm d w)

variable {d : Placement} {w : Option Nat} {raw : Bytes} {cm : CallerMemory}
  {inner : Nat} {m : MemoryState} {roots : List (Nat × Nat)}

private theorem seed_one (h : PageBacking m d raw) (fuel : Nat)
    (found : tbLookupRootTag d.inner roots = some inner) :
    tbSeedEntryMemTagsList [] roots m (fuel+1) (args d w) types [] =
      [⟨d.pid,d.pos.toNat,inner⟩] := by
  have eq : tbSeedEntryMemTagsList [] roots m (fuel+1) (args d w) types [] =
      tbSeedDecodedPointeeAt roots m (fuel+1) [] d.pid d.pos.toNat ty_2 [] := by
    cases w <;> rfl
  rw [eq]
  let ⟨a,base,dec⟩ := h.object
  rw [tbSeedDecodedPointeeAt,base.find]
  let walk := tbSeedDecodedPointeeAt roots m fuel [(d.pid,d.pos.toNat)]
  change (match decodeValV2 .little ty_2 ((a.bytes.drop d.pos.toNat).take 32) with
    | .ok (some v) => tbSeedPointeePtrTags roots walk d.pid d.pos.toNat v ty_2 []
    | _ => []) = _
  rw [dec]
  change (match tbLookupRootTag d.inner roots with
    | some k => [(⟨d.pid,d.pos.toNat,k⟩ : MemPtrTag)]
    | none => []) = _
  rw [found]

theorem buffer (h : PageBacking (entryMemoryWithCaller cm) d raw) (w : Option Nat) :
    PageData (opened cm d w) d.pid d.pos d.ptr d.len raw := by
  let ⟨a,find,alive,limit,bound⟩ := h.backing
  let tags := seeded cm d w
  let ⟨k,second,innerTag⟩ := Caller.root_tag (cm := cm) find alive tags
  have enough (fuel : Nat) (le : 2 ≤ fuel) :
      tbSeedEntryMemTagsList [] (SharedBorrow.rooted cm).allocRootTags
        (entryMemoryWithCaller cm) fuel (args d w) types [] = [⟨d.pid,d.pos.toNat,k⟩] := by
    cases fuel with
    | zero => cases le
    | succ j => exact seed_one h j second
  have exactTags : (opened cm d w).memTags = [⟨d.pid,d.pos.toNat,k⟩] := by
    change seeded cm d w = _
    unfold seeded tbSeedEntryMemTags
    apply enough
    exact Entry.budget _ _
  have seen : tbLookupMemTag d.pid d.pos.toNat (opened cm d w).memTags = some k := by
    rw [exactTags]
    dsimp only [tbLookupMemTag]
    rw [nat_beq_refl,nat_beq_refl]
    rfl
  have mem : (opened cm d w).mem = entryMemoryWithCaller cm :=
    (SharedBorrow.rooted_preserves cm).1
  refine ⟨⟨?_,?_,?_,h.check,d.inner,k,a,rfl,seen,innerTag,?_,limit,bound⟩,?_,rfl⟩
  · rw [mem]; exact h.arc
  · rw [mem]; exact h.valid
  · rw [mem]; exact h.plain
  · rw [mem]; exact find
  · rw [mem]; exact h.page_valid

end Constructor

end Branch

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadFrame

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Caller

noncomputable abbrev start (cm : CallerMemory) (tags : List MemPtrTag) :=
  { SharedBorrow.rooted cm with
    nextFrameId := 2
    tbState := SharedBorrow.entered (SharedBorrow.rooted cm).tbState.allocTrees
    memTags := tags }

variable {cm : CallerMemory} {tags : List MemPtrTag} {p : PtrVal} {aid : Nat} {a : Allocation}

theorem root_tag (find : findAllocation aid cm.allocations = some a) (live : a.live = true)
    (tags : List MemPtrTag) :
    ∃ r, tbLookupRootTag aid (start cm tags).allocRootTags = some r ∧ Tag (start cm tags) aid r := by
  let ⟨r,init⟩ := SharedBorrow.register (st := SharedBorrow.base cm) rfl find
  refine ⟨r,init.tagFound,a,r,[⟨r,none,[]⟩],?_,live,?_,.head _,?_,fun h => by cases h⟩
  · rw [show (start cm tags).mem = entryMemoryWithCaller cm from (SharedBorrow.rooted_preserves cm).1]
    exact find
  · exact ReadTree.initial init.treeFound
  · intro t h
    change t ∈ [r] at h
    cases h with
    | head => exact init.older
    | tail _ bad => cases bad

noncomputable abbrev stamped (s : StateTb) (p : PtrVal) :=
  tbStampValFromRoots s.allocRootTags (.ptr p)

theorem range {size : Nat} (h : Resident (entryMemoryWithCaller cm) p size)
    (tags : List MemPtrTag) :
    Range (start cm tags) p (stamped (start cm tags) p) size := by
  cases h with
  | inl h =>
    rw [h.2]
    exact .empty h.1
  | inr h =>
    let ⟨id,a,alloc,find,live,bound⟩ := h
    let ⟨r,ok,tag⟩ := root_tag (cm := cm) find live tags
    refine .backed alloc ?_ tag ?_ bound
    · unfold stamped
      rw [tbStampValFromRoots,alloc]
      dsimp only
      rw [ok]
      rfl
    · rw [show (start cm tags).mem = entryMemoryWithCaller cm from (SharedBorrow.rooted_preserves cm).1]
      exact find

theorem reference {n : UInt64} {elem : MirTy} {lay : LayoutData}
    (layout : layoutOfTyV2 elem = some lay)
    (h : Resident (entryMemoryWithCaller cm) p (n.toNat * lay.size)) (tags : List MemPtrTag) :
    Shared (start cm tags) (.slice elem) (.slicePtr p n)
      (tbStampValFromRoots (start cm tags).allocRootTags (.slicePtr p n)) := by
  refine .slice ?_ (range h tags)
  unfold tbPointeeSize
  dsimp only
  rw [layout]
  rfl

variable {m : MemoryState} {off : UInt64}

theorem lane {a : Allocation} {d size extent : Nat} {ty : MirTy} {v : Val}
    (base : SharedBorrow.InMemory m aid off.toNat extent 3 a)
    (field : Field m aid off d size ty v extent) :
    decodeValV2 .little ty ((((a.bytes.drop off.toNat).take extent).drop (8*d)).take size) =
      .ok (some v) := by
  let ⟨b,live,_,decoded,_⟩ := field.backing
  have eq := Option.some.inj (base.find.symm.trans live.find)
  subst b
  rw [SharedBorrow.subfield field.fits]
  exact decoded

theorem prepend {bs : List AllocByte} {os : List Nat} {tys : List MirTy}
    {vs : List Val} {d size : Nat} {ty : MirTy} {v : Val}
    (lay : layoutOfTyV2 ty = some ⟨size,3⟩)
    (dec : decodeValV2 .little ty ((bs.drop d).take size) = .ok (some v))
    (tail : decodeStructFieldsV2 .little bs os tys = .ok (some vs)) :
    decodeStructFieldsV2 .little bs (d::os) (ty::tys) = .ok (some (v::vs)) := by
  rw [decodeStructFieldsV2,lay]
  dsimp only
  rw [dec,tail]

abbrev root : Link := ⟨1,none,none,[]⟩

noncomputable abbrev atInput (id : Nat) (b : Body) (vs : List Val) (s : StateTb)
    (ts : List TbTagVal) :=
  root.atPc s id 0 0 (initLocalsLoop b vs 0 b.locals)
    (tbInitCallLocalTags b.argumentCount ts 0 b.locals)

end Caller

variable {s u : StateTb} {id size : Nat} {off : UInt64} {v : Val} {ty : MirTy}

theorem _root_.Anneal.Redb.LeafField.Field.grow {d extent : Nat} (h : Field s.mem id off d size ty v extent)
    (g : Grows s u) : Field u.mem id off d size ty v extent := by
  let ⟨b,base,rest⟩ := h.backing
  exact ⟨h.layout,h.fits,b,g.inMemory base,rest⟩

end Search

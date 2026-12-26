-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchImage
public import BranchCompare

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

variable {s u : StateTb} {d : Placement} {w : Option Nat} {n : Nat}
  {raw query : Bytes} {a : Frame}

theorem Image.grow (h : Image s.mem d w n raw) (g : Grows s u) : Image u.mem d w n raw := by
  let ⟨pg,base,obj⟩ := h.object
  let ⟨inner,find,hinner⟩ := h.backing
  refine ⟨h.separate,h.key.grow g,h.page.grow g,h.count.grow g,h.widthFit,
    h.countFit,h.arc.grow g,⟨pg,g.inMemory base,obj⟩,?_,⟨inner,g.find find,hinner⟩,
    g.sliceData h.plain,h.check⟩
  have same : readBytes u.mem ⟨d.inner,d.start.toNat⟩ (tbByteArcSize d.len) 3 =
      readBytes s.mem ⟨d.inner,d.start.toNat⟩ (tbByteArcSize d.len) 3 := by
    dsimp only [readBytes]
    rw [g.find find,find]
  have valid := h.valid
  dsimp only [tbByteArcValid,Placement.ptr,address] at valid ⊢
  rw [same]
  exact valid

/-- The two stored pointers have distinct roles. The accessor field
carries a shared PageImpl loan. The Arc field is a raw pointer carrying
an active tag for the allocation containing the counters and the bytes. -/
structure Loans (s : StateTb) (d : Placement) : Prop where
  page : Shared s ty_2 d.page (storedTag s d.aid d.off)
  inner : ∃ t, tbLookupMemTag d.pid d.pos.toNat s.memTags = some t ∧ Tag s d.inner t

theorem Loans.grow (loans : Loans s d) (h : Image s.mem d w n raw) (g : Grows s u) :
    Loans u d := by
  let ⟨_,accessor,_⟩ := h.page.backing
  let ⟨_,page,_⟩ := h.object
  let ⟨t,stored,tag⟩ := loans.inner
  refine ⟨?_,t,?_,g.tags tag⟩
  · unfold storedTag
    rw [g.stored accessor.find]
    exact loans.page.grow g
  · rw [g.stored page.find]
    exact stored

theorem Loans.table (loans : Loans s d) (h : Image s.mem d w n raw) :
    Table s d.accessor raw := by
  let ⟨t,stored,tag⟩ := loans.inner
  let ⟨obj,find,_,limit,inside⟩ := h.backing
  refine ⟨d.aid,d.off,d.pid,d.pos,d.ptr,d.len,rfl,h.page,loans.page,?_,h.page_valid,rfl⟩
  exact ⟨h.arc,h.valid,h.plain,h.check,d.inner,t,obj,rfl,stored,tag,find,limit,inside⟩

structure Ready (s : StateTb) (a : Frame) (d : Placement) (w : Option Nat) (n : Nat)
    (raw query : Bytes) : Prop where
  image : Image s.mem d w n raw
  loans : Loans s d
  address : a.args.accessor = d.accessor
  shared : Shared s ty_4 a.args.accessor a.args.accessorTag
  left : View s a.args.query a.args.queryTag query
  safe : U64.Safe s
  below : Below s.nextFrameId s.tbState.frames

namespace Ready

theorem progress (h : Ready s a d w n raw query) (p : U64.Progress s u) :
    Ready u a d w n raw query :=
  ⟨h.image.grow p.grow,h.loans.grow h.image p.grow,h.address,h.shared.grow p.grow,
    h.left.grow p.grow,p.safe h.safe,p.below h.below⟩

theorem receiver (h : Ready s a d w n raw query) :
    Receiver s a.args.accessor a.args.accessorTag n :=
  ⟨by rw [h.address]; exact h.image.header,h.shared,h.below⟩

theorem widths (h : Ready s a d w n raw query) : Widths s.mem a.args.accessor w := by
  rw [h.address]
  exact h.image.widths

theorem table (h : Ready s a d w n raw query) : Table s a.args.accessor raw := by
  rw [h.address]
  exact h.loans.table h.image

end Ready
end Branch

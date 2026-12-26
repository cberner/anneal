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
public import BranchReturn
public import BranchAnswer

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.KeyOrder (unsigned64 byteSlices)
open Anneal.Redb.Retained (boundary)

variable {s : StateTb} {a : Frame} {d : Placement} {fmt : Layout}
  {raw query : Bytes} {ps : List PageNo} {ks : List Bytes}

/-- The numeric method requires eight-byte encodings of both inputs
whenever its comparator is reached. -/
def WidthOk (fixed : Bool) (q : Bytes) (keys : List Bytes) : Prop :=
  fixed = true → q.length = 8 ∧ ∀ {i key}, readAt keys i = some key → key.length = 8

theorem WidthOk.fixed (decoded : decodePage fmt raw = some (.branch ps ks))
    (size : query.length = 8) (width : fmt.keyWidth = some 8) :
    WidthOk true query ks := by
  refine fun _ => ⟨size,?_⟩
  intro i key atKey
  let ⟨lo,hi,start,stop,_,bound,eq⟩ := separator_interval decoded atKey
  rw [eq,slice_size bound]
  unfold branchPositions boundary at start stop
  rw [width] at start stop
  dsimp only at start stop
  rw [← Option.some.inj start,← Option.some.inj stop,Nat.mul_succ,
    ← Nat.add_assoc,Nat.add_sub_cancel_left]

namespace Ready

noncomputable abbrev context (h : Ready s a d fmt.keyWidth ks.length raw query) : Context :=
  ⟨a,a.ordering,query,ks,h.image.countFit,U64.Progress s,
    fun i v t => v = number (childBytes raw ks.length i) ∧ t = numberTag⟩

theorem calls (h : Ready s a d fmt.keyWidth ks.length raw query) (ok : Clear a.link)
    (decoded : decodePage fmt raw = some (.branch ps ks)) (sizes : WidthOk a.fixed query ks) :
    Calls (context (fmt := fmt) (ks := ks) h) := by
  constructor
  · intro u lo hi mid key ready _ inside upper atKey
    have state := h.progress ready
    have small := Nat.lt_of_lt_of_le inside upper
    have exactKey := separator_interval decoded atKey
    let ⟨v,x,t,steps,progress⟩ := Probe.probe (c := ⟨a,lo,hi,mid⟩) state.receiver
      state.widths state.table ok state.left state.safe small exactKey
      (fun numeric => ⟨(sizes numeric).1,(sizes numeric).2 atKey⟩)
    exact ⟨v,x,t,steps,U64.Progress.trans ready progress⟩
  · intro u stop ready upper
    have state := h.progress ready
    let ⟨v,steps,keep⟩ := stop.answer_at (a := a) state.receiver state.table ok upper
      (child_bytes decoded upper).1
    exact ⟨v,_,_,steps,U64.Progress.trans ready (.stable keep),rfl,rfl⟩

theorem count (h : Ready s a d fmt.keyWidth ks.length raw query) (ok : Clear a.link) :
    CountCall (context (fmt := fmt) (ks := ks) h) := by
  intro u ready
  let ⟨v,steps,keep⟩ := Frame.read_count (a := a) (h.progress ready).receiver ok
  exact ⟨v,steps,U64.Progress.trans ready (.stable keep)⟩

end Ready

/-- The captured traversal uses the actual PageImpl and PageNumber calls
and the actual byte or u64 comparator. It reaches the decoded child at
the lower-bound rank, preserving every caller allocation. -/
theorem child_for_key (h : Ready s a d fmt.keyWidth ks.length raw query) (ok : Clear a.link)
    (decoded : decodePage fmt raw = some (.branch ps ks)) (sizes : WidthOk a.fixed query ks)
    (sorted : Sorted a.ordering ks) :
    let i := (rank a.ordering query ks).1
    ∃ u v p, Steps a.prog (a.positionBegin s) (a.exit u i v numberTag) ∧ U64.Progress s u ∧
      childForKey a.ordering query ps ks = some (i,p) ∧ route a.ordering query ps ks = some p ∧
      represents p v := by
  let ⟨u,v,t,steps,progress,child⟩ := run (h.calls ok decoded sizes)
    (h.count (fmt := fmt) (ks := ks) ok) sorted (U64.Progress.refl s)
  let i := (rank a.ordering query ks).1
  have result : v = number (childBytes raw ks.length i) ∧ t = numberTag := child
  rw [result.1,result.2] at steps
  let ⟨atKey,routeOk⟩ := child_at_rank (query := query) decoded sorted h.image.countFit
  have valid := (child_bytes decoded (rank_bounds a.ordering query ks).1).1
  exact ⟨u,_,_,steps,progress,atKey,routeOk,decode (Child.page_size valid)⟩

end Branch

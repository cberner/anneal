-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorKeys
import ReadStart
import Advance

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.Redb.KeyOrder (PlainSlice)

-- Body zero is the generic branch wrapper instantiated at &[u8]. The
-- direct calls and the iterator's predicate share its program and metadata.
noncomputable abbrev prog := ByteMir.program

structure Key where
  ptr : PtrVal
  len : UInt64

abbrev Key.val (a : Key) := Val.slicePtr a.ptr a.len

structure Key.At (a : Key) (s : StateTb) (t : TbTagVal) (xs : List UInt8) : Prop where
  view : View s a.val t xs
  limit : LimitedAt s.mem a.ptr

variable {a b : Key} {s u : StateTb} {t r : TbTagVal} {xs ys : List UInt8}

theorem Key.At.plain (h : a.At s t xs) : PlainSlice s.mem (a.ptr, a.len) xs := by
  let ⟨_, _, he, pl⟩ := h.view.data
  cases he
  exact pl

theorem Key.At.grow (h : a.At s t xs) (g : Grows s u) : a.At u t xs :=
  ⟨h.view.grow g, g.sizeBound h.plain h.limit⟩

theorem Key.At.keep (h : a.At s t xs) (p : Preserve s u) : a.At u t xs :=
  h.grow (.ofPreserve p)

theorem Key.At.retag (h : a.At s t xs) (p : Preserve s u) (ref : Shared u bytes a.val r) :
    a.At u r xs :=
  ⟨h.view.retag p.mem ref, (h.keep p).limit⟩

abbrev types := [slice, slice]
abbrev args (a b : Key) := [a.val, b.val]
abbrev actual (a b : Key) := [(slice, a.val), (slice, b.val)]

theorem valid {m : MemoryState}
    (x : PlainSlice m (a.ptr, a.len) xs) (y : PlainSlice m (b.ptr, b.len) ys)
    (cx : checkValV2 a.val slice = true) (cy : checkValV2 b.val slice = true) :
    Valid m (actual a b) types (args a b) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · change (checkValV2 a.val slice && (checkValV2 b.val slice && true)) = true
    rw [cx, cy]
    rfl
  · have left : refsValidInMemTb m slice a.val (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := x.valid
    have right : refsValidInMemTb m slice b.val (lookupLocalFacts 2 [])
        (lookupPointeeSize 2 []) [] [] = .ok () := y.valid
    dsimp only [entryRefsValidTb, tbRefsValidList, types, args]
    rw [left]
    dsimp only
    rw [right]
    rfl
  all_goals
    rcases a with ⟨⟨id, _, _⟩, _⟩
    rcases b with ⟨⟨id', _, _⟩, _⟩
    cases id <;> cases id' <;> rfl

abbrev query (cm : CallerMemory) (a b : Key) : Query := ⟨args a b, cm⟩

noncomputable abbrev seeds (cm : CallerMemory) (a b : Key) :=
  tbSeedEntryMemTags (SharedBorrow.rooted cm).allocRootTags (entryMemoryWithCaller cm)
    types (args a b) [] []

noncomputable abbrev first (s : StateTb) (a b : Key) (t r : TbTagVal) :=
  Caller.atInput 0 ByteMir.body_0 (args a b) s [t, r]

theorem launch {cm : CallerMemory} (ok : validCallerMemory cm = true)
    (x : Input cm a.ptr a.len xs) (y : Input cm b.ptr b.len ys) :
    ValidEntryArgsTb ByteMir.body_0 (query cm a b) ∧
    ∃ s t r, initStateTbWith prog {} (query cm a b) = .ok (first s a b t r) ∧
      a.At s t xs ∧ b.At s r ys ∧ Top s 1 [] ∧ Safe s ∧ s.callerMem = cm := by
  have well := valid (a := a) (b := b) x.plain y.plain x.1 y.1
  refine ⟨⟨ok, well.matching, well.refs, fun _ => well.disjoint, well.owned⟩, ?_⟩
  let tags := seeds cm a b
  let st := Caller.start cm tags
  let l := tbStampValFromRoots st.allocRootTags a.val
  let r := tbStampValFromRoots st.allocRootTags b.val
  have top : Top st 1 [] :=
    ⟨[], rfl, Nat.lt_succ_self 1, ReadTree.Every.nil, ReadTree.Every.nil⟩
  have left : Shared st bytes a.val l :=
    Caller.reference (lay := ⟨1, 0⟩) rfl (Caller.resident_byte x.plain) tags
  have right : Shared st bytes b.val r :=
    Caller.reference (lay := ⟨1, 0⟩) rfl (Caller.resident_byte y.plain) tags
  let ⟨u, tl, one, pres, l', frame⟩ := left.enter top
  let ⟨v, tr, two, stay, r', done⟩ := (right.keep pres).enter frame
  have retag : tbRetagParamsLoop {} st (some 1) 1 types (args a b)
      ((args a b).map (tbStampValFromRoots st.allocRootTags)) [] =
      .ok (v, [tl, tr]) := by
    dsimp only [types, args, List.map, tbRetagParamsLoop]
    erw [one]
    dsimp only
    erw [two]
  let ⟨mem, caller, _⟩ := SharedBorrow.rooted_preserves cm
  have saved := (pres.trans stay).caller.trans caller
  have data : v.mem = entryMemoryWithCaller cm := (pres.trans stay).mem.trans mem
  have bound (p : PtrVal) : LimitedAt v.mem p := by
    rw [data]
    intro id alloc _ found
    exact allocIdsValid_bytes_lt ok (findAllocation_mem found)
  refine ⟨v, tl, tr, ?_, ⟨⟨⟨_, _, rfl, ?_⟩, l'.keep stay, x.1⟩, bound _⟩,
    ⟨⟨⟨_, _, rfl, ?_⟩, r', y.1⟩, bound _⟩, done, .start done ?_, saved⟩
  · exact Caller.launch_ok ok well.matching well.refs well.owned well.disjoint retag
  · rw [data]
    exact x.plain
  · rw [data]
    exact y.plain
  · rw [data, saved]
    exact Anneal.MirSymExec.V2.ProgramExec.restored_entry ok

end Separator

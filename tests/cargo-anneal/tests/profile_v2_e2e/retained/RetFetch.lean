-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetIndex

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

variable {s u z : StateTb} {id r p q fid : Nat} {tail : List MiriFrameProtectors}
  {tid : Nat} {ty : MirTy} {v : Val} {tv : TbTagVal}

private noncomputable def fetch (projected : Bool) (m : MemoryState) (id : Nat) (off : UInt64)
    (ty : MirTy) (ls : List LocalSlot) :
    Except FaultKind (MirTy × Option Val × List LocalSlot × MemoryState) :=
  if !projected then
    match loadIndirectV2 m ty ⟨id,off.toNat⟩ with
    | .error k => .error k
    | .ok x => .ok (ty,x,ls,m)
  else match findAllocation id m.allocations with
  | none => .error .undefined
  | some a =>
    if !isAligned a off.toNat 3 || (true && (!a.live || !isInBounds a off.toNat 8)) ||
        (false && Nat.blt 0 8 && !a.live) || !Nat.blt off.toNat (Nat.pow 2 64)
      then .error .undefined
    else match loadIndirectV2 m ty ⟨id,off.toNat⟩ with
      | .error k => .error k
      | .ok x => .ok (ty,x,ls,m)

private noncomputable def fetchTb (projected : Bool) (s : StateTb) (id : Nat) (off : UInt64)
    (ty : MirTy) (t : TbTagVal) (ls : List LocalSlot) (ts : List TbTagVal) :
    Except FaultKind
      (MirTy × Option Val × TbTagVal × List LocalSlot × List TbTagVal × StateTb) :=
  match fetch projected s.mem id off ty ls with
  | .error k => .error k
  | .ok (ty',opt,locals,m) =>
    match tbCommitMemRead s m ty' id off.toNat (tbExtractPtrTag? t) opt false with
    | .error k => .error k
    | .ok (tag,st) => .ok (ty',opt,tag,locals,ts,st)

private theorem copied (projected : Bool) {off : UInt64} (h : Stored s.mem id off.toNat ty v)
    (layout : layoutOfTyV2 ty = some ⟨8,3⟩)
    (touch : tbAccessMem s (some id) (tbExtractPtrTag? tv) off.toNat 8 .read = .ok u)
    (mem : u.mem = s.mem) (tags : u.memTags = s.memTags)
    (ls : List LocalSlot) (ts : List TbTagVal) :
    fetchTb projected s id off ty tv ls ts =
      .ok (ty,some v,tbReadValTags id off.toNat ty v s.memTags,ls,ts,u) := by
  let ⟨a,base,_⟩ := h
  have inside : isInBounds a off.toNat 8 = true := nat_ble_true base.bound
  have read : fetch projected s.mem id off ty ls = .ok (ty,some v,ls,s.mem) := by
    unfold fetch
    cases projected with
    | false =>
      rw [h.load layout]
      rfl
    | true =>
      rw [base.find]
      dsimp only
      rw [base.aligned,base.live,inside,nat_blt_true (u64_toNat_lt off),h.load layout]
      rfl
  have commit : tbCommitMemRead s s.mem ty id off.toNat (tbExtractPtrTag? tv) (some v) false =
      .ok (tbReadValTags id off.toNat ty v s.memTags,u) := by
    unfold tbCommitMemRead
    rw [layout]
    dsimp only
    rw [touch]
    dsimp only
    rw [show tbCheckMemProvOk u.mem id off.toNat 8 ty v = true by rw [mem]; exact h.prov]
    change Except.ok (tbReadValTags id off.toNat ty v u.memTags,{u with mem := s.mem}) = _
    rw [← mem,← tags]
  unfold fetchTb
  rw [read]
  dsimp only
  rw [commit]

private theorem deref_item (c : Callback) (s : StateTb)
    (alloc : c.item.allocId = some id) :
    let ls := c.slots unset unset dead dead dead dead unset unset
    let ts := c.tags .none .none
    let a := c.pre s 1 unset dead unset .none
    evalOperandToSlotTb callbackBody.locals ls ts a (.copy ⟨2,[.deref]⟩) =
      fetchTb false a id c.item.offsetBytes unsigned c.it ls ts := by
  cases c with
  | mk k env item et it =>
    cases item with
    | mk aid off width =>
      change aid = some id at alloc
      subst aid
      rfl

private theorem deref_env (c : Callback) (s : StateTb) (idx : Nat)
    (env : c.env = Exclusive.ptr id) :
    let ls := c.slots unset (word idx) unset dead dead dead unset unset
    let ts := c.tags .none .none
    let a := c.pre s 3 (word idx) unset unset .none
    evalOperandToSlotTb callbackBody.locals ls ts a (.copy ⟨1,[.deref,.field 0 accessor]⟩) =
      fetchTb true a id 0 accessor c.et ls ts := by
  cases c with
  | mk k ptr item et it =>
    change ptr = Exclusive.ptr id at env
    subst ptr
    rfl

def ClosureWord (s : StateTb) (id : Nat) (v : Val) (tag : TbTagVal) :=
  Stored s.mem id 0 accessor v ∧ tbReadValTags id 0 accessor v s.memTags = tag

theorem ClosureWord.keep (h : ClosureWord s id v tv) (pres : Preserve s u) :
    ClosureWord u id v tv := by
  unfold ClosureWord
  rw [pres.mem,pres.stored]
  exact h

/-- Both operand reads in the closure, including the protected
`&mut` read and recovery of the captured reference's stored tag. -/
theorem fetched (c : Callback) {idx : Nat}
    (env : c.env = Exclusive.ptr id) (tag : c.et = .ptrTag (some q))
    (item : c.item.allocId = some tid)
    (data : Stored s.mem tid c.item.offsetBytes.toNat unsigned (usize idx))
    (range : Range s c.item c.it 8) (captured : ClosureWord s id v tv)
    (loans : Exclusive.Callback s id r p q fid tail) :
    ∃ u st, Stable s u ∧
      let mid := c.pre u 3 (word idx) unset unset .none
      let final := {mid with tbState := st}
      Reads c s u final idx v tv ∧
        Exclusive.Callback final id r p q fid tail ∧ Exclusive.Away u final id := by
  let input := c.pre s 1 unset dead unset .none
  have entry : Stable s input := overlay _ _
  let ⟨u,touch,stay⟩ := (range.keep entry.toPreserve).read
    (start := c.item.offsetBytes.toNat) (width := 8) (Nat.le_refl _)
  rw [item] at touch
  let pres := entry.trans stay
  let mid := c.pre u 3 (word idx) unset unset .none
  have preserve : Stable s mid := pres.trans (overlay _ _)
  let ⟨st,second,final,away⟩ := (loans.keep preserve).read
  have envWord := captured.keep preserve.toPreserve
  refine ⟨u,st,pres,⟨?_,?_⟩,final,away⟩
  · dsimp only
    rw [deref_item c s item]
    exact copied (s := input) (tv := c.it) (off := c.item.offsetBytes)
      false data rfl touch stay.mem stay.stored _ _
  · dsimp only
    rw [deref_env c u idx env]
    have parent : tbAccessMem mid (some id) (tbExtractPtrTag? c.et) (0 : UInt64).toNat 8 .read =
        .ok {mid with tbState := st} := by rw [tag]; exact second
    let a := copied (s := mid) (off := 0) true envWord.1 rfl parent rfl rfl
      (c.slots unset (word idx) unset dead dead dead unset unset) (c.tags .none .none)
    rw [show tbReadValTags id (0 : UInt64).toNat accessor v mid.memTags = tv from envWord.2] at a
    exact a

end Removals

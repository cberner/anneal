-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetLoan

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

open Search (Grows)
open Anneal.MirWp.ReadTree

open Anneal.MirSymExec.V2
open Anneal.MirSymExec.V2.ProgramExec (Restored stackAlloc extend)

structure Context (a : Arguments) (base : StateTb) (fmt : Layout) (raw : Bytes) (n : Nat)
    (parent child : TbTagVal) (bs : List AllocByte) : Prop where
  safe : Restorable a base base
  src : Source base a.handle fmt raw n
  resident : Search.Caller.Resident base.mem a.q (a.n.toNat * 8)
  parent : Ref base indicesTy a.slice parent
  child : Ref base accessorStruct a.handle child
  size : bs.length = 8

/-- At every iteration the cursor describes exactly the unread suffix
of the removal slice. The closure can be borrowed again at its root. -/
structure Position (a : Arguments) (base : StateTb) (n : Nat)
    (child : TbTagVal) (bs : List AllocByte) (s : StateTb) (i : Nat) (tail : List Nat) : Prop where
  snapshot : Snapshot a base child bs s
  owns : Exclusive.Owns s base.mem.nextAllocId base.nextTag
  frames : s.tbState.frames = base.tbState.frames
  unread : Buffer base.mem a.q i tail
  bounds : Every (fun j => j < n) tail

variable {a : Arguments} {base s u : StateTb} {parent child : TbTagVal} {bs : List AllocByte}
  {fmt : Layout} {raw : Bytes} {n i j : Nat} {tail : List Nat}

theorem Position.current (ctx : Context a base fmt raw n parent child bs)
    (pos : Position a base n child bs s i (j :: tail)) :
    ∃ item id, ptrAdvanceElem s.mem 8 a.q i = .ok item ∧
      a.q.allocId = some id ∧ item.allocId = some id ∧ item.width = a.q.width ∧
      base.mem.nextAllocId ≠ id ∧ Stored base.mem id item.offsetBytes.toNat unsigned (usize j) ∧
      Buffer base.mem a.q (i+1) tail := by
  let ⟨item,id,step,alloc,ptr,width,data,rest⟩ := pos.unread.next
  let ⟨x,refs,_⟩ := data
  refine ⟨item,id,?_,alloc,ptr,width,?_,data,rest⟩
  · have same : ptrAdvanceElem s.mem 8 a.q i = ptrAdvanceElem base.mem 8 a.q i := by
      change ptrAddInMem s.mem 8 a.q i = ptrAddInMem base.mem 8 a.q i
      dsimp only [ptrAddInMem]
      rw [alloc]
      dsimp only
      rw [pos.snapshot.grows.find refs.find,refs.find]
    exact same.trans step
  · intro eq
    have missing := ctx.safe.free
    rw [eq,refs.find] at missing
    cases missing

theorem Context.handle (ctx : Context a base fmt raw n parent child bs)
    (grow : Grows base s) : Ref s accessorStruct a.handle child :=
  (ctx.src.grow grow).ref (ctx.child.live.grow grow) ctx.child.check

private abbrev collect (id : Nat) (xs : List Nat) (p : Nat × Nat) :=
  if Nat.beq p.1 id then xs ++ [p.2] else xs

private theorem collect_tags (id : Nat) (front acc : List Nat) (tags : List (Nat × Nat)) :
    tags.foldl (collect id) (front ++ acc) =
      front ++ tags.foldl (collect id) acc := by
  induction tags generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    rw [List.foldl,List.foldl]
    have eq : collect id (front ++ acc) p = front ++ collect id acc p := by
      unfold collect
      split
      · exact List.append_assoc _ _ _
      · rfl
    rw [eq,ih]

private theorem collect_frames (id : Nat) (front acc : List Nat)
    (frames : List MiriFrameProtectors) :
    let take := fun (xs : List Nat) (f : MiriFrameProtectors) =>
      f.protectedTags.foldl (collect id) xs
    frames.foldl take (front ++ acc) = front ++ frames.foldl take acc := by
  dsimp only
  induction frames generalizing acc with
  | nil => rfl
  | cons f tail ih =>
    rw [List.foldl,List.foldl]
    rw [collect_tags,ih]

theorem Context.quiet (ctx : Context a base fmt raw n parent child bs) :
    Exclusive.Quiet base.mem.nextAllocId base.tbState.frames := by
  intro xs
  have empty := ctx.safe.safe.clear base.mem.nextAllocId (Nat.le_refl _)
  have h := collect_frames base.mem.nextAllocId xs [] base.tbState.frames
  rw [List.append_nil] at h
  exact h.trans ((congrArg (fun ys => xs ++ ys) empty).trans (List.append_nil _))

end Removals

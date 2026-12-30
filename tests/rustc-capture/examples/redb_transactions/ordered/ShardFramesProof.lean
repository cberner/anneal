-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ShardFramesClient
import ReaderFramesProof
import OwnershipProof

namespace MVCC.ShardFrames
open TypedCalls Shards ReaderFrames MirEvidenceOwnershipMir

theorem read (x : State) (p : Nat) :
    Checked body_contains (lookup x p) (probe x p) false (contains x p) := by
  have link := Links.law.allOwnershipMir.link_contains
  apply checked link
  rw [link.events, lookup, miss]
  change _ = some (if marked x p then has x p else false)
  cases bit : marked x p with
  | false =>
    rw [show Slots.bit (!false) = 1 from rfl, OwnershipCode.setPaths.2.2.1,
      Option.bind_some, MirView.fold, List.foldl_append]
    have load : MirView.fold (probe x p) false (OwnershipCode.probe 1) = some false := by
      change (if Slots.bit (!marked x p) = 1 then some (marked x p) else none) = _
      rw [bit]
      rfl
    unfold MirView.fold at load
    rw [load]
    rfl
  | true =>
    rw [show Slots.bit (!true) = 0 from rfl, OwnershipCode.setPaths.2.2.2.1,
      Option.bind_some, MirView.fold, List.foldl_append]
    have load : MirView.fold (probe x p) false (OwnershipCode.probe 0) = some true := by
      change (if Slots.bit (!marked x p) = 0 then some (marked x p) else none) = _
      rw [bit]
      rfl
    unfold MirView.fold at load
    rw [load]
    rfl

theorem issued (x : State) (p : Nat) (ok : has x p = false) :
    Checked body_record (add x p) (record p) x (insert x p) := by
  have link := Links.law.allOwnershipMir.link_record
  apply checked link
  rw [link.events, add]
  have head (n : Nat) (pass : miss x p = n) :
      MirView.fold (record p) x (OwnershipCode.probe n) = some x := by
    change (if miss x p = n then some x else none) = some x
    rw [ite_eq_left pass]
  have finish (y : State) (absent : has y p = false) :
      MirView.fold (record p) y OwnershipCode.update =
        some { y with rows := fun k => if k = shard p then p :: y.rows k else y.rows k } := by
    unfold OwnershipCode.update
    simp only [MirView.fold, List.foldl_cons, List.foldl_nil, Option.bind_some,
      OwnershipCode.shardAt, Flow.locked, Flow.unwrap, Flow.derefMut, record, absent]
    rfl
  unfold MirView.fold at head finish
  cases bit : marked x p with
  | false =>
    have pass : miss x p = 1 := by rw [miss, bit]; rfl
    rw [pass, OwnershipCode.setPaths.1, Option.bind_some, MirView.fold, List.foldl_append,
      List.foldl_append, head _ pass]
    exact finish { x with filter := flag x.filter (hash p) } ok
  | true =>
    have pass : miss x p = 0 := by rw [miss, bit]; rfl
    have eq : flag x.filter (hash p) = x.filter := ite_eq_left bit
    rw [pass, OwnershipCode.setPaths.2.1, Option.bind_some, MirView.fold,
      List.foldl_append, head _ pass]
    unfold Shards.insert
    rw [eq]
    exact finish x ok

theorem law : Law := by
  intro x p
  refine ⟨read x p, checked Links.law.allOwnershipMir.link_forget ?_, issued x p, ?_⟩
  · rw [Links.law.allOwnershipMir.link_forget.events, OwnershipCode.setPaths.2.2.2.2]
    rfl
  · intro l m
    have eq : (remove x p).1 = true ↔ p ∈ l.members := by
      change has x p = true ↔ _
      rw [m.shardHas, List.contains_iff_mem]
    exact ⟨Bool.eq_iff_iff.mpr ((m.exactHit p).trans eq.symm), eq⟩

end MVCC.ShardFrames

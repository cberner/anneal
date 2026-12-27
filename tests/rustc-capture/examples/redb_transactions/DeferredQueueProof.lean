-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredQueue
import HandoffProof

namespace MVCC.Reclaim.DeferredQueue

theorem decoded (first hit : Bool) : destination first hit = some hit := by
  cases first <;> cases hit <;> rfl

theorem selected (first : Bool) (f : Nat → Bool) (xs : List Nat) :
    select first f xs = some (xs.filter f) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [select, decoded, ih, List.filter_cons]
    cases f p <;> rfl

variable {q : DeferredQueue} {base size now p : Nat}
  {d : Disk} {l : Ledger} {u : Plan} {w : Window}

theorem Source.partition (h : Source q base u d) :
    Partition q u d (test base u d) := by
  let f := test base u d
  have after : ∀ p, p ∈ q.callbacks ↔
      (p ∈ q.initial ∧ f p = false) ∨ p ∈ q.added := by
    intro p
    rw [h.order.mem_iff, List.mem_append, waiting, List.mem_filter, Bool.not_eq_true']
  let ⟨early, late, separate⟩ := List.nodup_append.mp h.once
  have loop : q.callbacks.Nodup := by
    apply h.order.nodup_iff.mpr
    exact List.nodup_append.mpr ⟨List.Pairwise.filter _ early, late,
      fun p hp => separate p (List.mem_filter.mp hp).1⟩
  refine ⟨?_, List.nodup_append.mpr ⟨List.Pairwise.filter _ early,
    List.Pairwise.filter _ loop, ?_⟩, List.Pairwise.filter _ loop, ?_⟩
  · rw [execute, selected, selected]
    rfl
  · intro p x r y eq
    subst r
    let ⟨m, yes⟩ := List.mem_filter.mp x
    cases (after p).mp (List.mem_filter.mp y).1 with
    | inl no => exact Bool.noConfusion (yes.symm.trans no.2)
    | inr added => exact separate p m p added rfl
  · intro p
    rw [← h.list, direct, saved, List.mem_append, List.mem_append,
      List.mem_filter, List.mem_filter, List.mem_filter, after]
    change ((p ∈ q.initial ∧ f p = true) ∨
        (((p ∈ q.initial ∧ f p = false) ∨ p ∈ q.added) ∧ f p = true) ↔
        (p ∈ q.initial ∨ p ∈ q.added) ∧ f p = true) ∧ _
    cases hit : test base u d p <;> simp [f, hit]

theorem published (h : Issuable now u d l) (row : SystemRow u d p) (base : Nat) :
    ∃ a, (u.install d l).journal p = some a ∧ a.family = .system ∧
      a.retired = some (u.key p) ∧ test base u d p = decide (base < a.born) := by
  let ⟨retired, a, src, family⟩ := row
  refine ⟨u.update p a, ?_, family, by simp [Plan.update, retired], ?_⟩
  · cases src with
    | inl old => exact h.old old
    | inr moved =>
      have owned := (h.transferred p a moved).1
      simp [member owned, Plan.member, retired, moved]
  · cases src with
    | inl old => rw [test, old]; rfl
    | inr moved =>
      have free := (h.privatePages _ (h.transferred p a moved).1).2
      rw [test, free, moved]
      rfl

theorem Source.delivered (h : Source q w.durable u d)
    (inv : Inventory size now d) (issue : Issuable now u d l)
    (ready : Ready w) (head : w.latest = u.id) : Delivered w size q u d l := by
  let f := test w.durable u d
  let paths := h.partition
  have run : Drain w (.direct .deferred) (u.install d l) (q.direct f)
      ((q.direct f).foldl release (u.install d l)) := by
    apply drainable paths.2.1
    intro p inVec
    let ⟨row, yes⟩ := ((paths.2.2.2 p).1.mp inVec)
    let ⟨a, entry, system, key, checked⟩ := published issue row w.durable
    exact ⟨a, entry, u.key p, key, system, head.symm,
      volatile.mpr (of_decide_eq_true (checked.symm.trans yes))⟩
  have inventory : Inventory size w.latest (u.install d l) :=
    head.symm ▸ issue.records inv
  have safe := run.safe ready inventory
  refine ⟨paths, run, safe, ?_⟩
  intro p stored
  let ⟨row, no⟩ := (paths.2.2.2 p).2.mp stored
  have kept : p ∉ q.direct f := fun hit =>
    Bool.noConfusion (((paths.2.2.2 p).1.mp hit).2.symm.trans no)
  let ⟨a, entry, system, key, checked⟩ := published issue row w.durable
  refine ⟨kept, a, (safe.2.2.2.1 p kept).1.trans entry, system, key, ?_, later key⟩
  intro next scan tx newer deferred pick
  let ⟨_, _, _, claim⟩ := pick
  rw [deferred] at claim
  have lt := Nat.lt_of_le_of_lt newer (volatile.mp claim)
  exact Bool.noConfusion ((decide_eq_true lt).symm.trans (checked.symm.trans no))

theorem law : Law :=
  ⟨decoded, fun _ _ _ _ _ _ _ inv issue h => h.delivered inv issue⟩

end MVCC.Reclaim.DeferredQueue

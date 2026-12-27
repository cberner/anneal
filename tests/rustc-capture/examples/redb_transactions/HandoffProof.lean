-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Handoff
import RetirementProof
import RepairCodeProof

namespace MVCC.Reclaim
open RepairCode

theorem rounds (id : Nat) (last : List Nat) (rs : List Retry) :
    saveRounds id last rs = some ((batches last rs).map fun p => (id, p)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [saveRounds, batches, ih, List.map_append]
    rfl

theorem routed (q : Queues) (id : Nat) : q.routed id := by
  cases q with
  | mk repair direct =>
    cases repair with
    | disabled | damaged => exact ⟨True.intro, rfl⟩
    | snapshot last rs =>
      refine ⟨attempts last rs, ?_⟩
      change (saveRounds id last rs).bind (fun stored => some (stored, direct)) = _
      rw [rounds]
      rfl

variable {q : Queues} {size now p : Nat} {w : Window} {u : Plan} {d : Disk}
  {l : Ledger} {a : Allocation}

theorem SystemRow.published (row : SystemRow u d p) (h : Issuable now u d l) :
    ∃ a, (u.install d l).journal p = some a ∧ a.family = .system ∧
      a.retired = some (u.key p) := by
  let ⟨release, a, entry, family⟩ := row
  refine ⟨u.update p a, ?_, family, by simp [Plan.update, release]⟩
  cases entry with
  | inl present => exact h.old present
  | inr taken =>
    have owned := (h.transferred p a taken).1
    simp [member owned, Plan.member, release, taken]

theorem drainable {xs : List Nat} {m : Method} (once : xs.Nodup)
    (all : ∀ p, p ∈ xs → ∃ a, d.journal p = some a ∧
      Selected w m a) :
    Drain w m d xs (xs.foldl release d) := by
  induction xs generalizing d with
  | nil => exact .done
  | cons p xs ih =>
    let ⟨fresh, rest⟩ := List.nodup_cons.mp once
    let ⟨a, entry, pick⟩ := all p (.head _)
    have available : ∀ q, q ∈ xs → ∃ b, (release d p).journal q = some b ∧
        Selected w m b := by
      intro q inTail
      have ne : q ≠ p := fun eq => fresh (eq ▸ inTail)
      let ⟨b, present, hit⟩ := all q (.tail _ inTail)
      exact ⟨b, (erase_other _ ne).trans present, hit⟩
    exact .step entry pick (ih rest available)

theorem later {k : Key} (retired : a.retired = some k) (w : Window)
    (tx : Nat) (present : Nat → Nat → Prop) :
    Selected w (.queued ⟨.durable tx, present⟩) a ↔ Allows w.pins tx k.id := by
  have allowed := (bounds w present k tx a.family).1
  constructor
  · intro selected
    let ⟨key, hit, eligible, _⟩ := selected
    have eq := Option.some.inj (hit.symm.trans retired)
    subst key
    exact allowed.mp eligible
  · intro valid
    exact ⟨k, retired, allowed.mpr valid, True.intro⟩

theorem Handoff.delivered (queues : Handoff q u d)
    (inv : Inventory size now d) (h : Issuable now u d l)
    (ready : Ready w) (head : w.latest = u.id) (sync : w.durable = w.latest) :
    Delivered w size q u (u.install d l) := by
  let ⟨_, unique, apart⟩ := List.pairwise_append.mp queues.once
  refine ⟨routed _ _, drainable unique ?_, ?_⟩
  · intro p direct
    have row := (queues.list p).mp (List.mem_append.mpr (.inr direct))
    let ⟨a, entry, system, key⟩ := row.published h
    exact ⟨a, entry, u.key p, key, system, head.symm, sync⟩
  · intro t run
    have inventory : Inventory size w.latest (u.install d l) := head.symm ▸ h.records inv
    have result := run.safe ready inventory
    refine ⟨result, ?_⟩
    intro p stored
    have kept : p ∉ q.direct := fun m => apart p stored p m rfl
    have row := (queues.list p).mp (List.mem_append.mpr (.inl stored))
    let ⟨a, entry, system, key⟩ := row.published h
    exact ⟨kept, a, (result.2.2.2.1 p kept).1.trans entry, system, key, later key⟩

theorem handoff : HandoffLaw :=
  ⟨routed, fun _ _ _ _ _ _ _ inv h q => q.delivered inv h⟩

end MVCC.Reclaim

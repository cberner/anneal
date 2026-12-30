-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderCallsProof
import ReaderCountsClient
import ReaderProof

namespace MVCC.ReaderCounts

open Readers

theorem down (n : Nat) : decrement (n + 1) = some n := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold decrement
    rw [ite_eq_right (fun h => Nat.succ_ne_zero n (Nat.succ.inj h))]
    rfl

theorem both (n : Nat) : compensate n = some n ∧ decrement (n + 1) = some n := by
  refine ⟨?_, down n⟩
  unfold compensate
  rw [Links.law.allTxReadMir.link_addRef.events, ReadCode.references.2.2.1]
  change (decrement (n + 1)).bind (fun m => some m) = _
  rw [down]
  rfl

theorem up (n k : Nat) : add k (n + k) = some (n + k + 1) := by
  have active : ReadCode.activeLocks (n + k + 1) k = some (n + 1) := by
    rw [Nat.add_right_comm n k 1]
    exact ReadCode.lockCount.2.1 _ _
  unfold add
  rw [active, Option.bind_some]
  cases n with
  | zero => rfl
  | succ n =>
    rw [ite_eq_right (fun h => Nat.succ_ne_zero n (Nat.succ.inj h))]
    rfl

theorem removed (n k : Nat) : remove k (n + k + 1) = some (n + k) := by
  unfold remove
  rw [ReadCode.previous, Option.bind_some, ReadCode.lockCount.2.1]
  cases n with
  | zero =>
    rw [Option.bind_some, ite_eq_left rfl, Links.law.allTxReadMir.link_removeRef.events,
      ReadCode.references.2.2.2.2.2.2]
    change ((((decrement (0 + k + 1)).bind (fun m => some m)).bind
      (fun m => some m)).bind (fun m => some m)).bind (fun m => some m) = _
    rw [down]
    rfl
  | succ n =>
    rw [Option.bind_some, ite_eq_right (Nat.succ_ne_zero n),
      Links.law.allTxReadMir.link_removeRef.events, ReadCode.references.2.2.2.2.2.1]
    change (((decrement (n + 1 + k + 1)).bind (fun m => some m)).bind
      (fun m => some m)).bind (fun m => some m) = _
    rw [down]
    rfl

theorem lastCount (n k : Nat) : last k (n + k + 1) = some (n + k) := by
  change ((remove k (n + k + 1)).bind (fun m => some m)).bind (fun m => some m) = _
  rw [removed]
  rfl

variable {M : Type} {r t : Readers M} {i id : Nat}
  {g : Registration M} {h : Handle}

theorem present_get (n : Nat) : (present n).getD 0 = n := by
  cases n <;> rfl

theorem same (p : Other) (eq : ∀ id, count t id = count r id) :
    live t p = live r p := by
  funext k
  unfold live total
  rw [eq]

theorem oneKey (p : Other) (others : OtherIds r t id) (op : Nat → Option Nat)
    (atId : op (total r p id) = some (total t p id)) :
    atKey (live r p) id op = some (live t p) := by
  unfold atKey live
  rw [present_get, atId, Option.map_some]
  apply congrArg some
  funext k
  cases Nat.decEq k id with
  | isTrue h =>
    subst k
    rw [ite_eq_left rfl]
  | isFalse ne =>
    rw [ite_eq_right ne]
    unfold total
    rw [others k ne]

theorem takePin (p : Other) (others : OtherIds r t id)
    (eq : count t id = count r id + 1) :
    pin p id (live r p) = some (live t p) := by
  apply oneKey p others
  unfold total
  rw [eq, Nat.succ_add, Nat.succ_add]
  exact up _ _

theorem givePin (p : Other) (others : OtherIds r t id)
    (eq : count r id = count t id + 1) :
    unpin p id (live r p) = some (live t p) := by
  apply oneKey p others
  unfold total
  rw [eq, Nat.succ_add, Nat.succ_add]
  exact lastCount _ _

theorem acquired (p : Other) (hr : Valid r) (s : Snapshot M) : Acquires r p s := by
  have counts := (installed hr s).2.2.2.2
  have added := takePin p counts.2.1 counts.1.1
  refine ⟨added, ?_⟩
  rw [added, Option.bind_some]
  exact givePin p (fun k h => (counts.2.1 k h).symm) counts.1.1

theorem sum (x : Handle) (xs : List Handle) :
    strong (x :: xs) = strong xs + strong [x] := by
  dsimp only [strong]
  rw [Nat.zero_add]

theorem splitOwners (xs : List Handle)
    (distinct : xs.Pairwise (fun a b => a.name ≠ b.name)) (mem : h ∈ xs) :
    strong xs = strong (xs.filter (fun x => x.name != h.name)) + strong [h] := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    let ⟨head, tail⟩ := List.pairwise_cons.mp distinct
    cases mem with
    | head =>
      rw [List.filter_cons_of_neg (p := fun a : Handle => a.name != h.name)
          (a := h) (fun e => bne_iff_ne.mp e rfl),
        (List.filter_eq_self (p := fun a : Handle => a.name != h.name) (l := xs)).mpr
          (fun a ha => bne_iff_ne.mpr (Ne.symm (head a ha)))]
      exact sum _ _
    | tail _ ha =>
      rw [List.filter_cons_of_pos (p := fun a : Handle => a.name != h.name)
          (a := x) (bne_iff_ne.mpr (head h ha)),
        sum x xs, sum x (xs.filter (fun a => a.name != h.name)),
        ih tail ha, Nat.add_right_comm]

theorem strongNonempty (x : Handle) (xs : List Handle) :
    strong (x :: xs) ≠ 0 := by
  cases x with
  | mk name k => cases k <;> exact Nat.succ_ne_zero _

theorem finalOwner (eq : strong g.users = strong (rest g h) + strong [h]) :
    dropOwners g h = if (rest g h).isEmpty then 1 else 0 := by
  unfold dropOwners
  rw [eq]
  cases rest g h with
  | nil =>
    rw [strong, Nat.zero_add, ite_eq_left rfl]
    rfl
  | cons x xs =>
    have ne : strong (x :: xs) + strong [h] ≠ strong [h] := by
      intro e
      exact strongNonempty x xs
        (Nat.add_right_cancel (e.trans (Nat.zero_add (strong [h])).symm))
    rw [ite_eq_right ne]
    rfl

theorem releaseGuard (p : Other) (hr : Valid r) (here : r.active i = some g)
    (mem : h ∈ g.users) : Releases r p i g h := by
  have releasedAll := released hr here h
  have split := splitOwners g.users (hr i g here).2.2.1 mem
  have final := finalOwner (g := g) (h := h) split
  refine ⟨releasedAll, split, final, ?_⟩
  have others := releasedAll.2.2.2.2.1
  have counts := releasedAll.2.2.2.2.2
  unfold drop
  rw [final]
  cases e : (rest g h).isEmpty with
  | true =>
    rw [ite_eq_left e] at counts
    exact givePin p others counts.2.1
  | false =>
    rw [ite_eq_right (by rw [e]; decide)] at counts
    have unchanged : ∀ id, count (release r i g h) id = count r id := by
      intro id
      cases Nat.decEq id g.snap.id with
      | isTrue eq => rw [eq, counts.2]
      | isFalse ne => exact others id ne
    exact congrArg some (same p unchanged).symm

theorem law : Law := by
  refine ⟨both, fun n k => ⟨up n k, lastCount n k⟩, ?_⟩
  intro M r p hr
  refine ⟨acquired p hr, ?_⟩
  intro i g h here mem
  refine ⟨releaseGuard p hr here mem, ?_, ?_⟩
  · intro k _
    have a := attached hr here k
    exact ⟨a, same p a.2.2.2.2, sum _ _⟩
  · intro op _
    have got := delivered hr here op
    exact ⟨got, same p got.2.counts⟩

end MVCC.ReaderCounts

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LivePinsClient
import SaveCodeProof
import ReaderCountsProof
import PinProof

namespace MVCC.LivePins
open Reclaim ReaderCounts

variable {M : Type}

theorem positive (ps : List (Savepoint M)) (id : Nat) :
    0 < saved id false ps ∨ 0 < saved id true ps ↔
      id ∈ (ps.map Savepoint.snap).map Snapshot.id := by
  induction ps with
  | nil => simp [saved]
  | cons p ps ih =>
    rw [List.map_cons, List.map_cons, List.mem_cons, ← ih]
    cases Nat.decEq p.snap.id id with
    | isTrue eq =>
      subst id
      cases hp : p.persistent <;> simp [saved, hp]
    | isFalse ne => simp [saved, ne, Ne.symm ne]

theorem ancestors (keys : List Nat) (id base : Nat) :
    0 < (if id = base then keys.length else 0) ↔
      id ∈ keys.map (fun _ => base) := by
  cases Nat.decEq id base with
  | isTrue eq => subst id; cases keys <;> simp
  | isFalse ne => simp [ne, Ne.symm ne]

theorem sumPos {m n : Nat} : 0 < m + n ↔ 0 < m ∨ 0 < n := by
  cases n with
  | zero => simp
  | succ n => exact ⟨fun _ => .inr (Nat.zero_lt_succ n),
      fun _ => Nat.zero_lt_succ _⟩

theorem support (r : Readers M) (s : Saves M) (base : Nat)
    (keys : List Nat) (id : Nat) :
    refs r s base keys id ≠ none ↔
      id ∈ r.keys ++ s.pins.map Snapshot.id ++ keys.map (fun _ => base) := by
  have pos (n : Nat) : present n ≠ none ↔ 0 < n := by cases n <;> simp [present]
  unfold refs live total other
  dsimp only
  rw [pos, Nat.add_assoc, Nat.add_assoc, Nat.add_comm
    (if id = base then keys.length else 0), ← Nat.add_assoc (saved id false _),
    sumPos, sumPos, sumPos, positive, ancestors,
    ← (show id ∈ r.keys ↔ 0 < r.count id from Readers.positive _ _ _), List.mem_append, List.mem_append, or_assoc]
  rfl

theorem newCount (s : Saves M) (base : Nat) (keys : List Nat)
    (v : Snapshot M) (own : Bool) (r : Readers M) :
    let old := other s base keys
    let updated := other (s.add v own) base keys
    total r updated v.id = total r old v.id + 1 ∧
      updated.active v.id = old.active v.id + if own then 0 else 1 := by
  cases own <;>
    simp [total, other, Saves.add, Saves.fresh, saved, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem create (r : Readers M) (s : Saves M) (base : Nat) (keys : List Nat)
    (v : Snapshot M) (own : Bool) :
    let old := other s base keys
    let updated := other (s.add v own) base keys
    pin old v.id (refs r s base keys) = some (refs r (s.add v own) base keys) ∧
    ReadCode.activeLocks (total r updated v.id) (updated.persistent v.id) =
      some (r.count v.id + old.active v.id + if own then 0 else 1) := by
  intro old updated
  have counts := newCount s base keys v own r
  constructor
  · change atKey (live r old) v.id (add (old.persistent v.id)) = some (live r updated)
    unfold atKey live
    have inserted : add (old.persistent v.id) (total r old v.id) =
        some (total r updated v.id) := by
      rw [counts.1]
      exact up _ _
    rw [present_get, inserted, Option.map_some]
    apply congrArg some
    funext i
    cases Nat.decEq i v.id with
    | isTrue eq => subst i; rw [ite_eq_left rfl]
    | isFalse ne =>
      rw [ite_eq_right ne]
      simp [total, updated, old, other, Saves.add, Saves.fresh, saved, Ne.symm ne]
  · rw [total, ReadCode.lockCount.2.1, counts.2, Nat.add_assoc]

theorem partition (ps : List (Savepoint M)) (keep : Savepoint M → Bool)
    (id : Nat) (own : Bool) :
    saved id own ps = saved id own (ps.filter keep) +
      saved id own (ps.filter fun p => !(keep p)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases hk : keep p <;>
      simp only [List.filter_cons, hk, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false, saved]
    · split <;> rw [ih] <;> simp only [Nat.add_assoc]
    · split <;> rw [ih] <;> simp only [Nat.add_right_comm]

theorem unchanged (ps : List (Savepoint M)) (keep : Savepoint M → Bool)
    (id : Nat) (own : Bool) (stays : ∀ p, p.persistent = own → keep p = true) :
    saved id own (ps.filter keep) = saved id own ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases hk : keep p with
    | true => rw [List.filter_cons_of_pos hk, saved, saved, ih]
    | false =>
      rw [List.filter_cons_of_neg (by rw [hk]; decide), saved,
        ite_eq_right (fun h => Bool.false_ne_true (hk.symm.trans (stays p h.2))), ih]

theorem finish (s : Saves M) (commit : Bool) (ps : List (Savepoint M))
    (id : Nat) (own : Bool) :
    saved id own (ps.map (s.finish commit)) = saved id own ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, saved, saved, ih]
    rfl

theorem activeDrops (n k gone : Nat) :
    ephemeral k gone (n + gone + k) = some (n + k) := by
  induction gone with
  | zero => rfl
  | succ d ih =>
    rw [ephemeral, ← Nat.add_assoc n, Nat.add_right_comm (n + d) 1 k,
      lastCount, Option.bind_some]
    exact ih

theorem dbDrops (n k gone : Nat) :
    permanent gone (n + k + gone) (k + gone) = some (n + k, k) := by
  induction gone with
  | zero => rfl
  | succ d ih =>
    rw [permanent, ← Nat.add_assoc (n + k), down, Option.bind_some,
      ← Nat.add_assoc k, ReadCode.previous, Option.bind_some]
    exact ih

theorem release (r : Readers M) (base : Nat) (keys : List Nat) (s : Saves M) :
    Released r base keys s := by
  constructor
  · intro name id t gone after
    let keep := fun p : Savepoint M => p.persistent || p.name != name
    have fixed : after.persistent id = (other s base keys).persistent id :=
      unchanged s.live keep id true (fun p eq => by simp [keep, eq])
    have a : (other s base keys).active id =
        after.active id + saved id false gone := by
      change saved id false s.live + _ = (saved id false (s.live.filter keep) + _) + _
      rw [partition s.live keep, Nat.add_right_comm]
    refine ⟨fixed, ?_⟩
    unfold total
    rw [a, ← Nat.add_assoc, ← fixed]
    exact activeDrops _ _ _
  · intro commit id t gone after
    have fixed : after.active id = (other s base keys).active id := by
      change saved id false ((s.live.filter _).map (s.finish commit)) + _ =
        saved id false s.live + _
      rw [finish, unchanged _ _ _ _ (fun p eq => by simp [Saves.kept, eq])]
    have k : (other s base keys).persistent id =
        after.persistent id + saved id true gone := by
      change saved id true s.live = saved id true
        ((s.live.filter _).map (s.finish commit)) + _
      rw [finish]
      exact partition _ _ _ _
    refine ⟨fixed, ?_⟩
    unfold total
    rw [k, ← Nat.add_assoc, ← fixed]
    exact dbDrops _ _ _

theorem law : Law := by
  refine ⟨SaveCode.pins, SaveCode.drop, ?_⟩
  intro M r s base keys work others active k pending
  refine ⟨?_, create r s base keys, release r base keys s, support r s base keys⟩
  dsimp only [total, others, other, pending, WriterPins.initial, active, k]
  rw [ite_eq_left rfl, ← Nat.add_assoc, Nat.add_right_comm]

end MVCC.LivePins

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Pins
import WorkProof
import CommitProof

namespace MVCC.Reclaim
variable {M : Type}

namespace Saves
variable {s : Saves M} {p q : Savepoint M} {x : Snapshot M}

theorem empty_ordered : (empty (M := M)).Ordered :=
  ⟨fun _ h => (by cases h), .nil⟩

theorem Ordered.add (h : Ordered s) (maximal : ∀ p, p ∈ s.live → p.snap.id ≤ x.id)
    (own : Bool) : (s.add x own).Ordered := by
  refine ⟨?_, List.pairwise_cons.mpr ⟨?_, h.2⟩⟩
  · intro q m
    cases m with
    | head => exact Nat.lt_succ_self _
    | tail _ old => exact Nat.lt_succ_of_lt (h.1 _ old)
  · intro q m
    exact ⟨h.1 _ m, maximal q m⟩

theorem drop_mem {n : Nat} :
    p ∈ (s.drop n).live ↔ p ∈ s.live ∧ (p.persistent = true ∨ p.name ≠ n) := by
  simp only [drop, List.mem_filter, Bool.or_eq_true, bne_iff_ne]

theorem Ordered.drop (h : Ordered s) (n : Nat) : (s.drop n).Ordered :=
  ⟨fun _ m => h.1 _ (drop_mem.mp m).1, List.Pairwise.filter _ h.2⟩

theorem invalidate (s : Saves M) (p : Savepoint M)
    (live : q ∈ s.live) (later : p.name < q.name) :
    ¬(s.restore p).Usable q := by
  intro ok
  apply ok.2.2
  apply List.mem_append.mpr
  exact .inl (List.mem_map.mpr ⟨q, List.mem_filter.mpr
    ⟨live, Bool.and_eq_true_iff.mpr ⟨ok.2.1, decide_eq_true later⟩⟩, rfl⟩)

theorem settle_mem (s : Saves M) (b : Bool) (p : Savepoint M) :
    p ∈ (s.settle b).live ↔ ∃ q, q ∈ s.live ∧ s.kept b q = true ∧
      s.finish b q = p := by
  simp only [settle, List.mem_map, List.mem_filter, and_assoc]

theorem Ordered.settle (h : Ordered s) (b : Bool) : (s.settle b).Ordered := by
  refine ⟨?_, List.Pairwise.map _ (fun _ _ old => old) (List.Pairwise.filter _ h.2)⟩
  intro p m
  let ⟨q, mem, _, eq⟩ := (settle_mem s b p).mp m
  subst p
  exact h.1 q mem

theorem holds_add {own : Bool} {y : Snapshot M} :
    (s.add x own).Holds y ↔ y = x ∨ s.Holds y :=
  List.mem_cons

theorem holds_drop {n : Nat} (h : (s.drop n).Holds x) : s.Holds x := by
  let ⟨p, mem, eq⟩ := List.mem_map.mp h
  exact List.mem_map.mpr ⟨p, (drop_mem.mp mem).1, eq⟩

theorem holds_settle {b : Bool} (h : (s.settle b).Holds x) : s.Holds x := by
  let ⟨p, mem, eq⟩ := List.mem_map.mp h
  let ⟨q, live, _, same⟩ := (settle_mem s b p).mp mem
  subst p
  exact List.mem_map.mpr ⟨q, live, eq⟩

theorem Usable.holds (h : s.Usable p) : s.Holds p.snap :=
  List.mem_map.mpr ⟨p, h.1, rfl⟩

theorem first_registered (ps : List (Savepoint M)) (order : ps.Pairwise newer) :
    (ps = [] ∧ oldest ps = none) ∨
    ∃ p, p ∈ ps ∧ oldest ps = some p ∧
      ∀ q, q ∈ ps → p.name ≤ q.name ∧ p.snap.id ≤ q.snap.id := by
  induction ps with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons x xs ih =>
    let ⟨before, rest⟩ := List.pairwise_cons.mp order
    cases ih rest with
    | inl empty =>
      have eq := empty.1
      subst xs
      refine .inr ⟨x, .head _, rfl, ?_⟩
      intro q m
      have same := (List.mem_cons.mp m).resolve_right List.not_mem_nil
      subst q
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | inr old =>
      let ⟨p, m, eq, minimal⟩ := old
      refine .inr ⟨p, .tail _ m, ?_, ?_⟩
      · rw [oldest, eq]
      · intro q mem
        cases List.mem_cons.mp mem with
        | inl same =>
          subst q
          exact ⟨Nat.le_of_lt (before p m).1, (before p m).2⟩
        | inr inTail => exact minimal q inTail

theorem Ordered.effects (h : Ordered s) : s.Effects := by
  refine ⟨fun _ own maximal => ⟨h.add maximal own, rfl⟩,
    fun n => ⟨h.drop n, fun _ => drop_mem⟩, fun _ => rfl,
    fun _ => ⟨rfl, fun _ => invalidate _ _⟩, fun b => ⟨h.settle b, settle_mem s b⟩,
    ?_⟩
  cases first_registered s.survivors (List.Pairwise.filter _ h.2) with
  | inl e => exact .inl ⟨e.1, by rw [horizon, e.2]⟩
  | inr nonempty =>
    let ⟨p, m, e, least⟩ := nonempty
    exact .inr ⟨p, m, (by rw [horizon, e]), least⟩

end Saves

variable {db : Database M} {t : Tracker M} {s : Snapshot M}

theorem Pending.fresh {base now id keys} (old : Pending base now keys)
    (lt : now < id) : id ∉ keys :=
  fun mem => Nat.not_le.mpr lt (old.bounds _ mem).2

theorem Pending.insert {base now id keys} (old : Pending base now keys)
    (le : base ≤ now) (lt : now < id) : Pending base id (id :: keys) := by
  refine ⟨List.nodup_cons.mpr ⟨old.fresh lt, old.unique⟩, ?_⟩
  intro i mem
  cases List.mem_cons.mp mem with
  | inl eq =>
    subst i
    exact ⟨Nat.lt_of_le_of_lt le lt, Nat.le_refl id⟩
  | inr m =>
    have h := old.bounds i m
    exact ⟨h.1, Nat.le_trans h.2 (Nat.le_of_lt lt)⟩

theorem oneMore (n k : Nat) : pinOnce k (n + k) = some (n + k + 1) := by
  rw [pinOnce, ReadCode.lockCount.2.1]
  cases n with
  | zero => exact (ReadCode.counter _).2.1
  | succ m => exact (ReadCode.counter _).1

theorem oneLess (base n k : Nat) (xs : List Nat) :
    releasePins base k (n + k + 1) (base :: xs) = releasePins base k (n + k) xs := by
  rw [releasePins, ite_eq_left rfl, ReadCode.previous, Option.bind_some]
  rw [ReadCode.lockCount.2.1, Option.bind_some]
  cases n with
  | zero =>
    rw [ite_eq_left rfl, (ReadCode.counter _).2.2.2.2.2]
    rfl
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), (ReadCode.counter _).2.2.2.2.1]
    rfl

theorem clearPins (base n k : Nat) (keys : List Nat) :
    releasePins base k (n + k + keys.length) ((rows base keys).map Prod.snd) =
      some (n + k) := by
  induction keys with
  | nil => rfl
  | cons i rest ih =>
    change releasePins base k (n + k + rest.length + 1)
      (base :: (rows base rest).map Prod.snd) = _
    have eq : n + k + rest.length = n + rest.length + k := Nat.add_right_comm _ _ _
    rw [eq, oneLess, ← eq]
    exact ih

theorem trackerLaw : TrackerLaw := by
  intro M t base now id old le lt more done
  refine ⟨old.fresh lt, old.insert le lt, ⟨List.nodup_nil, ?_⟩, rfl, ?_, ?_⟩
  · intro _ mem
    cases mem
  · rw [CommitCode.tracking.2.2.1]
    cases more <;> rfl
  · intro n k
    constructor
    · rw [Nat.add_right_comm n k t.pending.length]
      exact oneMore _ _
    · rw [CommitCode.tracking.2.2.2]
      exact clearPins _ _ _ _

theorem witnesses (valid : db.readers.Valid) (t : Tracker M) (id : Nat) :
    id ∈ (t.window db).refs ↔ ∃ s, Witness db t s ∧ s.id = id := by
  change id ∈ db.readers.keys ++ t.saves.pins.map Snapshot.id ↔ _
  rw [List.mem_append, (Readers.accounted valid id).2, List.mem_map]
  constructor
  · intro h
    cases h with
    | inl ref =>
      let ⟨x, held, eq⟩ := ref
      exact ⟨x, .inl held, eq⟩
    | inr ref =>
      let ⟨x, held, eq⟩ := ref
      exact ⟨x, .inr held, eq⟩
  · intro h
    let ⟨x, ref, eq⟩ := h
    exact ref.elim (fun read => .inl ⟨x, read, eq⟩)
      (fun saved => .inr ⟨x, saved, eq⟩)

theorem Witness.protected (h : Witness db t s) (valid : db.readers.Valid) :
    Protected (t.window db) (userView s) :=
  .inr (.inr ⟨rfl, (witnesses valid t s.id).mpr ⟨s, h, rfl⟩⟩)

theorem pinsLaw : PinsLaw := by
  intro M db t
  refine ⟨Saves.Ordered.effects, fun valid => witnesses valid t, ?_⟩
  intro size d scan xs u valid ready inv run links s ref image
  have result := (run.safe ready inv).2.2.2.2 links (userView s)
    (ref.protected valid) image
  exact ⟨result.1, result.2.1⟩

end MVCC.Reclaim

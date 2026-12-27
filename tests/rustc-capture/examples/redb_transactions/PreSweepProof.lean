-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PreSweep
import ExtractionProof
import FlushProof

namespace MVCC.Isolation.Driver
open Reclaim

variable {M : Type} {a : Api M} {x : World M} {w : Draft M} {b : Flush}
  {m : Durability} {f : Family} {rows data system : List Row}

theorem storedId (m : Durability) (f : Family) (k : Key) :
    (storedKey m f k).id = k.id := by
  cases m <;> cases f <;> rfl

theorem inRange (x : World M) (m : Durability) (f : Family) (id : Nat) :
    InRange x m f id ↔ candidate x m f id = true ∧ id < upper x m ∧
      available x.window m f id := by
  cases m <;> cases f <;>
    simp [InRange, candidate, upper, Pass.phase, high, available, cutoff]
  · exact ⟨fun ⟨⟨a, c⟩, d⟩ => ⟨decide_eq_true a, c, d⟩,
      fun ⟨a, c, d⟩ => ⟨⟨of_decide_eq_true a, c⟩, d⟩⟩
  · exact ⟨fun ⟨⟨a, c⟩, d⟩ => ⟨⟨decide_eq_true a, d⟩, c⟩,
      fun ⟨⟨a, d⟩, c⟩ => ⟨⟨of_decide_eq_true a, c⟩, d⟩⟩

-- A candidate can be processed even when none of its pages pass the
-- claim test. Deduplicate a run of pagination keys, not the two tables.
theorem idsMem (group : Bool) (hi id : Nat) (rs : List Row) (last : Option Nat) :
    (id ∈ reportedIds group hi last rs → ∃ r, r ∈ rs ∧ r.key.id = id ∧ id < hi) ∧
    (last ≠ some id → (∃ r, r ∈ rs ∧ r.key.id = id ∧ id < hi) →
      id ∈ reportedIds group hi last rs) := by
  induction rs generalizing last with
  | nil => simp [reportedIds]
  | cons r rs ih =>
    rw [reportedIds]
    constructor
    · intro mem
      have tail : ∀ next, id ∈ reportedIds group hi next rs →
          ∃ s, s ∈ r :: rs ∧ s.key.id = id ∧ id < hi := by
        intro next h
        let ⟨s, found, rest⟩ := (ih next).1 h
        exact ⟨s, .tail _ found, rest⟩
      split at mem
      · rename_i low
        split at mem
        · exact tail _ mem
        · cases List.mem_cons.mp mem with
          | inl same => exact ⟨r, .head _, same.symm, same ▸ low⟩
          | inr h => exact tail _ h
      · exact tail _ mem
    · rintro fresh ⟨s, mem, eq, low⟩
      cases Nat.decEq r.key.id id with
      | isTrue same =>
        rw [same, ite_eq_left low, ite_eq_right (fun h => fresh h.1)]
        exact .head _
      | isFalse ne =>
        have found := (List.mem_cons.mp mem).resolve_left
          (fun h => ne (h ▸ eq))
        have tail := fun next diff => (ih next).2 diff ⟨s, found, eq, low⟩
        split
        · have rest := tail (some r.key.id) (fun h => ne (Option.some.inj h))
          split
          · exact rest
          · exact .tail _ rest
        · exact tail _ fresh

theorem Indexed.active (idx : Indexed x m f rows) {r : Row} (mem : r ∈ rows) :
    available x.window m f r.key.id := by
  cases f with
  | system => cases m <;> exact True.intro
  | data =>
    have existsPage : ∃ p, p ∈ r.pages := by
      cases h : r.pages with
      | nil => exact False.elim (idx.shape.nonempty rfl _ mem h)
      | cons p _ => exact ⟨p, .head _⟩
    let ⟨p, found⟩ := existsPage
    let ⟨_, t, _, _, _, _, active, eq⟩ :=
      (idx.index _ p).mp ⟨r, mem, rfl, found⟩
    rw [← eq, storedId]
    exact active

theorem Indexed.processed (idx : Indexed x m f rows) (id : Nat) :
    id ∈ Driver.processed x m f rows ↔
      InRange x m f id ∧ ∃ r, r ∈ rows ∧ r.key.id = id := by
  have seen := idsMem (grouped m f) (upper x m) id (candidates x m f rows) none
  rw [inRange]
  constructor
  · intro h
    let ⟨r, mem, eq, low⟩ := seen.1 h
    let ⟨found, test⟩ := List.mem_filter.mp mem
    exact ⟨⟨eq ▸ test, low, eq ▸ idx.active found⟩, r, found, eq⟩
  · rintro ⟨⟨test, low, _⟩, r, mem, eq⟩
    exact seen.2 (fun h => by cases h)
      ⟨r, List.mem_filter.mpr ⟨mem, eq.symm ▸ test⟩, eq, low⟩

theorem Tables.reported (t : Tables x m b data system) (id : Nat) :
    id ∈ processed x m .data data ++ processed x m .system system ↔
      Reported x m b id := by
  rw [List.mem_append, t.user.processed, t.admin.processed]
  refine or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
  · constructor
    · rintro ⟨r, mem, eq⟩
      cases h : r.pages with
      | nil => exact False.elim (t.user.shape.nonempty rfl _ mem h)
      | cons p _ =>
        subst id
        exact ⟨r.key.part, p, (t.user.index _ _).mp
          ⟨r, mem, rfl, by rw [h]; exact .head _⟩⟩
    · rintro ⟨i, p, row⟩
      let ⟨r, mem, eq, _⟩ := (t.user.index _ _).mpr row
      exact ⟨r, mem, congrArg Key.id eq⟩
  · constructor
    · rintro ⟨r, mem, eq⟩
      exact ⟨_, (t.lookup _ _).mpr ⟨r, mem, eq, rfl⟩⟩
    · rintro ⟨i, present⟩
      let ⟨r, mem, eq, _⟩ := (t.lookup _ _).mp present
      exact ⟨r, mem, eq⟩

theorem parts (test : Nat → Bool) (n : Nat) :
    allParts test n = true ↔ ∀ i, i ≤ n → test i = true := by
  induction n with
  | zero => simp [allParts]
  | succ n ih =>
    rw [allParts, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨before, last⟩ i le
      cases Nat.eq_or_lt_of_le le with
      | inl eq => exact eq.symm ▸ last
      | inr lt => exact before _ (Nat.le_of_lt_succ lt)
    · exact fun h => ⟨fun i le => h i (Nat.le_succ_of_le le), h _ (Nat.le_refl _)⟩

theorem contiguousParts (lookup : ∀ id i, b.present id i ↔ HasKey rows id i)
    (k : Key) :
    consecutive rows k = true ↔ ∀ i, i ≤ k.part → b.present k.id i := by
  simp [consecutive, parts, List.any_eq_true,
    lookup, HasKey]

theorem reaches (x : World M) (m : Durability) (f : Family)
    (lookup : f = .system → ∀ id i, b.present id i ↔ HasKey rows id i)
    (k : Key) :
    eligible x.window (scan x m b) f k ↔
      InRange x m f k.id ∧ visits m f rows (storedKey m f k) = true := by
  cases m with
  | immediate =>
    rw [scan, Pass.phase, (bounds _ _ _ _ _).1]
    cases f <;> exact ⟨fun h => ⟨h, rfl⟩, And.left⟩
  | deferred =>
    rw [scan, Pass.phase, (bounds _ _ _ _ _).2.1]
    cases f with
    | data => exact ⟨fun h => ⟨h, rfl⟩, And.left⟩
    | system =>
      rw [visits, show storedKey .deferred .system k = k from rfl,
        contiguousParts (lookup rfl)]
      exact ⟨fun ⟨a, c, d⟩ => ⟨⟨a, c⟩, d⟩, fun ⟨⟨a, c⟩, d⟩ => ⟨a, c, d⟩⟩

theorem rowFilter (test : Key → Bool) (rs : List Row) (k : Key) (p : Nat) :
    Appears (rs.filter fun r => test r.key) k p ↔ Appears rs k p ∧ test k = true := by
  constructor
  · rintro ⟨r, mem, rfl, p⟩
    let ⟨found, check⟩ := List.mem_filter.mp mem
    exact ⟨⟨r, found, rfl, p⟩, check⟩
  · rintro ⟨⟨r, mem, rfl, p⟩, check⟩
    exact ⟨r, List.mem_filter.mpr ⟨mem, check⟩, rfl, p⟩

theorem Indexed.callbacks (idx : Indexed x m f rows)
    (lookup : f = .system → ∀ id i, b.present id i ↔ HasKey rows id i) (p : Nat) :
    p ∈ Driver.callbacks x m f rows ↔
      ∃ a, x.disk.journal p = some a ∧ a.family = f ∧ survives x.source.id a ∧
        Selected x.window (.queued (scan x m b)) a := by
  simp only [Driver.callbacks, candidates, List.mem_filter, collected,
    rowFilter (visits m f rows), rowFilter (fun k => candidate x m f k.id), idx.index]
  constructor
  · rintro ⟨⟨_, ⟨⟨⟨a, k, entry, fam, retired, row, active, rfl⟩, test⟩,
      visit⟩, low⟩, hit⟩
    rw [storedId] at test low
    have range := (inRange x m f k.id).mpr ⟨test, low, active⟩
    refine ⟨a, entry, fam, row, k, retired, ?_, ?_⟩
    · rw [fam]
      exact (reaches x m f lookup k).mpr ⟨range, visit⟩
    · cases m with
      | immediate => exact True.intro
      | deferred =>
        rw [claimable, entry] at hit
        exact volatile.mpr (of_decide_eq_true hit)
  · rintro ⟨a, entry, fam, row, k, retired, eligible, pending⟩
    rw [fam] at eligible
    let ⟨range, visit⟩ := (reaches x m f lookup k).mp eligible
    let ⟨test, low, active⟩ := (inRange _ _ _ _).mp range
    refine ⟨⟨storedKey m f k, ⟨⟨⟨a, k, entry, fam, retired, row, active, rfl⟩, ?_⟩,
      visit⟩, ?_⟩, ?_⟩
    · rw [storedId]; exact test
    · rw [storedId]; exact low
    · cases m with
      | immediate => rfl
      | deferred =>
        rw [claimable, entry]
        exact decide_eq_true (volatile.mp pending)

theorem Complete.coverage (full : Complete x m b) : Coverage x m b := by
  let ⟨data, system, t, pages, ids⟩ := full
  refine ⟨decoded _ _, ?_, fun id => by rw [ids]; exact t.reported id⟩
  intro p
  rw [pages, List.mem_append, t.user.callbacks (b := b) (fun h => by cases h),
    t.admin.callbacks (b := b) (fun _ => t.lookup)]
  constructor
  · rintro (⟨a, entry, _, live, pick⟩ | ⟨a, entry, _, live, pick⟩) <;>
      exact ⟨a, entry, live, pick⟩
  · rintro ⟨a, entry, live, pick⟩
    cases eq : a.family with
    | data => exact .inl ⟨a, entry, eq, live, pick⟩
    | system => exact .inr ⟨a, entry, eq, live, pick⟩

theorem Complete.swept (full : Complete x m b) (ready : Prepared a x w (.normal m) b) :
    Swept x m b := by
  have run := ready.ops.callbacks
  have removed := fun p prior => run.removed p ((full.coverage.pages p).mpr prior)
  refine ⟨full.coverage, removed, ?_⟩
  intro p a entry live pick
  have off := removed p ⟨a, run.retained p a entry, live, pick⟩
  rw [off] at entry
  cases entry

-- A restore can cancel a retirement or requeue it at the writer id.
-- Only the records that survived restore can carry an old key.
theorem carriedRow (u : Plan) (d : Disk) (l : Ledger) (p : Nat)
    (r : Allocation) (k : Key) (entry : (u.install d l).journal p = some r)
    (row : r.retired = some k) :
    k = u.key p ∨ ∃ old, d.journal p = some old ∧ old.retired = some k ∧
      survives u.base old := by
  have current : some (u.key p) = some k → k = u.key p :=
    fun eq => (Option.some.inj eq).symm
  simp only [Plan.install] at entry
  split at entry
  · simp only [Plan.member] at entry
    split at entry
    · rename_i retired
      cases h : u.adopted p with
      | none => rw [h] at entry; cases entry
      | some a =>
        rw [h, Option.map_some] at entry
        rw [← Option.some.inj entry] at row
        exact .inl (current (by simpa only [Plan.update, ite_eq_left retired] using row))
    · rw [← Option.some.inj entry] at row
      cases row
  · cases read : d.journal p with
    | none => rw [read] at entry; cases entry
    | some a =>
      rw [read, Option.map_some] at entry
      rw [← Option.some.inj entry] at row
      cases u.origin p a row with
      | inr fresh => exact .inl fresh
      | inl old =>
        simp only [Plan.update] at row
        split at row
        · exact .inl (current row)
        · unfold Plan.carry at row
          split at row
          · rename_i system
            exact .inr ⟨a, rfl, old, fun data => by cases data.symm.trans system⟩
          · split at row
            · exact .inl (current row)
            · rw [old] at row
              refine .inr ⟨a, rfl, old, ?_⟩
              intro _ t eq
              rw [← Option.some.inj (old.symm.trans eq)]
              exact (trimmed _ _).mp row

theorem beforeDrain (ps : List Nat) (d : Disk) (p : Nat) (r : Allocation)
    (entry : (ps.foldl release d).journal p = some r) : d.journal p = some r := by
  induction ps generalizing d with
  | nil => exact entry
  | cons q ps ih => exact cleared _ _ (p := q) (ih (release d q) entry)

theorem Swept.floor (done : Swept x .immediate b) (ok : Valid a x) (live : x.active w) :
    Floor x (primary x w b) := by
  intro p r k entry row
  let u := b.plan x (.normal .immediate)
  let d := b.finalWork.disk
  let l := b.finalWork.ledger
  have early := beforeDrain b.queues.direct (u.install d l) p r entry
  cases carriedRow u d l p r k early row with
  | inl key =>
    subst k
    exact (ok.ready.writer x.db.clock (ok.writer w live).issued.2.2.1).1
  | inr prior =>
    let ⟨old, read, retired, survives⟩ := prior
    apply Nat.le_of_not_lt
    intro low
    exact done.retained p old read survives
      ⟨k, retired, ⟨upper x .immediate, done.coverage.decoded,
        (before _ _).mpr low⟩, True.intro⟩

theorem existingData {u : Plan} {d : Disk} {l : Ledger} {size now p : Nat}
    {r : Allocation} {k : Key} (ok : Issuable now u d l)
    (inv : Inventory size now d) (entry : (u.install d l).journal p = some r)
    (data : r.family = .data) (row : r.retired = some k)
    (noneNew : ¬DataRow u now d p) : k.id ≤ now := by
  simp only [Plan.install] at entry
  split at entry
  · simp only [Plan.member] at entry
    split at entry
    · cases h : u.adopted p with
      | none => rw [h] at entry; cases entry
      | some a =>
        rw [h, Option.map_some] at entry
        rw [← Option.some.inj entry] at data
        let ⟨_, wf, post, _⟩ := ok.transferred p a h
        have system := wf.2.1 post
        change a.family = .data at data
        cases data.symm.trans system
    · rw [← Option.some.inj entry] at row
      cases row
  · cases h : d.journal p with
    | none => rw [h] at entry; cases entry
    | some a =>
      rw [h, Option.map_some] at entry
      rw [← Option.some.inj entry] at data row
      change a.family = .data at data
      have old := (inv.2 _ _ h).2
      have keep : ¬u.released p = true := fun released =>
        noneNew ⟨a, h, data, .inl released⟩
      have original : ¬u.base < a.born := fun later =>
        noneNew ⟨a, h, data, .inr ⟨Nat.lt_of_lt_of_le later old.1, later⟩⟩
      simp only [Plan.update, ite_eq_right keep, Plan.carry, data,
        ite_eq_right original] at row
      cases earlier : a.retired with
      | none => rw [earlier, trim] at row; cases row
      | some t =>
        rw [earlier, trim] at row
        split at row
        · cases row
        · rw [← Option.some.inj row]
          exact (old.2.2 _ earlier).2

theorem Swept.firstPass (done : Swept x .immediate b)
    (ready : Prepared a x w (.normal .immediate) b) (ok : Valid a x)
    (live : x.active w) : FirstPass x b (primary x w b) := by
  have floor := done.floor ok live
  refine ⟨floor, ?_⟩
  rintro ⟨lt, noData⟩
  let y := primary x w b
  have empty : Exact y.disk [] := by
    intro k p
    constructor
    · rintro ⟨_, h, _⟩
      cases h
    · rintro ⟨r, entry, data, row⟩
      have low := floor p r k entry row
      have origin := beforeDrain b.queues.direct
        ((b.plan x (.normal .immediate)).install b.finalWork.disk b.finalWork.ledger)
        p r entry
      have high := existingData (ready.issuable ok (ok.writer w live))
        (ready.cleaned ok).1.inventory origin data row (noData p)
      exact False.elim (Nat.not_le_of_lt lt (Nat.le_trans low high))
  refine ⟨⟨⟨.nil, .nil, fun _ _ h => by cases h⟩, empty⟩, ?_⟩
  exact fun purge need => (scanLaw y.window purge y.disk [] empty).2.2.1.mpr need rfl

theorem preLaw : PreLaw := by
  refine ⟨fun _ _ _ _ h => h.coverage, ?_⟩
  intro M a x w m b ready full
  have done := full.swept ready
  refine ⟨done, ?_⟩
  intro eq ok live
  subst m
  exact done.firstPass ready ok live

end MVCC.Isolation.Driver

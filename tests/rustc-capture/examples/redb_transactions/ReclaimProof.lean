-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Reclaim
import HorizonProof
import BuddyProof

namespace MVCC.Reclaim
open Pages
variable {w : Window} {scan : Scan} {k : Key} {f : Family} {a : Allocation}
  {v : View} {m : Method} {p q size : Nat} {links : Links}
  {d t : Disk} {xs : List Nat}

theorem claim (b tracked last : Bool) :
    claimed b tracked last = some b := by
  cases b <;> cases tracked <;> cases last <;> rfl

theorem volatile : canClaim w a ↔ w.durable < a.born := by
  constructor
  · intro h
    have eq := h false false
    rw [claim] at eq
    exact of_decide_eq_true (Option.some.inj eq)
  · intro h t l
    rw [claim, pending, decide_eq_true h]

theorem eligible.upper (hit : eligible w scan f k) : k.id < high w scan.phase := by
  let ⟨hi, eq, ok⟩ := hit
  rw [decoded] at eq
  rw [Option.some.inj eq]
  apply (before k hi).mp
  cases scan with
  | mk phase rows =>
    cases phase with
    | durable => exact ok
    | deferred => exact ok.1.2
    | after => exact ok.2

theorem Protected.bounded (ok : Ready w) (h : Protected w v) :
    v.id ≤ w.latest := by
  cases h with
  | inl latest => exact Nat.le_of_eq latest
  | inr rest =>
    exact rest.elim (fun e => Nat.le_trans (Nat.le_of_eq e) ok.ordered)
      (fun r => ok.bounds _ r.2)

-- For a durable sweep, any pending commit contributes a pin all the
-- way back to its durable ancestor. Otherwise the fallback is the latest
-- version. In either case no selected retirement lies above the fallback.
theorem durable_safe (ok : Ready w) (pv : Protected w v)
    (current : k.id ≤ w.latest) {n : Nat} (hit : k.id < limit n w.pins) :
    k.id ≤ v.id := by
  have prior := ((cutoff _ _ _).mp hit).2
  cases pv with
  | inl latest => exact latest.symm ▸ current
  | inr rest =>
    cases rest with
    | inr ref => exact prior _ (List.mem_append.mpr (.inl ref.2))
    | inl durable =>
      rw [durable]
      cases Nat.eq_or_lt_of_le ok.ordered with
      | inl eq => rw [eq]; exact current
      | inr lt => exact prior _ (ok.ancestor lt)

-- In a deferred sweep an unregistered id at or below the fallback
-- can escape the cutoff test, but cannot name an unpersisted allocation.
theorem deferred_safe (ok : Ready w) (pv : Protected w v)
    (current : k.id ≤ w.latest) (recent : w.durable < v.id)
    {n : Nat} (hit : k.id < limit n w.secondary) : k.id ≤ v.id := by
  cases pv with
  | inl latest => exact latest.symm ▸ current
  | inr rest =>
    cases rest with
    | inl durable => rw [durable] at recent; exact False.elim (Nat.lt_irrefl _ recent)
    | inr ref => exact ((cutoff _ _ _).mp hit).2 _ (ok.pendingId _ ref.2 recent)

theorem selected (ok : Ready w) (wf : a.WellFormed w.latest)
    (pv : Protected w v) (pick : Selected w m a) : ¬a.spans v.family v.id := by
  intro live
  let ⟨k, row, action⟩ := pick
  have current := (wf.2.2 k row).2
  have earlier := live.2.2 k row
  have recent := fun h : canClaim w a =>
    Nat.lt_of_lt_of_le (volatile.mp h) live.2.1
  apply Nat.not_le_of_lt earlier
  cases m with
  | queued scan =>
    cases scan with
    | mk phase rows =>
      cases phase with
      | durable n => exact durable_safe ok pv current (n := n) action.1.upper
      | deferred n =>
        exact deferred_safe ok pv current (recent action.2) (n := n) action.1.upper
      | after horizon =>
        apply durable_safe ok pv current (n := w.latest + 1)
        have h := action.1.upper
        change k.id < high w (.after horizon) at h
        simp only [high] at h
        split at h
        · exact h
        · exact Nat.lt_of_lt_of_le h (Nat.min_le_left _ _)
  | direct mode =>
    cases pv with
    | inl head => exact Nat.le_of_eq (action.2.1.trans head.symm)
    | inr old =>
      cases old with
      | inl fallback =>
        rw [fallback, action.2.1]
        cases mode with
        | immediate => exact Nat.le_of_eq action.2.2.symm
        | deferred =>
          have lt := recent action.2.2
          rw [fallback] at lt
          exact False.elim (Nat.lt_irrefl _ lt)
      | inr reader =>
        have clash := (live.1.trans reader.1).symm.trans action.1
        cases clash

theorem Image.covered {now} (h : Image links d v) (inv : Inventory size now d) :
    Covered links d.arena.store (seed v.root) := by
  intro p reach
  let ⟨a, atP, _⟩ := h p reach
  exact (inv.2 p a atP).1

theorem Image.off (h : Image links d v) (ok : Ready w)
    (inv : Inventory size w.latest d) (pv : Protected w v)
    (entry : d.journal p = some a) (pick : Selected w m a) :
    ¬Reach links d.arena.store (seed v.root) p := by
  intro reach
  let ⟨b, read, span⟩ := h p reach
  have eq := Option.some.inj (read.symm.trans entry)
  exact selected ok (inv.2 _ _ entry).2 pv pick (eq ▸ span)

theorem erase_other (j : Journal) (ne : q ≠ p) :
    erase j p q = j q := ite_eq_right ne

theorem Inventory.release {now} (inv : Inventory size now d)
    (live : Live d.arena.store p) : Inventory size now (release d p) := by
  refine ⟨inv.1.release live, ?_⟩
  intro q a atQ
  change erase d.journal p q = some a at atQ
  cases Nat.decEq q p with
  | isTrue eq =>
    subst q
    rw [erase, ite_eq_left rfl] at atQ
    cases atQ
  | isFalse ne =>
    rw [erase_other _ ne] at atQ
    let ⟨kept, wf⟩ := inv.2 q a atQ
    exact ⟨liveAway kept none ne, wf⟩

theorem Image.release (h : Image links d v)
    (off : ¬Reach links d.arena.store (seed v.root) p) :
    Frame links (seed v.root) d.arena.store (release d p).arena.store ∧
    Image links (release d p) v := by
  have f := putFrame none off
  refine ⟨f, ?_⟩
  intro q reach
  have old := f.back reach
  have ne : q ≠ p := fun eq => off (eq ▸ old)
  let ⟨b, read, span⟩ := h q old
  exact ⟨b, (erase_other _ ne).trans read, span⟩

theorem Drain.source (run : Drain w m d xs t) (mem : p ∈ xs) :
    ∃ a, d.journal p = some a ∧ Selected w m a := by
  induction run with
  | done => cases mem
  | @step d q a xs t atQ pick tail ih =>
    cases Nat.decEq p q with
    | isTrue eq =>
      subst p
      exact ⟨_, atQ, pick⟩
    | isFalse ne =>
      let ⟨b, read, hit⟩ := ih ((List.mem_cons.mp mem).resolve_left ne)
      exact ⟨b, (erase_other _ ne).symm.trans read, hit⟩

theorem Drain.frames (run : Drain w m d xs t) (ok : Ready w)
    (inv : Inventory size w.latest d) (pv : Protected w v)
    (h : Image links d v) :
    Frame links (seed v.root) d.arena.store t.arena.store ∧ Image links t v := by
  induction run with
  | done => exact ⟨Frame.refl _ _ _, h⟩
  | step atP pick tail ih =>
    let ⟨f, image⟩ := h.release (h.off ok inv pv atP pick)
    let ⟨last, kept⟩ := ih (inv.release (inv.2 _ _ atP).1) image
    exact ⟨f.trans last, kept⟩

theorem Drain.inventory (run : Drain w m d xs t)
    (inv : Inventory size w.latest d) :
    Inventory size w.latest t ∧ xs.Nodup ∧
    (∀ p, p ∈ xs → t.journal p = none ∧ t.arena.store p = none ∧
      page p ∈ t.arena.pool) ∧
    (∀ p, p ∉ xs → t.journal p = d.journal p ∧
      t.arena.store p = d.arena.store p) ∧
    ∀ b, b ∈ d.arena.pool → b ∈ t.arena.pool := by
  induction run with
  | done =>
    exact ⟨inv, .nil, fun _ h => False.elim (List.not_mem_nil h),
      fun _ _ => ⟨rfl, rfl⟩, fun _ h => h⟩
  | @step d p a xs t atP pick tail ih =>
    let ⟨after, unique, gone, kept, pool⟩ := ih (inv.release (inv.2 _ _ atP).1)
    have empty : (release d p).journal p = none := ite_eq_left rfl
    have once : p ∉ xs := by
      intro mem
      let ⟨_, read, _⟩ := tail.source mem
      rw [empty] at read
      cases read
    refine ⟨after, List.nodup_cons.mpr ⟨once, unique⟩, ?_, ?_,
      fun _ m => pool _ (.tail _ m)⟩
    · intro q m
      cases List.mem_cons.mp m with
      | inl eq =>
        subst q
        let ⟨j, s⟩ := kept p once
        exact ⟨j.trans empty, s.trans (atPut _ _ _), pool _ (.head _)⟩
      | inr rest => exact gone q rest
    · intro q m
      have ne : q ≠ p := fun eq => m (List.mem_cons.mpr (.inl eq))
      let ⟨j, s⟩ := kept q (fun h => m (.tail _ h))
      exact ⟨j.trans (erase_other _ ne), s.trans (away _ _ ne)⟩

theorem Drain.safe (run : Drain w m d xs t) (ok : Ready w)
    (inv : Inventory size w.latest d) : SafeDrain w size d xs t := by
  let ⟨after, unique, gone, kept, _⟩ := run.inventory inv
  refine ⟨after, unique, gone, kept, ?_⟩
  intro links v pv h
  have cover := h.covered inv
  let ⟨f, image⟩ := run.frames ok inv pv h
  refine ⟨⟨image, f.preserves cover⟩, ?_, ?_⟩
  · intro p mem
    let ⟨_, atP, pick⟩ := run.source mem
    exact inv.1.1.clear cover (inv.2 _ _ atP).1 (h.off ok inv pv atP pick)
  · intro p rest grant
    have fresh := after.1.fresh grant
    exact ⟨fresh, fun q reach => fresh q ((image.covered after) q (f.forward reach))⟩

theorem bounds : TableBounds := by
  intro w present k tx f
  refine ⟨?_, ?_, ?_⟩
  · simp only [eligible, decoded, Option.some.injEq, exists_eq_left', high,
      before, cutoff]
  · simp only [eligible, decoded, Option.some.injEq, exists_eq_left', high,
      between, cutoff, contiguous]
  · intro purge
    simp only [eligible, decoded, Option.some.injEq, exists_eq_left', high, before]
    split
    · rename_i eq
      simp only [cutoff, eq, ne_eq, not_true_eq_false, false_implies, and_true]
    · rename_i ne
      simp [Nat.lt_min, Nat.lt_succ_iff, cutoff, ne]

theorem law : Law :=
  ⟨bounds, claim, fun _ _ _ _ => eligible.upper, fun _ _ _ _ => selected,
   fun _ _ _ _ _ _ ok inv run => run.safe ok inv⟩

end MVCC.Reclaim

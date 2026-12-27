-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Retirement
import ReclaimProof

namespace MVCC.Reclaim

variable {now size p : Nat} {u : Plan} {d : Disk} {l : Ledger}
  {a : Allocation} {k : Key} {v src : View} {links : Links}

theorem member (h : p ∈ l.members) :
    (u.install d l).journal p = u.member p :=
  ite_eq_left (List.contains_iff_mem.mpr h)

theorem issued (h : p ∈ l.members) (keep : u.released p = false) :
    (u.install d l).journal p = some (u.fresh p) := by
  simp [member h, Plan.member, keep]

theorem Issuable.old (h : Issuable now u d l) (entry : d.journal p = some a) :
    (u.install d l).journal p = some (u.update p a) := by
  have disjoint : ¬l.members.contains p = true := by
    intro mem
    rw [(h.privatePages p (List.contains_iff_mem.mp mem)).2] at entry
    cases entry
  simp only [Plan.install, ite_eq_right disjoint, entry, Option.map_some]

theorem Plan.origin (u : Plan) (p : Nat) (a : Allocation)
    (hit : (u.update p a).retired = some k) :
    a.retired = some k ∨ k = u.key p := by
  have fresh : some (u.key p) = some k → a.retired = some k ∨ k = u.key p :=
    fun eq => .inr (Option.some.inj eq).symm
  simp only [update] at hit
  split at hit
  · exact fresh hit
  · unfold carry at hit
    split at hit
    · exact .inl hit
    · split at hit
      · exact fresh hit
      · cases prev : a.retired with
        | none => rw [prev, trim] at hit; cases hit
        | some old =>
          rw [prev, trim] at hit
          split at hit
          · cases hit
          · exact .inl hit

theorem Plan.opened (u : Plan) (wf : a.WellFormed now)
    (live : a.spans a.family (u.source now a.family)) (p : Nat) :
    u.carry p a = none := by
  have born := live.2.1
  have retired := live.2.2
  cases f : a.family with
  | data =>
    rw [f] at born retired
    change a.born ≤ u.base at born
    simp only [carry, f, ite_eq_right (Nat.not_lt_of_le born)]
    cases row : a.retired with
    | none => rfl
    | some k => exact ite_eq_left (retired k row)
  | system =>
    rw [f] at retired
    simp only [carry, f]
    cases row : a.retired with
    | none => rfl
    | some k =>
      exact False.elim (Nat.not_lt_of_ge (wf.2.2 _ row).2 (retired k row))

theorem Issuable.updated (h : Issuable now u d l)
    (wf : a.WellFormed now) (p : Nat) : (u.update p a).WellFormed u.id := by
  have earlier := Nat.lt_of_le_of_lt wf.1 h.newer
  refine ⟨Nat.le_of_lt earlier, wf.2.1, ?_⟩
  intro k row
  cases u.origin p a row with
  | inl old =>
    let ⟨lt, le⟩ := wf.2.2 _ old
    exact ⟨lt, Nat.le_trans le (Nat.le_of_lt h.newer)⟩
  | inr eq =>
    subst k
    exact ⟨earlier, Nat.le_refl _⟩

theorem Issuable.records (h : Issuable now u d l) (inv : Inventory size now d) :
    Inventory size u.id (u.install d l) := by
  refine ⟨inv.1, ?_⟩
  intro p b hit
  simp only [Plan.install] at hit
  split at hit
  · rename_i flag
    have mem := List.contains_iff_mem.mp flag
    refine ⟨(h.privatePages _ mem).1, ?_⟩
    simp only [Plan.member] at hit
    split at hit
    · cases read : u.adopted p with
      | none => rw [read] at hit; cases hit
      | some a =>
        rw [read, Option.map_some] at hit
        rw [← Option.some.inj hit]
        exact h.updated (h.transferred _ _ read).2.1 _
    · rw [← Option.some.inj hit]
      exact ⟨Nat.le_refl _, fun post => h.epilogue post _ mem,
        fun _ row => by cases row⟩
  · cases read : d.journal p with
    | none => rw [read] at hit; cases hit
    | some a =>
      rw [read, Option.map_some] at hit
      rw [← Option.some.inj hit]
      let ⟨live, wf⟩ := inv.2 p a read
      exact ⟨live, h.updated wf _⟩

theorem Issuable.retained (h : Issuable now u d l) (le : v.id ≤ now)
    (image : Image links d v) : Image links (u.install d l) v := by
  intro p path
  let ⟨a, read, f, age, earlier⟩ := image p path
  refine ⟨_, h.old read, f, age, ?_⟩
  intro k hit
  cases u.origin p a hit with
  | inl old => exact earlier k old
  | inr eq => subst k; exact Nat.lt_of_le_of_lt le h.newer

theorem Issuable.current (h : Issuable now u d l) (inv : Inventory size now d)
    (tree : Lineage links now u d l v) : Image links (u.install d l) v := by
  intro p path
  cases tree.2 p path with
  | inl privatePage =>
    exact ⟨_, issued privatePage.1 privatePage.2.2, privatePage.2.1,
      Nat.le_of_eq tree.1.symm,
      fun _ row => by cases row⟩
  | inr old =>
    let ⟨keep, a, entry, live⟩ := old
    have wf := (inv.2 _ _ entry).2
    have openAt := live
    rw [← live.1] at openAt
    refine ⟨_, h.old entry, live.1,
      Nat.le_trans wf.1 (Nat.le_of_lt (tree.1.symm ▸ h.newer)), ?_⟩
    intro k hit
    simp only [Plan.update, keep, Bool.false_eq_true, ite_false,
      u.opened wf openAt] at hit
    cases hit

theorem inherited (image : Image links d src)
    (tree : Inherits links now u d l src v) : Lineage links now u d l v := by
  let ⟨family, epoch, id, lineage⟩ := tree
  refine ⟨id, ?_⟩
  intro p path
  cases lineage p path with
  | inl new => exact .inl new
  | inr old =>
    let ⟨a, entry, live⟩ := image p old.2
    rw [family, epoch] at live
    exact .inr ⟨old.1, a, entry, live⟩

theorem Issuable.published (h : Issuable now u d l)
    (inv : Inventory size now d) : Published size now u d l := by
  refine ⟨h.records inv, fun _ _ => h.retained, fun _ _ => h.current inv,
    fun _ _ _ => inherited, fun _ => issued, ?_, ?_⟩
  · intro p release
    cases h.retires p release with
    | inl old =>
      let ⟨a, entry, live⟩ := old
      exact ⟨a, .inl entry, u.opened (inv.2 _ _ entry).2 live _,
        h.old entry, by simp [Plan.update, release]⟩
    | inr adopted =>
      let ⟨_, _, a, entry⟩ := adopted
      let ⟨mem, wf, post, openRow⟩ := h.transferred _ _ entry
      have sys := wf.2.1 post
      refine ⟨a, .inr ⟨entry, mem, post, sys⟩, ?_, ?_, ?_⟩
      · simp [Plan.carry, sys, openRow]
      · simp [member mem, Plan.member, release, entry]
      · simp [Plan.update, release]
  · intro p a entry
    refine ⟨h.old entry, ?_, ?_, ?_, ?_⟩
    · intro release
      simp [Plan.update, release]
    · intro f late
      simp [Plan.update, Plan.carry, f, late]
    · intro f early keep
      simp [Plan.update, Plan.carry, f, keep, Nat.not_lt_of_le early]
    · intro f keep
      simp [Plan.update, Plan.carry, f, keep]

theorem purged : Purged := by
  intro w scan a purge ready wf phase bound pick
  let ⟨k, hit, run, _⟩ := pick
  have cutoff := run.upper
  rw [phase] at cutoff
  cases Nat.decEq purge sentinel with
  | isTrue eq => rw [eq]; exact Nat.lt_of_le_of_lt wf.1 bound
  | isFalse ne =>
    have le := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le cutoff ((ready.post purge).2 ne))
    exact Nat.lt_of_lt_of_le (wf.2.2 _ hit).1 le

theorem publication : PublicationLaw :=
  ⟨purged, fun _ _ _ _ _ inv h => h.published inv⟩

end MVCC.Reclaim

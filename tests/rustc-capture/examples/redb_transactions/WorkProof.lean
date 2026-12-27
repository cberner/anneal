-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Work
import RetirementProof
import CowProof
import FinishProof

namespace MVCC.Reclaim
open Pages
variable {now id p q : Nat} {c : Config} {irr : Option Nat} {h i j : Work}
  {v : View} {a : Allocation} {d : Disk}

theorem Sound.start (inv : Inventory c.size now d) (id : Nat) :
    Sound c now id (Work.start d id) :=
  ⟨inv, fun _ m => (by cases m), rfl, Ledger.clean _ _,
    fun _ _ e => by cases e⟩

theorem Sound.notPrivate (ok : Sound c now id h)
    (entry : h.disk.journal p = some a) : p ∉ h.ledger.members := by
  intro mem
  rw [(ok.privatePages _ mem).2] at entry
  cases entry

theorem Sound.cow (ok : Sound c now id h) (image : Image c.links h.disk v) :
    Cow.Safe (c.scope id v) h.heap := by
  refine ⟨ok.inventory.1.1, image.covered ok.inventory, ok.epoch, ok.accurate, ?_⟩
  intro p mem
  refine ⟨(ok.privatePages _ mem).1, ?_⟩
  intro path
  let ⟨_, entry, _⟩ := image p path
  exact ok.notPrivate entry mem

theorem Sound.owned (ok : Sound c now id h)
    (test : h.ledger.uncommitted c.hash p = some true) : p ∈ h.ledger.members := by
  rw [ok.accurate.lookup, Option.some.injEq, List.contains_iff_mem] at test
  exact test

theorem owned_free (l : Ledger) (p : Nat) :
    l.retire p = some .freed ↔ p ∈ l.members := by
  rw [Ledger.disposition, ← List.contains_iff_mem]
  cases l.members.contains p <;> simp

theorem Sound.step (ok : Sound c now id h) (step : Action c irr h j) :
    Sound c now id j := by
  have ready := ok.inventory.1
  cases step with
  | issue p bs pool g shape =>
    have fresh := ready.fresh g
    have dead : ¬ Live h.disk.arena.store p := fun live => (fresh _ live).ne rfl
    have new : p ∉ h.ledger.members := fun m => dead (ok.privatePages _ m).1
    refine ⟨⟨ready.issue g shape, ?_⟩, ?_, ok.epoch, ok.accurate.add new, ?_⟩
    · intro q b entry
      let ⟨live, wf⟩ := ok.inventory.2 q b entry
      exact ⟨liveAway live _ (Ne.symm (fresh _ live).ne), wf⟩
    · intro q mem
      cases mem with
      | head =>
        refine ⟨⟨_, atPut _ _ _⟩, ?_⟩
        change h.disk.journal p = none
        cases read : h.disk.journal p with
        | none => rfl
        | some b => exact False.elim (dead (ok.inventory.2 _ _ read).1)
      | tail _ m =>
        let ⟨live, privatePage⟩ := ok.privatePages _ m
        exact ⟨liveAway live _ (Ne.symm (fresh _ live).ne), privatePage⟩
    · intro q a hit
      let ⟨mem, rest⟩ := ok.transferred q a hit
      exact ⟨.tail _ mem, rest⟩
  | write p bs test len =>
    have mem := ok.owned test
    have present := (ok.privatePages _ mem).1
    refine ⟨⟨ready.write present len, ?_⟩, ?_, ok.epoch, ok.accurate,
      ok.transferred⟩
    · intro q b entry
      let ⟨live, wf⟩ := ok.inventory.2 q b entry
      have ne : q ≠ p := fun eq => ok.notPrivate entry (eq.symm ▸ mem)
      exact ⟨liveAway live _ ne, wf⟩
    · intro q old
      let ⟨live, privatePage⟩ := ok.privatePages q old
      refine ⟨?_, privatePage⟩
      cases Nat.decEq q p with
      | isTrue eq => subst q; exact ⟨_, atPut _ _ _⟩
      | isFalse ne => exact liveAway live _ ne
  | free p test =>
    have mem := (owned_free _ _).mp test
    refine ⟨⟨ready.release (ok.privatePages _ mem).1, ?_⟩, ?_, ok.epoch,
      ok.accurate.erase p, ?_⟩
    · intro q b entry
      let ⟨live, wf⟩ := ok.inventory.2 q b entry
      have ne : q ≠ p := fun eq => ok.notPrivate entry (eq.symm ▸ mem)
      exact ⟨liveAway live _ ne, wf⟩
    · intro q kept
      let ⟨old, ne⟩ := Ledger.remaining kept
      let ⟨live, privatePage⟩ := ok.privatePages q old
      exact ⟨liveAway live _ ne, privatePage⟩
    · intro q a hit
      change erase h.adopted p q = some a at hit
      cases Nat.decEq q p with
      | isTrue eq => subst q; rw [erase, ite_eq_left rfl] at hit; cases hit
      | isFalse ne =>
        rw [erase_other _ ne] at hit
        let ⟨mem, rest⟩ := ok.transferred q a hit
        exact ⟨List.mem_filter.mpr ⟨mem, bne_iff_ne.mpr ne⟩, rest⟩
  | defer => exact ok
  | transfer base p a _ read post _ current =>
    have new := ok.notPrivate read
    refine ⟨⟨ready, ?_⟩, ?_, ok.epoch, ok.accurate.add new, ?_⟩
    · intro q b entry
      change erase h.disk.journal p q = some b at entry
      cases Nat.decEq q p with
      | isTrue eq => subst q; rw [erase, ite_eq_left rfl] at entry; cases entry
      | isFalse ne =>
        rw [erase_other _ ne] at entry
        exact ok.inventory.2 q b entry
    · intro q mem
      cases mem with
      | head => exact ⟨(ok.inventory.2 _ _ read).1, ite_eq_left rfl⟩
      | tail _ m =>
        have ne : q ≠ p := fun eq => new (eq ▸ m)
        let ⟨live, privatePage⟩ := ok.privatePages q m
        exact ⟨live, (erase_other _ ne).trans privatePage⟩
    · intro q b hit
      change (if q = p then h.disk.journal p else h.adopted q) = some b at hit
      split at hit
      · rename_i eq
        subst q
        have same := Option.some.inj (hit.symm.trans read)
        subst b
        exact ⟨.head _, (ok.inventory.2 _ _ read).2, post, current⟩
      · let ⟨mem, rest⟩ := ok.transferred q b hit
        exact ⟨.tail _ mem, rest⟩

theorem post_off {base : Nat} (wf : a.WellFormed now) (post : a.post = true)
    (later : base < a.born) (keep : Required (some base) v) :
    ¬a.spans v.family v.id := by
  intro span
  cases keep with
  | inl data =>
    have clash := (span.1.trans data).symm.trans (wf.2.1 post)
    cases clash
  | inr durable =>
    exact Nat.not_le_of_lt later (Nat.le_trans span.2.1 durable)

theorem Action.cow (step : Action c irr h j) (ok : Sound c now id h)
    (keep : Required irr v) (image : Image c.links h.disk v) :
    Cow.Step (c.scope id v) h.heap j.heap ∧
    Image c.links j.disk v := by
  have one : Cow.Step (c.scope id v) h.heap j.heap := by
    cases step with
    | issue _ _ _ grant shape => exact .allocate _ _ (ok.inventory.1.fresh grant) shape
    | write _ _ test len => exact .write _ _ test len
    | free _ test => exact .free _ test
    | defer _ test => exact .defer _ test
    | transfer base p a allowed entry post claim _ =>
      subst irr
      let ⟨live, wf⟩ := ok.inventory.2 _ _ entry
      refine .transfer _ live (ok.notPrivate entry) ?_
      intro reach
      let ⟨b, read, span⟩ := image _ reach
      have eq := Option.some.inj (read.symm.trans entry)
      exact post_off wf post claim keep (eq ▸ span)
  refine ⟨one, ?_⟩
  intro q path
  have frame := ((ok.cow image).step one).2
  let ⟨b, read, span⟩ := image q (frame.back path)
  refine ⟨b, ?_, span⟩
  cases step with
  | issue | write | free | defer => exact read
  | transfer base p a allowed entry post claim _ =>
    subst irr
    have ne : q ≠ p := by
      intro eq
      subst q
      have same := Option.some.inj (read.symm.trans entry)
      exact post_off (ok.inventory.2 _ _ entry).2 post claim keep (same ▸ span)
    exact (erase_other _ ne).trans read

theorem Action.journal (step : Action c none h j) :
    j.disk.journal = h.disk.journal := by
  cases step with
  | issue | write | free | defer => rfl
  | transfer _ _ _ impossible _ _ _ _ => cases impossible

theorem Actions.trans (a : Actions c irr h i) (b : Actions c irr i j) :
    Actions c irr h j := by
  induction b with
  | nil => exact a
  | snoc _ step ih => exact .snoc ih step

theorem Actions.effect (run : Actions c irr h j) (ok : Sound c now id h) :
    Effect c now id irr h j := by
  induction run with
  | nil =>
    exact ⟨ok, fun _ => rfl, fun _ _ image =>
      ⟨.nil, ok.cow image, image, (Frame.refl _ _ _).preserves
        (image.covered ok.inventory)⟩⟩
  | snoc earlier step ih =>
    let ⟨middle, same, preserve⟩ := ih
    refine ⟨middle.step step, ?_, ?_⟩
    · intro reversible
      subst irr
      exact step.journal.trans (same rfl)
    · intro v keep image
      let ⟨prefixRun, safe, current, frame, _⟩ := preserve v keep image
      let ⟨one, result⟩ := step.cow middle keep current
      let ⟨after, finalFrame⟩ := safe.step one
      exact ⟨.snoc prefixRun one, after, result,
        (frame.trans finalFrame).preserves (image.covered ok.inventory)⟩

theorem Sound.drain {w : Window} {m : Method} {xs : List Nat} {t : Disk}
    (ok : Sound c w.latest id h) (run : Drain w m h.disk xs t) :
    Sound c w.latest id ⟨t, h.ledger, h.adopted⟩ := by
  let ⟨inv, _, _, kept, _⟩ := run.inventory ok.inventory
  refine ⟨inv, ?_, ok.epoch, ok.accurate,
      ok.transferred⟩
  intro p m
  have outside : p ∉ xs := by
    intro hit
    let ⟨_, read, _⟩ := run.source hit
    exact ok.notPrivate read m
  let ⟨j, s⟩ := kept p outside
  let ⟨⟨bs, read⟩, privatePage⟩ := ok.privatePages p m
  exact ⟨⟨bs, s.trans read⟩, j.trans privatePage⟩

theorem remove_iff (l : Ledger) :
    q ∈ (l.remove p).members ↔ q ∈ l.members ∧ q ≠ p := by
  simp only [Ledger.remove, List.mem_filter, bne_iff_ne]

theorem undo_pages (h : Work) (xs : List Nat) :
    (∀ p, p ∈ (undo h xs).ledger.members ↔ p ∈ h.ledger.members ∧ p ∉ xs) ∧
    (∀ p, p ∈ xs → (undo h xs).disk.arena.store p = none ∧
      page p ∈ (undo h xs).disk.arena.pool) ∧
    (∀ p, p ∉ xs → (undo h xs).disk.arena.store p = h.disk.arena.store p) ∧
    ∀ b, b ∈ h.disk.arena.pool → b ∈ (undo h xs).disk.arena.pool := by
  induction xs generalizing h with
  | nil =>
    exact ⟨fun _ => ⟨fun m => ⟨m, List.not_mem_nil⟩, And.left⟩,
      fun _ mem => False.elim (List.not_mem_nil mem), fun _ _ => rfl, fun _ m => m⟩
  | cons p xs ih =>
    rw [undo]
    let ⟨members, removed, kept, pool⟩ := ih (h.free p)
    refine ⟨?_, ?_, ?_, fun _ m => pool _ (.tail _ m)⟩
    · intro q
      rw [members]
      change (q ∈ (h.ledger.remove p).members ∧ _) ↔ _
      rw [remove_iff, List.mem_cons, and_assoc]
      exact and_congr_right fun _ => ⟨fun hn either =>
        either.elim hn.1 hn.2, fun hn => ⟨fun eq => hn (.inl eq), fun x => hn (.inr x)⟩⟩
    · intro q m
      cases List.mem_cons.mp m with
      | inl eq =>
        subst q
        cases (inferInstance : Decidable (p ∈ xs)) with
        | isTrue also => exact removed p also
        | isFalse no =>
          exact ⟨(kept p no).trans (atPut _ _ _), pool _ (.head _)⟩
      | inr rest => exact removed q rest
    · intro q m
      have ne : q ≠ p := fun eq => m (List.mem_cons.mpr (.inl eq))
      exact (kept q (fun k => m (.tail _ k))).trans (away _ _ ne)

theorem undo_run {xs : List Nat} (uniq : xs.Nodup)
    (owned : ∀ p, p ∈ xs → p ∈ h.ledger.members) :
    Actions c none h (undo h xs) := by
  induction xs generalizing h with
  | nil => exact .nil
  | cons p xs ih =>
    let ⟨once, rest⟩ := List.nodup_cons.mp uniq
    have first : Action c none h (h.free p) :=
      .free p ((owned_free _ _).mpr (owned p (.head _)))
    have head : Actions c none h (h.free p) := .snoc .nil first
    apply head.trans
    apply ih rest
    intro q m
    exact (remove_iff _).mpr ⟨owned q (.tail _ m), fun eq => once (eq ▸ m)⟩

theorem Sound.roll {xs : List Nat} (ok : Sound c now id h) (uniq : xs.Nodup)
    (owned : ∀ p, p ∈ xs → p ∈ h.ledger.members) :
    RolledBack c now id h xs := by
  have run := undo_run (c := c) uniq owned
  let ⟨mem, gone, _⟩ := undo_pages h xs
  refine ⟨run, run.effect ok, mem, ?_⟩
  intro p m
  refine ⟨(gone p m).1, (gone p m).2, ?_⟩
  intro v image
  let ⟨live, off⟩ := (ok.cow image).privatePages p (owned _ m)
  exact ok.inventory.1.1.clear (image.covered ok.inventory) live off

theorem no_members (h : Work) :
    (undo h h.ledger.members).ledger.members = [] := by
  have absent : ∀ p, p ∉ (undo h h.ledger.members).ledger.members := by
    intro p mem
    let ⟨m, gone⟩ := ((undo_pages _ _).1 p).mp mem
    exact gone m
  cases eq : (undo h h.ledger.members).ledger.members with
  | nil => rfl
  | cons p xs => exact False.elim (absent p (eq.symm ▸ List.Mem.head xs))

theorem workLaw : WorkLaw := by
  intro c now id h ok
  refine ⟨fun _ => ok.cow, fun _ _ run => run.effect ok, fun _ => ok.roll,
    ⟨FinishCode.drains _ _, ok.roll ok.accurate.1 (fun _ m => m), no_members h⟩, ?_⟩
  intro w m xs t eq run
  subst now
  exact ok.drain run

end MVCC.Reclaim

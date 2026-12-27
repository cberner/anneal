-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocatorView
import WorkProof

namespace MVCC.Buddy
open Pages
variable {s : Store} {xs ys : Pool} {p : Nat}

theorem reflexive (s : Store) (xs : Pool) : Prepare s xs xs :=
  .reorder (List.Perm.refl _)

-- Updating a live page cannot invalidate the free-space choices.
theorem Prepare.update (ops : Prepare s xs ys) (live : Live s p)
    (v : Option Blob) : Prepare (put s p v) xs ys := by
  induction ops with
  | reorder same => exact .reorder same
  | split => exact .split
  | merge => exact .merge
  | grow unused apart =>
    refine .grow ?_ apart
    intro q atPage
    cases Nat.decEq q p with
    | isTrue eq => subst q; exact unused _ live
    | isFalse ne =>
      let ⟨raw, hit⟩ := atPage
      exact unused q ⟨raw, (away s v ne).symm.trans hit⟩
  | shrink => exact .shrink
  | trans _ _ first next => exact .trans first next

-- The newly returned block was live, hence separate from any growth
-- before the release. Commute the return past the pending pool changes.
theorem Prepare.release (ops : Prepare s xs ys) (live : Live s p) :
    Prepare (put s p none) (page p :: xs) (page p :: ys) := by
  induction ops with
  | reorder same => exact .reorder (.cons _ same)
  | split =>
    exact .trans (.reorder (.swap _ _ _)) (.trans .split
      (.reorder (.trans (.cons _ (.swap _ _ _)) (.swap _ _ _))))
  | merge =>
    exact .trans (.reorder (.trans (.swap _ _ _) (.cons _ (.swap _ _ _))))
      (.trans .merge (.reorder (.swap _ _ _)))
  | grow unused apart =>
    refine .trans (.grow ?_ ?_) (.reorder (.swap _ _ _))
    · intro q atPage
      let ⟨raw, hit⟩ := atPage
      cases Nat.decEq q p with
      | isTrue eq => subst q; exact unused _ live
      | isFalse ne => exact unused q ⟨raw, (away s none ne).symm.trans hit⟩
    · intro q mem
      cases mem with
      | head => exact unused _ live
      | tail _ m => exact apart q m
  | shrink => exact .trans (.reorder (.swap _ _ _)) .shrink
  | trans _ _ first next => exact .trans first next

end MVCC.Buddy

namespace MVCC.Reclaim
open Pages

variable {c : Config} {now id : Nat} {h k i j : Work} {irr : Option Nat}

theorem Represents.start (d : Disk) (id : Nat) (xs : Pool) (bits : Nat → Bool)
    (blocks : Buddy.Prepare d.arena.store d.arena.pool xs) :
    Represents c (Work.start d id) (view (Work.start d id) xs bits) :=
  .change xs bits blocks ⟨.nil, fun _ m => by cases m⟩

theorem Represents.trans (before : Represents c h i) (after : Represents c i k) :
    Represents c h k := by
  cases before with
  | change _ _ first _ =>
    cases after with
    | change xs bits next acc => exact .change xs bits (.trans first next) acc

theorem Represents.sound (r : Represents c h k) (ok : Sound c now id h) :
    Sound c now id k := by
  cases r with
  | change xs bits blocks acc =>
    exact ⟨⟨⟨ok.inventory.1.1, ok.inventory.1.2.prepare blocks⟩, ok.inventory.2⟩,
      ok.privatePages, ok.epoch, acc, ok.transferred⟩

theorem Represents.agree (r : Represents c h k) (ok : Sound c now id h) :
    Agreement c h k := by
  cases r with
  | change xs bits blocks acc =>
    refine ⟨rfl, rfl, rfl, ?_, fun _ _ grant => .trans blocks grant⟩
    intro p
    rw [acc.lookup, ok.accurate.lookup, Ledger.disposition, Ledger.disposition]
    exact ⟨rfl, rfl⟩

theorem Represents.action (r : Represents c h k) (ok : Sound c now id h)
    (op : Action c irr k j) :
    ∃ i, Action c irr h i ∧ Represents c i j := by
  have after := (r.sound ok).step op
  have agree := r.agree ok
  cases r with
  | change xs bits blocks acc =>
    let tests := agree.2.2.2.1
    cases op with
    | issue p raw rest grant size =>
      exact ⟨_, .issue p raw rest (.trans blocks grant) size,
        .change rest _ (Buddy.reflexive _ _) after.accurate⟩
    | write p raw test len =>
      have owns := (tests p).1.symm.trans test
      have live := (ok.privatePages p (ok.owned owns)).1
      exact ⟨_, .write p raw owns len, .change xs bits
        (blocks.update live (some raw)) after.accurate⟩
    | free p test =>
      have gone := (tests p).2.symm.trans test
      have live := (ok.privatePages p ((owned_free h.ledger p).mp gone)).1
      exact ⟨_, .free p gone, .change _ bits (blocks.release live) after.accurate⟩
    | defer p test =>
      exact ⟨_, .defer p ((tests p).2.symm.trans test), .change xs bits blocks acc⟩
    | transfer base p a allowed read post claim openRow =>
      exact ⟨_, .transfer base p a allowed read post claim openRow,
        .change xs _ blocks after.accurate⟩

theorem Represents.execution (r : Represents c h k) (ok : Sound c now id h)
    (ops : Execution c irr k j) :
    ∃ i, Actions c irr h i ∧ Represents c i j := by
  induction ops with
  | nil => exact ⟨h, .nil, r⟩
  | arrange _ change ih =>
    let ⟨i, run, prev⟩ := ih
    exact ⟨i, run, prev.trans change⟩
  | action _ last ih =>
    let ⟨i, run, prev⟩ := ih
    let ⟨m, op, rel⟩ := prev.action (run.effect ok).1 last
    exact ⟨m, .snoc run op, rel⟩

theorem viewLaw : ViewLaw := by
  refine ⟨fun _ => Represents.start, ?_⟩
  intro c now id h k ok r
  refine ⟨r.sound ok, r.agree ok, ?_⟩
  intro irr after ops
  let ⟨i, run, rel⟩ := r.execution ok ops
  have effect := run.effect ok
  exact ⟨i, run, effect, rel, rel.sound effect.1, rel.agree effect.1⟩

end MVCC.Reclaim

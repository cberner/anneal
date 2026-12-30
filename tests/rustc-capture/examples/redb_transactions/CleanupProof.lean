-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Cleanup
import TxWriterSteps

namespace MVCC.Isolation
open Reclaim
variable {c : Config} {g : Stage} {id p : Nat} {h i j : Work}
  {v : View} {a : Allocation} {xs : List Nat}

theorem nextRow {w : Window} {tx : Nat} {k : Key}
    (f : Family) (rows : Nat → Nat → Prop)
    (ok : Ready w) (new : w.latest < tx) (eq : k.id = tx) :
    ¬eligible w ⟨.durable tx, rows⟩ f k ∧
    ¬eligible w ⟨.deferred tx, rows⟩ f k := by
  have high := ok.writer tx new
  have limit := Nat.not_lt_of_ge (Nat.le_of_eq eq.symm)
  exact ⟨fun e => limit (Nat.lt_of_lt_of_le e.upper high.1),
    fun e => limit (Nat.lt_of_lt_of_le e.upper high.2)⟩

theorem survivesNow {base : Nat} (h : a.WellFormed base) : survives base a :=
  fun _ _ e => (h.2.2 _ e).2

theorem trimmed (base : Nat) (k : Key) :
    trim base (some k) = some k ↔ k.id ≤ base := by
  rw [trim]
  split
  · rename_i lt
    exact ⟨fun e => (by cases e), fun le => False.elim (Nat.not_le_of_lt lt le)⟩
  · rename_i ge
    exact ⟨fun _ => Nat.le_of_not_lt ge, fun _ => rfl⟩

theorem off_source (ok : Ready g.window)
    (good : Sound c g.window.latest id h) (need : g.requires v)
    (entry : h.disk.journal p = some a) (row : survives g.source a)
    (pick : Selected g.window g.method a) (img : Image c.links h.disk v) :
    ¬Reach c.links h.disk.arena.store (seed v.root) p := by
  cases need.2 with
  | inl held => exact img.off ok good.inventory held entry pick
  | inr source =>
    -- The guard can already be gone. Even then, the ticket would have
    -- had to survive extraction at restore *and* postdate its source.
    intro hit
    let ⟨b, atP, spans⟩ := img p hit
    have same := Option.some.inj (atP.symm.trans entry)
    subst b
    let ⟨k, eq, _⟩ := pick
    have earlier := spans.2.2 k eq
    have bound := row (spans.1.trans source.1) k eq
    exact Nat.not_le_of_lt earlier (Nat.le_trans bound (Nat.le_of_eq source.2.symm))

theorem intact (step : Service c g i j xs) (good : Sound c g.window.latest id i) :
    Intact g i j := by
  intro p held member
  cases step with
  | allocate q bs rest grant shape =>
    have ne := (good.inventory.1.fresh grant p (good.privatePages p member).1).ne
    exact ⟨.tail _ member, Pages.away _ _ (Ne.symm ne)⟩
  | write q bs admin test len =>
    exact ⟨member, Pages.away _ _ (fun eq => admin (eq ▸ held))⟩
  | free q admin test =>
    have ne : p ≠ q := fun eq => admin (eq ▸ held)
    exact ⟨(remove_iff _).mpr ⟨member, ne⟩, Pages.away _ _ ne⟩
  | adopt q b arm entry post pending openRow => exact ⟨.tail _ member, rfl⟩
  | release q b entry row pick =>
    have ne : p ≠ q := by
      intro eq
      subst q
      exact good.notPrivate entry member
    exact ⟨member, Pages.away _ _ ne⟩

theorem task (step : Service c g i j xs) (ok : Ready g.window)
    (good : Sound c g.window.latest id i) : Cleaned c g id i j := by
  have plain : Action c g.irreversible i j → Cleaned c g id i j := by
    intro op
    have eff := (Actions.snoc .nil op).effect good
    exact ⟨eff.1, intact step good,
      fun v need img => (eff.2.2 v need.1 img).2.2⟩
  have held := intact step good
  cases step with
  | allocate p bs rest grant shape => exact plain (.issue p bs rest grant shape)
  | write p bs _ test len => exact plain (.write p bs test len)
  | free p _ test => exact plain (.free p test)
  | adopt p a arm entry post pending current =>
    exact plain (.transfer _ _ _ arm entry post pending current)
  | release p a entry row pick =>
    have one : Drain g.window g.method i.disk [p] (release i.disk p) :=
      .step entry pick .done
    refine ⟨good.drain one, held, ?_⟩
    intro v need img
    let ⟨f, after⟩ := img.release (off_source ok good need entry row pick img)
    exact ⟨after, f.preserves (img.covered good.inventory)⟩

theorem Cleanup.safe (run : Cleanup c g h j xs) (ok : Ready g.window)
    (good : Sound c g.window.latest id h) : Cleaned c g id h j := by
  induction run with
  | nil =>
    exact ⟨good, fun _ _ m => ⟨m, rfl⟩, fun _ _ img =>
      ⟨img, (Frame.refl _ _ _).preserves (img.covered good.inventory)⟩⟩
  | snoc before last ih =>
    let ⟨mid, privateFrame, shared⟩ := ih
    let ⟨final, still, protectedPages⟩ := task last ok mid
    refine ⟨final, ?_, ?_⟩
    · intro p pin mem
      let ⟨member, same⟩ := privateFrame p pin mem
      let ⟨member', same'⟩ := still p pin member
      exact ⟨member', same'.trans same⟩
    · intro v need img
      have early := shared v need img
      have late := protectedPages v need early.1
      exact ⟨late.1,
        (early.2.1.trans late.2.1).preserves (img.covered good.inventory)⟩

theorem cleared {q p : Nat} (src : Journal) (a : Allocation)
    (entry : erase src p q = some a) : src q = some a := by
  unfold erase at entry
  split at entry
  · cases entry
  · exact entry

theorem Service.callbacks (step : Service c g i j xs) :
    Callbacks g i j xs := by
  cases step with
  | allocate | free | write =>
    exact ⟨.nil, fun _ m => (by cases m), fun _ m => (by cases m), fun _ _ e => e,
      fun _ _ _ e _ _ => e⟩
  | adopt p a _ entry _ _ current =>
    refine ⟨.nil, fun _ m => (by cases m), fun _ m => (by cases m),
      fun _ _ => cleared _ _, ?_⟩
    intro q b k hit row _
    have ne : q ≠ p := by
      intro same
      subst q
      have eq := Option.some.inj (entry.symm.trans hit)
      subst b
      rw [current] at row
      cases row
    exact (ite_eq_right ne).trans hit
  | release p a entry row pick =>
    refine ⟨.cons (fun _ m => by cases m) .nil, ?_, ?_, fun _ _ => cleared _ _, ?_⟩
    · intro q m
      have eq := List.mem_singleton.mp m
      subst q
      exact ⟨a, entry, row, pick⟩
    · intro q m
      exact ite_eq_left (List.mem_singleton.mp m)
    · intro q _ _ hit _ missed
      have ne : q ≠ p := fun eq => missed (List.mem_singleton.mpr eq)
      exact (ite_eq_right ne).trans hit

theorem Callbacks.trans {ys : List Nat}
    (left : Callbacks g h i xs) (right : Callbacks g i j ys) :
    Callbacks g h j (xs ++ ys) := by
  refine ⟨List.pairwise_append.mpr ⟨left.unique, right.unique, ?_⟩,
    ?_, ?_, fun p a e => left.retained p a (right.retained p a e), ?_⟩
  · intro p hp q hq eq
    subst q
    let ⟨_, entry, _⟩ := right.source p hq
    rw [left.removed p hp] at entry
    cases entry
  · intro p mem
    cases List.mem_append.mp mem with
    | inl l => exact left.source p l
    | inr r =>
      let ⟨a, entry, prop⟩ := right.source p r
      exact ⟨a, left.retained p a entry, prop⟩
  · intro p mem
    cases List.mem_append.mp mem with
    | inr r => exact right.removed p r
    | inl l =>
      cases entry : j.disk.journal p with
      | none => rfl
      | some a =>
        have present := right.retained p a entry
        rw [left.removed p l] at present
        cases present
  · intro p a k hit row missed
    have mid := left.untouched p a k hit row
      (fun h => missed (List.mem_append.mpr (.inl h)))
    exact right.untouched p a k mid row (fun h => missed (List.mem_append.mpr (.inr h)))

theorem Cleanup.callbacks (run : Cleanup c g h j xs) :
    Callbacks g h j xs := by
  induction run with
  | nil =>
    exact ⟨.nil, fun _ m => (by cases m), fun _ m => (by cases m), fun _ _ e => e,
      fun _ _ _ e _ _ => e⟩
  | snoc _ step ih => exact ih.trans step.callbacks

theorem cleanupLaw : CleanupLaw :=
  ⟨fun _ _ f _ rows => nextRow f rows, fun _ _ => survivesNow,
    trimmed, fun _ _ _ _ _ _ ok good run => ⟨run.safe ok good, run.callbacks⟩⟩

end MVCC.Isolation

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ServiceOpsClient
import NativeSweepProof
import MemoryOpsProof
import FileSpaceProof
import CleanupProof

namespace MVCC.ServiceOps
open Reclaim Isolation

variable {c : Config} {g : Stage} {id p : Nat} {h i j : Work} {x y : State}
  {r : Allocation} {xs : List Nat} {base : Nat} {d : Disk} {u : Unpersisted.State}

theorem sameJournal (m : Unpersisted.Matches base d u) {t : Disk}
    (eq : t.journal = d.journal) : Unpersisted.Matches base t u := by
  refine ⟨?_, ?_, m.index, m.once, ?_⟩
  · rw [eq]; exact m.live
  · rw [eq]; exact m.system
  · rw [eq]; exact m.stored

theorem currentErase (fresh : Current h x)
    (eq : j.disk.journal = erase h.disk.journal p)
    (cleared : y.pending = Unpersisted.erase x.pending p) : Current j y := by
  intro q post a entry
  rw [eq, erase] at entry
  cases Nat.decEq q p with
  | isTrue same => rw [ite_eq_left same] at entry; cases entry
  | isFalse ne =>
    rw [ite_eq_right ne] at entry
    simp only [cleared, Unpersisted.erase, ite_eq_right ne] at post
    exact fresh q post a entry

-- A durable sweep may see much newer rows than the fallback. The
-- ancestor entry ensures that none of those rows can be selected.
-- The deferred branch, in contrast, has already passed the claim.
theorem pendingEq {w : Window} {method : Method} (ready : Ready w)
    (ok : r.WellFormed w.latest) (pick : Selected w method r) :
    pending w r = conditional method := by
  let ⟨k, row, sel⟩ := pick
  let ⟨born, old⟩ := ok.2.2 k row
  have cold (le : k.id ≤ w.durable) : pending w r = false :=
    decide_eq_false (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt born) le))
  have hot (hit : canClaim w r) : pending w r = true :=
    decide_eq_true (volatile.mp hit)
  have before {n} (hit : k.id < limit n w.pins) : pending w r = false :=
    cold (durable_safe (v := ⟨.data, w.durable, none⟩) ready
      (.inr (.inl rfl)) old hit)
  cases method with
  | queued scan =>
    cases scan with
    | mk phase table =>
      cases phase with
      | deferred => exact hot sel.2
      | durable n => exact before (n := n) sel.1.upper
      | after purge =>
        apply before (n := w.latest + 1)
        have hit := sel.1.upper
        change k.id < high w (.after purge) at hit
        simp only [high] at hit
        split at hit
        · exact hit
        · exact Nat.lt_of_lt_of_le hit (Nat.min_le_left _ _)
  | direct mode =>
    cases mode with
    | immediate => exact cold (Nat.le_of_eq (sel.2.1.trans sel.2.2.symm))
    | deferred => exact hot sel.2.2

theorem reply (ready : Ready g.window) (ok : Sound c g.window.latest id h)
    (matchSet : Aligned c g.window.durable h x) (entry : h.disk.journal p = some r)
    (pick : Selected g.window g.method r) : Reply g x p := by
  have eq : x.pending.pages p = conditional g.method := by
    rw [matchSet.recent.live, Unpersisted.recent, entry]
    exact pendingEq ready (ok.inventory.2 p r entry).2 pick
  refine ⟨eq, ?_, ?_⟩
  · intro yes
    rw [Unpersisted.result, eq, yes]
    rfl
  · let ⟨bits, m⟩ := matchSet.memory.shards
    change Shards.has _ _ = false
    rw [m.shardHas]
    simp [ok.notPrivate entry]

theorem missed (m : Unpersisted.Matches base d u)
    (miss : u.pages p = false) :
    Unpersisted.Matches base (release d p) u := by
  have lost := m.forget p
  refine ⟨?_, ?_, m.index, m.once, ?_⟩
  · intro q
    simp only [← lost.live, Unpersisted.erase]
    split
    · rename_i eq
      exact eq.symm ▸ miss
    · rfl
  · intro q
    simp only [← lost.system, Unpersisted.erase]
    split
    · rename_i eq
      subst q
      rw [m.system, Unpersisted.postPage, ← m.live, miss]; rfl
    · rfl
  · intro q n recorded
    let ⟨live, a, entry, family, birth⟩ := m.stored q n recorded
    have ne : q ≠ p := fun e => Bool.false_ne_true (miss.symm.trans (e ▸ live))
    refine ⟨live, a, ?_, family, birth⟩
    simp only [release, erase, ite_eq_right ne, entry]

theorem attach {ys : List Nat} (a : Cleanup c g h i xs) (b : Cleanup c g i j ys) :
    Cleanup c g h j (xs ++ ys) := by
  induction b with
  | nil => rw [List.append_nil]; exact a
  | snoc _ op ih => rw [← List.append_assoc]; exact .snoc ih op

theorem adoption (ready : Ready g.window) (ok : Sound c g.window.latest id h)
    (matchSet : Aligned c g.window.durable h x) (current : Current h x)
    (armed : g.irreversible = some g.window.durable) (ps : List Nat) (once : ps.Nodup)
    (live : ∀ p, p ∈ ps → x.pending.post p = true) :
    let j := ps.foldl (fun i p => i.adopt c p) h
    let y := ps.foldl State.adopt x
    claimed x ps ∧ Cleanup c g h j [] ∧ Aligned c g.window.durable j y ∧ Current j y := by
  induction ps generalizing h x with
  | nil => exact ⟨True.intro, .nil, matchSet, current⟩
  | cons p ps ih =>
    let ⟨away, rest⟩ := List.nodup_cons.mp once
    have flag := live p (.head _)
    have hit := flag
    rw [matchSet.recent.system, Unpersisted.postPage, Bool.and_eq_true] at hit
    have yes := (matchSet.recent.live p).trans hit.1
    let ⟨a, entry, newer⟩ := (matchSet.recent.hit p).mp yes
    have post := hit.2
    rw [entry] at post
    have step : Service c g h (h.adopt c p) [] :=
      .adopt p a armed entry post newer (current p flag a entry)
    have fresh := ok.notPrivate entry
    have next : Aligned c g.window.durable (h.adopt c p) (x.adopt p) :=
      ⟨⟨matchSet.memory.hash, matchSet.memory.blocks, matchSet.memory.contents,
        matchSet.memory.record fresh,
        ⟨matchSet.memory.tracker.1,
          fun q mem => .tail _ (matchSet.memory.tracker.2 q mem)⟩⟩,
        sameJournal (matchSet.recent.forget p) rfl⟩
    have later (q : Nat) (mem : q ∈ ps) : (x.adopt p).pending.post q = true := by
      have ne : q ≠ p := fun eq => away (eq ▸ mem)
      simp only [State.adopt, Unpersisted.erase, ite_eq_right ne]
      exact live q (.tail _ mem)
    let ⟨calls, todo, aligned, remains⟩ := ih (task step ready ok).1 next
      (currentErase current rfl rfl) rest later
    refine ⟨⟨?_, calls⟩, attach (.snoc .nil step) todo, aligned, remains⟩
    rw [Unpersisted.result, yes]
    rfl

theorem begin (ready : Ready g.window) (ok : Sound c g.window.latest id h)
    (matchSet : Aligned c g.window.durable h x) (current : Current h x)
    (ps : List Nat) (taken : owns g x ps) :
    let j := ps.foldl (fun i p => i.adopt c p) h
    let y := ps.foldl State.adopt x
    claimed x ps ∧ Cleanup c g h j [] ∧ Aligned c g.window.durable j y ∧
      Current j y ∧ (g.irreversible = none → ∀ p, h.adopted p = none → j.adopted p = none) := by
  unfold owns at taken
  cases arm : g.irreversible <;> rw [arm] at taken
  · change ps = [] at taken
    subst ps
    exact ⟨True.intro, .nil, matchSet, current, fun _ _ e => e⟩
  · have go := arm.trans (congrArg some taken.1)
    let ⟨calls, path, aligned, remains⟩ :=
      adoption ready ok matchSet current go ps taken.2.1 (fun p h => (taken.2.2 p).mp h)
    exact ⟨calls, path, aligned, remains, fun eq => by cases eq⟩

theorem released {bits free} (ready : Ready g.window)
    (ok : Sound c g.window.latest id i) (link : Aligned c g.window.durable i y)
    (entry : i.disk.journal p = some r)
    (pick : Selected g.window g.method r)
    (give : BitmapPool.Release (y.alloc.arena i) y.alloc.bitmap p bits free) :
    let t := { i with disk := release i.disk p }
    let z := y.returned g p bits free
    Aligned c g.window.durable t z ∧ (Current i y → Current t z) := by
  have blocks := link.memory.release ok (ok.inventory.2 _ _ entry).1 give
  have flags := reply ready ok link entry pick
  unfold State.returned
  cases cond : conditional g.method with
  | true =>
    exact ⟨⟨⟨link.memory.hash, blocks, give.2.1, link.memory.shards,
      link.memory.tracker⟩, link.recent.forget p⟩, fun fresh => currentErase fresh rfl rfl⟩
  | false =>
    let ⟨b, shards⟩ := link.memory.shards
    have miss := flags.1.trans cond
    have absent := ok.notPrivate entry
    have same : ({ i.ledger with bits := b } : Ledger).remove p =
        { i.ledger with bits := b } := by
      have keep : (i.ledger.members.filter fun q => q != p) = i.ledger.members :=
        List.filter_eq_self.mpr (fun q mem => bne_iff_ne.mpr (fun e => absent (e ▸ mem)))
      simp only [Ledger.remove, keep]
    have erased := shards.erase p
    rw [same] at erased
    refine ⟨⟨⟨link.memory.hash, blocks, give.2.1, ⟨b, erased⟩,
      link.memory.tracker⟩, missed link.recent miss⟩, ?_⟩
    intro fresh q post a found
    change (erase i.disk.journal p) q = some a at found
    unfold erase at found
    split at found
    · cases found
    · exact fresh q post a found

theorem preserved {z target} (op : MemoryOps.Call c i y.alloc j z target) :
    j.disk.journal = i.disk.journal ∧
      ∀ q, i.adopted q = none → j.adopted q = none := by
  cases op with
  | free p =>
    refine ⟨rfl, ?_⟩
    intro q h
    simp [Work.free, erase, h]
  | _ => exact ⟨rfl, fun _ e => e⟩

theorem Run.refine (path : Run c g h x j y xs)
    (ready : Ready g.window) (ok : Sound c g.window.latest id h)
    (link : Aligned c g.window.durable h x) (fresh : Current h x)
    (valid : Extracted g h xs) :
    Cleanup c g h j xs ∧ Aligned c g.window.durable j y ∧ Current j y ∧
      (g.irreversible = none → ∀ p, h.adopted p = none → j.adopted p = none) := by
  induction path with
  | start ps taken => exact (begin ready ok link fresh ps taken).2
  | system _ op borrow ih =>
    let ⟨before, inv, now, noneYet⟩ := ih valid
    let ⟨next, _, cleanup⟩ := op.refine (before.safe ready ok).1 inv.memory
    have old := preserved op
    have all := attach before (cleanup g borrow)
    rw [List.append_nil] at all
    refine ⟨all, ⟨next, sameJournal inv.recent old.1⟩, ?_,
      fun arm q absent => old.2 q (noneYet arm q absent)⟩
    intro q post a entry
    rw [old.1] at entry
    exact now q post a entry
  | trim _ _ move ih =>
    obtain ⟨before, inv, now, noneYet⟩ := ih valid
    have available := (inv.memory.ready (before.safe ready ok).1).2
    obtain ⟨_, _, _, cut⟩ := move.steps
    have path := cut.matching inv.memory.contents available move.bits
    exact ⟨before, ⟨⟨inv.memory.hash, .trans inv.memory.blocks path, move.bits.1,
      inv.memory.shards, inv.memory.tracker⟩, inv.recent⟩, now, noneYet⟩
  | @callback i t ps bits free _ p give ih =>
    let ⟨once, _, apart⟩ := List.nodup_append.mp valid.1
    let ⟨before, inv, now, noneYet⟩ := ih
      ⟨once, fun _ mem => valid.2 _ (List.mem_append_left _ mem)⟩
    let ⟨a, original, row, pick⟩ := valid.2 p (List.mem_append_right _ (.head _))
    have entry : i.disk.journal p = some a := by
      let ⟨k, key, _⟩ := pick
      exact before.callbacks.untouched p a k original key
        (fun mem => apart p mem p (.head _) rfl)
    let ⟨next, remains⟩ := released ready (before.safe ready ok).1 inv entry pick give
    exact ⟨.snoc before (.release p a entry row pick), next, remains now, noneYet⟩

theorem law : Law := by
  intro c g id h x ready ok link fresh
  exact ⟨fun ps taken => (begin ready ok link fresh ps taken).1,
    fun _ _ => reply ready ok link, fun _ _ _ run => run.refine ready ok link fresh⟩

end MVCC.ServiceOps

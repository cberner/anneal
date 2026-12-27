-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PinProof
import AllocatorViewProof
import DeferredQueueProof

namespace MVCC.Reclaim.Checks
open Pages

-- Register four deferred epochs, including the birth at 5 without a
-- work flag. Dropping those four pins must leave one independent
-- active reader and two persistent savepoint references intact.
def pushed (t : Tracker Nat) (id : Nat) (flag : Bool) :=
  t.publish id .deferred flag []

def vol := pushed (pushed (pushed (pushed Tracker.empty 5 false)
  6 true) 7 true) 8 false

theorem ancestorRefs :
    vol.pending = [8, 7, 6, 5] ∧ vol.work = [7, 6] ∧
    (CommitCode.unpin (rows 4 vol.pending)).bind (releasePins 4 2 7) = some 3 ∧
    (CommitCode.unpin (rows 4 vol.pending)).bind (releasePins 4 2 6) = some 2 ∧
    (CommitCode.unpin (rows 4 vol.pending)).bind (releasePins 4 2 5) = none ∧
    (vol.publish 9 .immediate false [6]).work = [7] ∧
    (vol.publish 9 .immediate false [6]).pending = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Two readers at the inclusive boundary. A newer reader shares their
-- page. The first registration leaves first, followed by the newest.
def snap (i : Nat) : Snapshot Nat := ⟨i, some ⟨2, 0, 1⟩, 1⟩
def readers := ((Readers.empty.install (snap 6)).install (snap 6)).install (snap 8)
def dropReader (r : Readers Nat) (i n : Nat) :=
  let h : Handle := ⟨i, .transaction⟩
  r.release i ⟨snap n, [h]⟩ h

def w : Window := ⟨4, 8, readers.keys, vol.pending, vol.work⟩
def empty : Window := ⟨4, 4, [], [], []⟩
def old := dropReader readers 0 6
def remaining := dropReader old 2 8

theorem drops :
    w.refs = [8, 6, 6] ∧ readers.count 6 = 2 ∧ old.keys = [8, 6] ∧
    old.count 6 = 1 ∧ remaining.keys = [6] ∧
    (dropReader remaining 1 6).keys = [] ∧
    argument { w with refs := remaining.keys } (.deferred 10) = some 7 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ready : Ready w := by
  refine ⟨by decide, fun _ => by decide, ?_, ?_⟩
  · intro i hi
    rw [drops.1] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h <;> subst i <;> decide
  · intro i hi _
    rw [drops.1] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h <;> subst i <;> decide

def scan : Scan := ⟨.deferred 10, fun _ _ => True⟩
def freed : Allocation := ⟨.data, 5, some ⟨6, 3⟩, false⟩
def kept : Allocation := ⟨.data, 3, none, false⟩

-- A transaction-id gap, durable ancestor, nonempty and empty secondary
-- sets, post-commit clamp, last allowed row and first forbidden row.
theorem cutoffs :
    argument empty (.durable 10) = some 10 ∧
    argument empty (.deferred 10) = some 10 ∧
    argument empty (.after sentinel) = some 5 ∧
    argument empty (.after 3) = some 4 ∧
    argument w (.durable 10) = some 5 ∧
    argument w scan.phase = some 7 ∧
    (∀ f, eligible w scan f ⟨6, 3⟩) ∧
    (∀ f, ¬eligible w scan f ⟨7, 0⟩) ∧
    (∀ f, ¬eligible { w with work := [8] } scan f ⟨6, 3⟩) ∧
    ¬eligible w { scan with present := fun _ i => i ≠ 1 } .system ⟨6, 3⟩ ∧
    ¬canClaim w { freed with born := 4 } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro f
    refine ⟨7, rfl, (between _ _ _).mpr ⟨by decide, by decide⟩, ?_⟩
    cases f with
    | data => decide
    | system => exact ⟨by decide, fun _ _ => True.intro⟩
  · intro f eligible
    exact (Nat.lt_irrefl 7) eligible.upper
  · intro f h
    have lowBound := ((bounds _ _ _ _ f).2.1.mp h).1.1
    exact (by decide : ¬8 ≤ 6) lowBound
  · intro h
    have present := ((bounds _ _ _ _ .system).2.1.mp h).2.2
    exact present 1 (by decide) rfl
  · exact fun h => (Nat.lt_irrefl 4) (volatile.mp h)

def s := ((Saves.empty.add (snap 4) false).add (snap 6) true).settle true
def t := s.add (snap 8) false
def back := t.restore (Saves.empty.fresh (snap 4) false)

-- Aborting revives a staged deletion. On commit the invalidated
-- ephemeral guard pins its pages until Drop, even past the purge.
theorem savepoints :
    back.horizon = 4 ∧ (back.settle false).pins = [snap 8, snap 6, snap 4] ∧
    (back.settle true).pins = [snap 8, snap 4] ∧
    ((back.settle true).drop 0).pins = [snap 8] ∧
    ((back.settle true).drop 0).horizon = sentinel ∧
    ((t.add (snap 8) true).settle false).pins = t.pins ∧
    (((t.settle true).delete 1).settle false).pins = t.pins :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Retire 0, merge with its unused buddy 1 and issue one order-1 page.
-- The pins at 4, 6 and 8 all name the same immutable page 2.
def pool : Arena := ⟨fun _ => none, [Buddy.whole 0 0 1]⟩
def half := Buddy.issue pool 2 [9] [page 3, Buddy.whole 0 0 0]
def disk : Disk :=
  ⟨Buddy.issue half 0 [5] [page 1, page 3],
    fun p => if p = 0 then some freed else if p = 2 then some kept else none⟩
def after := release disk 0
def merged := 576460752303423488
def noEdges : Links := fun _ _ _ _ _ => False

theorem inventory : Inventory 1 8 disk := by
  have init : Buddy.Valid 1 pool := by
    refine ⟨⟨by decide, (fun _ _ e => by cases e), ?_⟩,
      .cons (fun _ h => by cases h) .nil, ?_⟩
    · intro p q m
      let ⟨_, e⟩ := m
      cases e
    · intro _ _ _ m
      let ⟨_, e⟩ := m
      cases e
  have first : Buddy.Grant pool 2 [page 3, Buddy.whole 0 0 0] :=
    .trans .split (.trans (.reorder (.swap _ _ _)) .split)
  have second : Buddy.Grant half 0 [page 1, page 3] :=
    .trans (.reorder (.swap _ _ _)) .split
  have middle : Buddy.Valid 1 half :=
    init.issue first ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩
  refine ⟨middle.issue second ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩, ?_⟩
  intro p a h
  change (if p = 0 then some freed else if p = 2 then some kept else none) =
    some a at h
  split at h
  · rename_i eq
    subst p
    have same := Option.some.inj h
    subst a
    refine ⟨⟨[5], rfl⟩, by decide, (fun e => by cases e), ?_⟩
    intro k e
    have key := Option.some.inj e
    subst k
    exact ⟨by decide, by decide⟩
  · split at h
    · rename_i eq
      subst p
      have same := Option.some.inj h
      subst a
      exact ⟨⟨[9], rfl⟩, by decide, (fun e => by cases e), fun _ e => by cases e⟩
    · cases h

theorem shared (id : Nat) (h : 3 ≤ id) :
    Image noEdges disk (userView (snap id)) := by
  intro p reach
  let ⟨_, path⟩ := reach
  cases path with
  | child _ _ edge => cases edge
  | root entry =>
    let ⟨tree, e, atP⟩ := entry
    cases e
    subst p
    exact ⟨kept, rfl, rfl, h, fun _ e => by cases e⟩

theorem reuse :
    Drain w (.queued scan) disk [0] after ∧
    (∀ id, id = 4 ∨ id = 6 ∨ id = 8 →
      Unchanged noEdges disk after (userView (snap id)) ∧
      Clear noEdges (seed (snap id).root) disk.arena.store merged) ∧
    Buddy.Valid 1 (Buddy.issue after.arena merged [7, 8] [page 3]) := by
  have run : Drain w (.queued scan) disk [0] after :=
    .step (a := freed) rfl ⟨⟨6, 3⟩, rfl, cutoffs.2.2.2.2.2.2.1 .data,
      volatile.mpr (by decide)⟩ .done
  have grant : Buddy.Grant after.arena merged [page 3] :=
    Buddy.Prepare.merge (p := page 0)
  have result := run.safe ready inventory
  refine ⟨run, ?_, result.1.1.issue grant
    ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩⟩
  intro id casesId
  have pin : Protected w (userView (snap id)) := by
    rcases casesId with h | h | h <;> subst id
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨rfl, by decide⟩)
    · exact .inl rfl
  have lo : 3 ≤ id := by rcases casesId with h | h | h <;> subst id <;> decide
  have frame := result.2.2.2.2 noEdges _ pin (shared _ lo)
  exact ⟨frame.1, (frame.2.2 _ _ grant).2⟩

-- Start with all filter bits set after an earlier ledger drain.
-- Merge the free buddies, issue and return the parent, then withdraw
-- the block before the next request. Neither the stale filter nor the
-- changed bitmap gives the writer permission on page 2.
def cfg : Config := ⟨1, fun _ => 0, noEdges⟩
def base := Work.start after 9
def real := view base [page merged, page 3] (fun _ => true)
def allocated := real.issue cfg merged [7, 8] [page 3]
def withdrawn := view (allocated.free merged) [page 3] (fun _ => true)

theorem views :
    real.ledger.uncommitted cfg.hash 2 = some false ∧
    withdrawn.ledger.uncommitted cfg.hash merged = some false ∧
    ∃ j, Actions cfg none base j ∧ Represents cfg j withdrawn ∧
      Agreement cfg j withdrawn ∧ Unchanged noEdges after j.disk (userView (snap 6)) := by
  have result := reuse.1.safe ready inventory
  have ok : Sound cfg 8 9 base := Sound.start result.1 9
  have initial : Represents cfg base real :=
    viewLaw.1 _ _ _ _ _ (Buddy.Prepare.merge (p := page 0))
  have run : Execution cfg none real withdrawn :=
    .arrange (.action (.action .nil
      (.issue merged [7, 8] [page 3] (Buddy.reflexive _ _)
        ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩)) (.free merged rfl))
      (.change [page 3] _ .shrink ⟨.nil, fun _ m => by cases m⟩)
  let ⟨j, ops, good, aligned, _, agree⟩ := (viewLaw.2 _ _ _ _ _ ok initial).2.2 _ _ run
  exact ⟨rfl, rfl, j, ops, aligned, agree,
    (good.2.2 _ trivial (reuse.2.1 6 (.inr (.inl rfl))).1.1).2.2⟩

-- The first filter diverts 1 and 3. Page 2 requires a stored row.
-- While reserving it, the table also retires pages 4 and 5. The
-- callback order reflects chunks drained from the back of the vector.
def mixed : DeferredQueue := ⟨[1, 2, 3], [4, 5], [2, 4, 5]⟩
def unpersisted (n : Nat) := n % 2 == 1

theorem diverted :
    mixed.waiting unpersisted = [2] ∧
    mixed.execute unpersisted = some [1, 3, 5] ∧
    mixed.saved unpersisted = [2, 4] ∧
    ¬4 ∈ mixed.direct unpersisted :=
  ⟨rfl, rfl, rfl, by decide⟩

end MVCC.Reclaim.Checks

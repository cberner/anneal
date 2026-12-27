-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Overlap

namespace MVCC.Isolation.Schedule
open Reclaim

-- Alternate ends across a rollback and a successful replacement.
-- Exhaustion remains stable while the original page is retired.
def group := reg [value, key, iter, table]
def twoPairs := durable.collect 0 group (.row true)

theorem pinned : durable.owns 0 table snapshot ∧ durable.owns 0 iter snapshot ∧
    durable.owns 0 key snapshot ∧ durable.owns 0 value snapshot :=
  ⟨⟨group, rfl, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩,
   ⟨group, rfl, .tail _ (.tail _ (.head _)), rfl⟩,
   ⟨group, rfl, .tail _ (.head _), rfl⟩, ⟨group, rfl, .head _, rfl⟩⟩

theorem firstStep : Walk db privateCopy.acquire 0 .unbounded .unbounded false
    [false] [some ([3], [40])] pairRead iter :=
  .next false (.begin tableOpen rangeOpen rfl (.inr rfl)) closeParent rfl
    (g := reg [iter, table]) rfl (.head _) (.inr rfl) firstScan

theorem after : db.read durable.store snapshot.root allRows (.rows oldRows) :=
  Maps.observed (dir := dir) (r := root 0) (m := pair 40)
    (leaf (s := durable.store) (p := 0) (v := 40) rfl) rfl allRows

theorem walk : Walk db privateCopy.acquire 0 .unbounded .unbounded false
    [false, true, true, false] [some ([3], [40]), some ([7], [70]), none, none]
    twoPairs iter := by
  have two := firstStep.next true replaced rfl (g := group)
    rfl (.tail _ (.tail _ (.head _))) (.inr rfl) after
  let users := reg [⟨6, .value⟩, ⟨5, .value⟩, value, key, iter, table]
  have live : iter ∈ users.users :=
    .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have three := two.next true .nil rfl (g := users) rfl live (.inr rfl) after
  exact three.next false .nil rfl (g := users) rfl live (.inr rfl) after

-- Continue a clone after dropping the original. The first forward
-- yield has already consumed key 3, even though the clone is fresh.
def cloneIter : Handle := ⟨5, .ownedRange⟩
def cloned := attach durable group.users .ownedRange
def alone := drop cloned (cloneIter :: group.users) iter
def withClone := alone.collect 0 (reg [cloneIter, value, key, table]) (.row false)

theorem cloneWalk : Walk db privateCopy.acquire 0 .unbounded .unbounded false
    [false, false] [some ([3], [40]), some ([7], [70])] withClone cloneIter := by
  have copied : Reading db durable (.attach 0 iter cloneIter) cloned :=
    .attach iter .ownedRange (g := group) rfl
      (.tail _ (.tail _ (.head _))) True.intro True.intro
  have kept := firstStep.clone replaced rfl copied rfl
  have closed : History db cloned [.read (.drop 0 iter)] alone :=
    .snoc .nil (.read (.drop iter (g := reg (cloneIter :: group.users)) rfl
      (.tail _ (.tail _ (.tail _ (.head _))))))
  exact kept.next false closed rfl (g := reg [cloneIter, value, key, table])
    rfl (.head _) (.inr rfl) after

-- This cursor is distinct from the double-ended range in walk.
-- Its first movement occurs after the replacement publication, and
-- the next writer starts before the direction changes.
def cursor : Handle := ⟨5, .cursor⟩
def position := attach durable group.users .cursor
def beginning : Gap.Seek := ⟨false, .unbounded⟩
def leftmost : Gap := ⟨[], oldRows⟩

theorem atStart : Gap.read db position.store snapshot.root beginning leftmost :=
  ⟨rfl, Maps.observed (dir := dir) (r := root 0) (m := pair 40)
    (leaf (s := durable.store) (p := 0) (v := 40) rfl) rfl allRows⟩

theorem reversal : Gap.Tour db privateCopy.acquire 0 cursor beginning
    [.next, .prev, .peekPrev, .peekNext, .next, .next, .next, .peekPrev]
    [some ([3], [40]), some ([3], [40]), none, some ([3], [40]),
     some ([3], [40]), some ([7], [70]), none, some ([7], [70])] position.start := by
  have after := (holdingOk.snoc tookPair).append replaced
  have opened := after.snoc (.read (.attach table .cursor (i := 0) (g := group)
    rfl (.tail _ (.tail _ (.tail _ (.head _)))) True.intro True.intro))
  have live : position.owns 0 cursor snapshot :=
    ⟨reg (cursor :: group.users), rfl, .head _, rfl⟩
  have one : Gap.Tour db privateCopy.acquire 0 cursor beginning [.next]
      [some ([3], [40])] position :=
    .call .next .begin opened live rfl atStart (Gap.executed _ _)
  have writer : History db position [.start] position.start :=
    .snoc .nil (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩)
  have two := one.call .prev writer live rfl atStart (Gap.executed _ _)
  have three := two.call .peekPrev .nil live rfl atStart (Gap.executed _ _)
  have four := three.call .peekNext .nil live rfl atStart (Gap.executed _ _)
  have five := four.call .next .nil live rfl atStart (Gap.executed _ _)
  have six := five.call .next .nil live rfl atStart (Gap.executed _ _)
  have seven := six.call .next .nil live rfl atStart (Gap.executed _ _)
  exact seven.call .peekPrev .nil live rfl atStart (Gap.executed _ _)

theorem boundExamples :
    (Gap.start db (pair 40) ⟨false, .included [3]⟩).entry .next = some ([3], [40]) ∧
    (Gap.start db (pair 40) ⟨false, .excluded [3]⟩).entry .next = some ([7], [70]) ∧
    (Gap.start db (pair 40) ⟨true, .included [7]⟩).entry .prev = some ([7], [70]) ∧
    (Gap.start db (pair 40) ⟨true, .excluded [7]⟩).entry .prev = some ([3], [40]) :=
  ⟨rfl, rfl, rfl, rfl⟩

def later : Snapshot Map := ⟨3, root 1, pair 50⟩
def point : Handle := ⟨5, .value⟩
def owned := durable.collect 0 group .point
def seen := owned.acquire
def byTable := drop seen [point, value, key, iter, table] iter
def byResults := drop byTable [point, value, key, table] table
def byPair := drop byResults [point, value, key] point
def byValue := drop byPair [value, key] key
def gone := drop byValue [value] value
def releases : List (Event Map) :=
  [.read (.owned 0 table (.get [3] [40])), .read (.begin 6), .read (.drop 0 iter),
    .read (.drop 0 table), .read (.drop 0 point), .read (.drop 0 key),
    .read (.drop 0 value)]

theorem released : History db durable releases gone := by
  have old : db.read durable.store snapshot.root (.point [3]) (.point (some [40])) :=
    Maps.observed (dir := dir) (r := root 0) (m := pair 40)
      (leaf (s := durable.store) (p := 0) (v := 40) rfl) rfl (.point [3])
  have get : History db durable [.read (.owned 0 table (.get [3] [40]))] owned :=
    .snoc .nil (.read (.owned table (.get [3] [40]) (g := group)
      rfl (.tail _ (.tail _ (.tail _ (.head _)))) rfl old))
  have newRead := get.snoc (.read .begin)
  have left := newRead.snoc (.read (.drop iter (i := 0)
    (g := reg [point, value, key, iter, table])
    rfl (.tail _ (.tail _ (.tail _ (.head _))))))
  have results := left.snoc (.read (.drop table (i := 0)
    (g := reg [point, value, key, table]) rfl (.tail _ (.tail _ (.tail _ (.head _))))))
  have pairOnly := results.snoc (.read (.drop point (i := 0)
    (g := reg [point, value, key]) rfl (.head _)))
  have last := pairOnly.snoc (.read (.drop key (i := 0)
    (g := reg [value, key]) rfl (.tail _ (.head _))))
  exact last.snoc (.read (.drop value (i := 0) (g := reg [value]) rfl (.head _)))

theorem independent : byResults.owns 0 point snapshot ∧
    byValue.owns 0 value snapshot ∧ gone.db.readers.active 0 = none :=
  ⟨⟨reg [point, value, key], rfl, .head _, rfl⟩,
    ⟨reg [value], rfl, .head _, rfl⟩, rfl⟩

def retire : Allocation := ⟨.data, 1, some ⟨3, 0⟩, false⟩
def sweep : Scan := ⟨.durable 4, fun _ _ => False⟩
def cleaned : Work :=
  { gone.start.work with disk := Reclaim.release gone.start.disk 0 }
def reuse := cleaned.issue cfg 0 raw []
def endSweep : Flush :=
  { flush reuse (fun _ => false) with
    system := some ⟨0, 0, 1⟩
    owner := fun _ => .system
    extracted := [0] }
def final := install gone.start (Writers.start gone.db)
  (.normal .immediate) endSweep false

-- The reader at id 3 does not block row 3. Even one yielded
-- value at id 1 does. Reuse the old page in the same
-- cleanup pass, before the new header is published.
theorem boundary :
    ¬Selected byValue.window (.queued sweep) retire ∧
      Selected gone.window (.queued sweep) retire := by
  constructor
  · intro h
    let ⟨k, key, eligible, _⟩ := h
    have eq : k = ⟨3, 0⟩ := (Option.some.inj key).symm
    subst k
    exact (by decide : ¬3 < 2) eligible.upper
  · exact ⟨⟨3, 0⟩, rfl, ⟨4, rfl, .inl (by decide)⟩, True.intro⟩

theorem sweepOk :
    Prepared db gone.start (Writers.start gone.db) (.normal .immediate) endSweep := by
  refine ⟨(fun h => by cases h), rfl, ?_, (fun h => by cases h), ?_, ⟨rfl, ?_⟩,
    (fun _ h => by cases h), (fun h => by cases h), ?_, (fun h => by cases h), rfl⟩
  · have row : survives gone.start.source.id retire := by
      intro _ k eq
      have key : k = ⟨3, 0⟩ := (Option.some.inj eq).symm
      subst k
      exact Nat.le_refl _
    exact .snoc (.snoc .nil (.release 0 retire rfl row boundary.2))
      (.allocate 0 raw [] (.reorder (.refl _))
        ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩)
  · exact fun _ h => .inr ⟨rfl, h⟩
  · intro p path
    have eq := onlyLeaf (s := reuse.disk.arena.store) (p := 0) (count := 1)
      (bs := raw) (xs := single.entries) rfl rfl path
    subst p
    exact .inl ⟨.head _, rfl, rfl⟩
  · intro _
    exact noSystem (fun _ h => by cases h.1)

theorem reused : ∃ es, History db first es final ∧
    Log.correct db (Log.fromWorld db.table first) es ∧
    final.store 0 = some raw ∧
    Read db final later ∧
    db.read final.store later.root (.point [3]) (.point (some [50])) ∧
    db.read final.store later.root (.point [4]) (.point none) := by
  have before := (openingOk.snoc (.read .begin)).append holdingOk
  have old : db.read durable.store snapshot.root (.point [3]) (.point (some [40])) :=
    Maps.observed (dir := dir) (r := root 0) (m := pair 40)
      (leaf (s := durable.store) (p := 0) (v := 40) rfl) rfl (.point [3])
  have query := ((before.snoc tookPair).append replaced).snoc
    (.read (.answer (.point [3]) (.point (some [40])) pinned.1 True.intro old))
  have thru := (query.append released).snoc
    (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩)
  have run := thru.snoc (.finish (.installed .immediate endSweep false
    (w := Writers.start gone.db) rfl (fun h => by cases h) (.done sweepOk)))
  have ok := run.verify (Maps.laws dir ord) init
  have fresh : final.owns 6 ⟨6, .transaction⟩ later :=
    ⟨⟨later, [⟨6, .transaction⟩]⟩, rfl, .head _, rfl⟩
  have read := (ok.2.2.2.2 _ _ _ fresh).2
  exact ⟨_, run, ok.2.2.1, rfl, read,
    (read.2.1 _ _).mpr ⟨rfl, rfl⟩, (read.2.1 _ _).mpr ⟨rfl, rfl⟩⟩

end MVCC.Isolation.Schedule

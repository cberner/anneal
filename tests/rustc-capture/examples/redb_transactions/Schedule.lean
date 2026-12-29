-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HistoryClient
import Shards

namespace MVCC.Isolation.Schedule
open Reclaim Anneal.Redb

-- A two-page, one-table instance of the projection. Use a direct
-- directory and fixed one-byte keys and values for this small check.
-- Larger layouts, directories and comparators are parameters of
-- Maps.snapshot. The bytes here must actually decode as ordered leaves.
def fmt : Layout := ⟨8, by decide, some 1, some 1⟩
def cfg : Config := ⟨8, Shards.hash, Maps.link fmt⟩
def dir : Maps.Directory cfg fmt :=
  ⟨0, fun _ r => r.map some, fun _ _ _ => False, fun _ => rfl,
    fun _ _ _ _ => rfl, fun _ r _ h => .root (by cases r <;> exact h),
    fun _ _ _ _ _ _ _ h => h⟩

def byte (x : Blob) := (x.headD 0).toNat

def ord : KeyOrder where
  lt := fun x y => decide (byte x < byte y)
  irrefl := fun _ => decide_eq_false (Nat.lt_irrefl _)
  asymm := fun _ _ lt => decide_eq_false (Nat.not_lt_of_ge
    (Nat.le_of_lt (of_decide_eq_true lt)))
  le_lt := fun _ _ _ le lt => decide_eq_true (Nat.lt_of_le_of_lt
    (Nat.le_of_not_lt (of_decide_eq_false le)) (of_decide_eq_true lt))
  lt_le := fun _ _ _ lt le => decide_eq_true (Nat.lt_of_lt_of_le
    (of_decide_eq_true lt) (Nat.le_of_not_lt (of_decide_eq_false le)))

def db := Maps.api dir ord
abbrev Map := Contents ord
abbrev State := World Map
def single : Map := ⟨[([7], [70])], .cons (fun _ h => by cases h) .nil⟩

def pair (v : UInt8) : Map :=
  ⟨[([3], [v]), ([7], [70])],
    .cons (by
      intro e mem
      rw [(List.mem_cons.mp mem).resolve_right List.not_mem_nil]
      rfl) single.sorted⟩

def raw : Blob := [1, 0, 1, 0, 7, 70, 0, 0]
def data (v : UInt8) : Blob := [1, 0, 2, 0, 3, 7, v, 70]
def root (p : Nat) : Root := some ⟨p, 0, 2⟩

theorem leaf {s : MVCC.Store} {p : Nat} {v : UInt8}
    (bytes : s p = some (data v)) :
    Maps.tree dir s (root p) (pair v) := by
  refine ⟨0, [p], .cons List.not_mem_nil .nil,
    .leaf bytes rfl ?_ (pair v).sorted⟩
  refine ⟨by simp [pair], by change 2 ≤ 65535; decide, ?_, Nat.le_refl _⟩
  intro e mem
  simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h <;> subst e <;> exact ⟨rfl, rfl⟩

-- No branch edges can extend a path past this leaf.
theorem onlyLeaf {s : MVCC.Store} {p count : Nat} {bs xs}
    (bytes : s p = some bs) (leaf : decodePage fmt bs = some (.leaf xs))
    {q : Nat} (reach : Reach cfg.links s (seed (some ⟨p, 0, count⟩)) q) :
    q = p := by
  rcases reach with ⟨_, path⟩
  induction path with
  | root entry =>
    let ⟨_, eq, atP⟩ := entry
    cases eq
    exact atP.symm
  | child _ read edge ih =>
    rw [ih, bytes] at read
    cases read
    let ⟨_, _, branch, _⟩ := edge
    rw [leaf] at branch
    cases branch

theorem only {s : MVCC.Store} {p : Nat} {v : UInt8} (bytes : s p = some (data v))
    {q : Nat} (reach : Reach cfg.links s (seed (root p)) q) : q = p :=
  onlyLeaf (xs := (pair v).entries) bytes rfl reach

theorem gap : ∀ q, equivalent ord q [3] = true →
    lookup ord q [] = none ∧ lookup ord q single.entries = none := by
  intro q equiv
  refine ⟨rfl, ?_⟩
  have miss : ord.lt q [7] = true := by
    have le : ord.lt [3] q = false := by
      unfold equivalent at equiv
      cases a : ord.lt [3] q
      · rfl
      · rw [a, Bool.or_true] at equiv; cases equiv
    exact ord.le_lt _ _ _ le rfl
  apply lookup_miss
  intro e h
  rw [(List.mem_cons.mp h).resolve_right List.not_mem_nil]
  unfold equivalent
  rw [miss]
  rfl

def first : State := .empty (Readers.emptyMap ord) [Buddy.whole 0 0 0]
def w := Writers.start first.db
def firstPage := first.start.work.issue cfg 0 raw [Pages.page 1]
def insertSeven : Change Map :=
  change (.update [7] (some [70]) none) (some ⟨0, 0, 1⟩) single none firstPage
    (some (some ⟨0, 0, 1⟩))
def middle := first.start.edit w insertSeven firstPage
def both := firstPage.write 0 (data 40)
def insertThree : Change Map :=
  change (.update [3] (some [40]) none) (some ⟨0, 0, 1⟩) (pair 40) none both
    (some (root 0))
def filled := middle.edit (Writers.advance w insertSeven) insertThree both
def partialDraft := Writers.advance (Writers.advance w insertSeven) insertThree
def dataClosed := filled.flushed partialDraft (root 0) both
def full := Writers.finishData partialDraft (root 0) both.ledger.members

def flush (j : Work) (release : Nat → Bool) : Flush :=
  ⟨none, j, release, fun _ => 0, fun _ => .data, fun _ _ => False,
    ⟨false, false⟩, [], [],
    ⟨.disabled, []⟩, ⟨[], [], []⟩⟩

def commit := flush both (fun _ => false)
def published := install dataClosed full (.normal .deferred) commit false

theorem init : Valid db first :=
  empty ⟨by decide, .cons (fun _ h => by cases h) .nil, rfl⟩

-- A missing directory cannot create a typed table. A successful
-- directory lookup returning an empty tree can serve a genuine miss.
theorem missing :
    (∀ y, ¬Reading db first.acquire
      (.attach 0 ⟨0, .transaction⟩ ⟨1, .table⟩) y) ∧
    ∀ q v, ¬db.read first.store none q v := by
  constructor
  · intro y op
    cases op with
    | @attach i g parent k atI live dep found =>
      have eq : g = ⟨⟨0, none, Readers.emptyMap ord⟩, [⟨0, .transaction⟩]⟩ :=
        Option.some.inj atI.symm
      subst g
      cases found
  · intro _ _ read
    cases read.1

def emptyTable : Maps.Directory cfg fmt where
  role := 0
  resolve := fun _ r => r.map fun _ => none
  other := fun _ _ _ => False
  empty := fun _ => rfl
  stable := fun _ _ _ _ => rfl
  root := by
    intro _ r _ h
    cases r <;> obtain ⟨_, bad, _⟩ := h <;> cases bad
  child := fun _ _ _ _ _ _ _ edge => edge

theorem foundEmpty (s : MVCC.Store) :
    let a := Maps.api emptyTable ord
    a.admits s (root 0) .table ∧
    a.read s (root 0) (.point [4]) (.point none) ∧
    a.read s (root 0) (.scan .unbounded .unbounded false) (.rows []) := by
  have seen := Maps.observed (s := s) (dir := emptyTable) (r := root 0)
    (m := Readers.emptyMap ord) rfl rfl
  exact ⟨rfl, seen (.point [4]), seen (.scan .unbounded .unbounded false)⟩

theorem singleLeaf {s : MVCC.Store} {p : Nat} (bytes : s p = some raw) :
    db.tableTree s (some ⟨p, 0, 1⟩) single := by
  refine ⟨0, [p], .cons List.not_mem_nil .nil,
    .leaf (raw := raw) bytes rfl ?_ single.sorted⟩
  refine ⟨by simp [single], by decide, ?_, by decide⟩
  intro e mem
  rw [(List.mem_cons.mp mem).resolve_right List.not_mem_nil]
  exact ⟨rfl, rfl⟩

theorem sevenBytes : db.update first.store none (Readers.emptyMap ord) [7]
    (some [70]) none firstPage.disk.arena.store (some ⟨0, 0, 1⟩) single :=
  ⟨⟨rfl, fun _ => rfl⟩, singleLeaf (p := 0) rfl⟩

theorem inserted : Mutation db first.start insertSeven middle :=
  .update [7] (some [70]) none (some ⟨0, 0, 1⟩) (some ⟨0, 0, 1⟩) single none
    (w := w) (j := firstPage) rfl (.snoc .nil (.issue 0 raw [Pages.page 1]
      (Buddy.Prepare.split (r := 0) (i := 0) (d := 0))
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩)) rfl sevenBytes

theorem edited : Mutation db middle insertThree filled :=
  .update [3] (some [40]) none (some ⟨0, 0, 1⟩) (root 0) (pair 40) none
    (w := Writers.advance w insertSeven) (j := both) rfl
    (.snoc .nil (.write 0 (data 40) rfl rfl)) rfl
    ⟨update_at_gap [3] [] single.entries none (some [40]) gap single.sorted
      (pair 40).sorted, leaf (p := 0) (v := 40) rfl⟩

theorem dataOk : DataFlush db filled partialDraft (root 0) (some (root 0)) both :=
  ⟨rfl, (fun h => by cases h), .nil, ⟨_, rfl, rfl⟩, rfl,
    leaf (p := 0) (v := 40) rfl⟩

theorem ready : Prepared db dataClosed full (.normal .deferred) commit := by
  refine ⟨(fun h => by cases h), rfl, .nil, (fun h => by cases h), ?_,
    ⟨rfl, fun _ h => False.elim (vacant h)⟩,
    (fun _ h => by cases h), (fun h => by cases h), (fun h => by cases h),
    (fun _ => ⟨.nil, fun _ => ⟨(fun h => by cases h), fun h => by cases h.1⟩,
      fun _ => rfl, .nil⟩), ⟨rfl, (fun h => by cases h),
        (fun ⟨_, _, hit, _⟩ => by cases hit)⟩⟩
  intro p reachable
  have eq := only (s := filled.store) (p := 0) (v := 40) rfl reachable
  subst p
  exact .inl ⟨.head _, rfl, rfl⟩

theorem noSystem {u : Plan} {d : Disk} (none : ∀ p, SystemRow u d p → False) :
    Handoff ⟨.disabled, []⟩ u d :=
  ⟨.nil, fun p => ⟨fun m => False.elim (List.not_mem_nil m),
    fun h => False.elim (none p h)⟩⟩

theorem onlyData {u : Plan} {d : Disk} (sole : ∀ p, u.released p = true → p = 0)
    (old : d.journal 0 = some ⟨.data, 1, none, false⟩)
    (adopted : u.adopted 0 = none) : Handoff ⟨.disabled, []⟩ u d := by
  apply noSystem
  intro p row
  let ⟨release, a, entry, system⟩ := row
  have eq := sole p release
  subst p
  rw [old, adopted] at entry
  cases entry with
  | inl hit => cases hit; cases system
  | inr hit => cases hit

def create : List (Event Map) :=
  [.start, .change insertSeven, .change insertThree,
   .finish full (.installed .deferred false)]

theorem created : History db first create published := by
  have started : History db first [.start] first.start :=
    .snoc .nil (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩)
  exact .snoc ((started.snoc (.change inserted)).snoc (.change edited))
    (.finish (.flush dataOk (.inl rfl) (.installed .deferred commit false
      (w := full) rfl (fun _ => ⟨rfl, rfl⟩) (.done ready))))

end MVCC.Isolation.Schedule

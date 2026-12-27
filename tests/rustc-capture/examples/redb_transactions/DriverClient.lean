-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DriverProof
import Epilogue

namespace MVCC.Isolation.Schedule.Post
open Reclaim

theorem emptyIndex {x : State} {m f}
    (empty : ∀ p a, x.disk.journal p = some a → a.family = f → a.retired = none) :
    Driver.Indexed x m f [] := by
  refine ⟨⟨.nil, .nil, fun _ _ h => by cases h⟩, ?_⟩
  intro k p
  constructor
  · rintro ⟨_, h, _⟩
    cases h
  · rintro ⟨a, _, hit, family, row, _⟩
    rw [empty p a hit family] at row
    cases row

theorem vacantRows {x : State} {m} {b : Flush}
    (empty : ∀ p a, x.disk.journal p = some a → a.retired = none)
    (keys : ∀ id k, ¬b.present id k) (pages : b.extracted = []) (ids : b.processed = []) :
    Driver.Complete x m b := by
  have index := fun f => emptyIndex (x := x) (m := m) (f := f)
    (fun p a hit _ => empty p a hit)
  exact ⟨[], [], ⟨index _, index _, fun _ _ => by simp [keys, Driver.HasKey],
    fun _ _ h => False.elim (keys _ _ h)⟩, pages, ids⟩

theorem noRows {x : State} {m j released}
    (empty : ∀ p a, x.disk.journal p = some a → a.retired = none) :
    Driver.Complete x m (flush j released) :=
  vacantRows empty (fun _ _ h => by cases h) rfl rfl

theorem initialRows : Driver.Complete dataClosed .deferred commit :=
  noRows (fun _ _ hit => by cases hit)

theorem noRetirements {x : State} (same : x.disk.journal = published.disk.journal) :
    ∀ p a, x.disk.journal p = some a → a.retired = none := by
  intro p a entry
  rw [same] at entry
  cases Nat.decEq p 0 with
  | isTrue eq =>
    subst p
    have known : published.disk.journal 0 = some ⟨.data, 1, none, false⟩ := rfl
    rw [known] at entry
    cases entry
    rfl
  | isFalse ne =>
    have free : ¬[0].contains p = true := by simp [ne]
    change (if [0].contains p then (commit.plan dataClosed _).member p
      else none) = _ at entry
    rw [ite_eq_right free] at entry
    cases entry

-- A complete service schedule starting from the unallocated database.
-- Both entries are private up to the deferred barrier.
def createInputs : List (Driver.Input Map) :=
  [.client .start, .client (.change insertSeven), .client (.change insertThree),
    .commit full false (.barrier commit.stored (.register .done))]

theorem createdByCalls : Driver.Run db first createInputs published := by
  have openTx : Driver.Run db first [.client .start] first.start :=
    .snoc .nil (.client (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩) True.intro)
  have add := openTx.snoc (.client (.change inserted) True.intro)
  have filled := add.snoc (.client (.change edited) True.intro)
  exact filled.snoc (.commit (.flush dataOk
    (.register commit false .done (fun _ => ⟨rfl, rfl⟩) ready
      (Driver.Loops.executed.mpr initialRows))))

def rewrite : List (Driver.Input Map) :=
  createInputs ++ [.client .start, .client (.change (update published 44))]

theorem written : Driver.Run db first rewrite privateCopy := by
  have openTx := createdByCalls.snoc
    (.client (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩) True.intro)
  exact openTx.snoc (.client (.change (copyEdit published 44 rfl rfl rfl)) True.intro)

def rows : List Driver.Row := [⟨⟨2, 0⟩, [0]⟩]

theorem retirement {p a k} (entry : primary.disk.journal p = some a)
    (retired : a.retired = some k) : p = 0 ∧ a = firstRow ∧ k = ⟨2, 0⟩ := by
  cases Nat.decEq p 0 with
  | isTrue eq =>
    subst p
    have known : primary.disk.journal 0 = some firstRow := rfl
    rw [known] at entry
    cases entry
    exact ⟨rfl, rfl, (Option.some.inj retired).symm⟩
  | isFalse notZero =>
    cases Nat.decEq p 1 with
    | isTrue eq =>
      subst p
      have known : primary.disk.journal 1 = some ⟨.data, 2, none, false⟩ := rfl
      rw [known] at entry
      cases entry
      cases retired
    | isFalse notOne =>
      have free : ¬[1].contains p = true := by simp [notOne]
      have other : ¬[0].contains p = true := by simp [notZero]
      change (if [1].contains p then (replace.plan synced _).member p
        else (published.disk.journal p).map ((replace.plan synced _).update p)) = _
        at entry
      have empty : published.disk.journal p = none := by
        change (if [0].contains p then (commit.plan dataClosed _).member p
          else none) = none
        exact ite_eq_right other
      rw [ite_eq_right free, empty] at entry
      cases entry

theorem decoded : Driver.Exact primary.disk rows := by
  intro k p
  constructor
  · rintro ⟨r, mem, rfl, found⟩
    have eq := (List.mem_cons.mp mem).resolve_right List.not_mem_nil
    subst r
    have same : p = 0 := (List.mem_cons.mp found).resolve_right List.not_mem_nil
    subst p
    exact ⟨firstRow, rfl, rfl, rfl⟩
  · rintro ⟨a, entry, _, retired⟩
    let ⟨hp, _, hk⟩ := retirement entry retired
    subst p
    subst k
    exact ⟨_, .head _, rfl, .head _⟩

theorem postTable : Driver.Decoded primary.disk rows := by
  refine ⟨⟨.cons (fun _ h => by cases h) .nil, .cons (fun _ h => by cases h) .nil,
    ?_⟩, decoded⟩
  intro _ r h
  rw [List.mem_singleton.mp h]
  intro eq
  cases eq

def policy : Outcome.Policy := ⟨none, false, false, fun h => by cases h⟩
def success := Outcome.Request.write policy
  (.freed false 0 [] (.save page0 false false .done))

theorem released : Driver.Post db primary sentinel
    (.freed false 0 [] (.save page0 false false .done)) post :=
  .scanned (job := .save page0 false false .done) postTable
    (.save extra .done rfl extracted)

theorem beforeReplace : Driver.Complete synced .immediate replace :=
  noRows (noRetirements rfl)

theorem finalCall : Driver.Invoke db privateCopy (.commit cur false success) post :=
  .commit (.flush syncedOk
    (.durable replace policy closed
      (Driver.Loops.executed.mpr beforeReplace) (by unfold fits; decide) released))

theorem twice : Driver.Run db first
    (rewrite ++ [.commit cur false success]) post :=
  written.snoc finalCall

-- Use the aggregate law at both cuts. The fresh registration sees
-- the new data at id 3, while the durable version remains at id 2.
theorem observed {inc : Increment} (claim : Driver.Law inc) :
    inc 2 3 ∧ Driver.Effects privateCopy post cur false success ∧
    Readers.Acquired post.db.readers post.acquire.db.readers ⟨3, root 1, pair 44⟩ ∧
    post.base.user.id = 2 ∧
    db.read post.store (root 1) (.point [3]) (.point (some [44])) := by
  have law := claim.2.2.2
  have correct := Maps.laws dir ord
  let ⟨_, _, _, _, _, next⟩ := law _ _ _ _ _ correct init written
  let ⟨effects, _, increment⟩ := (next _ _ finalCall).1
  let ⟨_, _, _, acquired, permission, _⟩ := law _ _ _ _ _ correct init twice
  have read := (permission post.current.user (.inl rfl)).1
  exact ⟨increment _ _ rfl, effects, acquired.2.1, rfl,
    (read (.point [3]) (.point (some [44]))).mpr ⟨rfl, rfl⟩⟩

-- A reader at 1 blocks the same retirement. The successful
-- post-commit scan returns no pages and performs no second store.
def withReader := primary.readers privateCopy.acquire.db.readers
def pinnedInputs := rewrite ++ [.client (.read (.begin 0)),
  .commit cur false (.write policy (.empty false))]

theorem once : Driver.Run db first pinnedInputs withReader ∧
    withReader.current.user.id = 2 ∧ withReader.store 0 = some (data 40) ∧
    withReader.owns 0 transaction snapshot := by
  have seen := written.snoc (.client (.read .begin) True.intro)
  have dataReady : DataFlush db privateCopy.acquire toClose (root 1) (some (root 1))
      privateCopy.work :=
    ⟨syncedOk.live, syncedOk.closed, syncedOk.ops, syncedOk.same,
      syncedOk.found, syncedOk.tree⟩
  have closedHere : Prepared db (privateCopy.acquire.flushed toClose (root 1)
      privateCopy.work) cur (.normal .immediate) replace :=
    ⟨closed.closed, closed.flushed, .nil, closed.swept, closed.data, closed.system,
      closed.retires, closed.onlySystem, closed.systemQueue, closed.deferredQueue, rfl⟩
  have idle : Driver.Post db withReader sentinel (.empty false) withReader :=
    .scanned (rows := rows) (job := .flush) postTable (.idle _)
  exact ⟨seen.snoc (.commit (.flush dataReady
    (.durable replace policy closedHere
      (Driver.Loops.executed.mpr (noRows (noRetirements rfl)))
      (by unfold fits; decide) idle))),
    rfl, rfl, ⟨reg [transaction], rfl, .head _, rfl⟩⟩

-- Distinguish a failed primary write, a failed post-commit extraction,
-- and a failed tracker registration after the secondary header store.
def refused := discard synced cur (.before .immediate) replace.finalWork.disk
def scanError := Driver.interrupted primary primary.work
def late := install primary.start (Writers.start primary.db) (.epilogue sentinel) extra true

theorem failures (err : MVCC.Publication.Error) :
    Driver.Run db first (rewrite ++ [.commit cur false (.disk err)]) refused ∧
    Driver.Run db first (rewrite ++ [.commit cur false
      (.write policy (.extract false))]) scanError ∧
    Driver.Run db first (rewrite ++ [.commit cur false (.write policy
      (.freed false 0 [] (.save page0 false false .add)))]) late ∧
    refused.current.user = snapshot ∧ scanError.current.user.id = 2 ∧
    late.current.user.id = 3 ∧ late.base.user = scanError.current.user ∧
    refused.db.invalid = true ∧ scanError.db.invalid = true ∧ late.db.invalid = true := by
  have failed : Driver.Post db primary sentinel (.extract false) scanError :=
    .failed (xs := []) postTable ⟨[], rows, rfl, rfl⟩ ⟨fun _ _ => False, .nil⟩
  have registered : Driver.Post db primary sentinel
      (.freed false 0 [] (.save page0 false false .add)) late :=
    .scanned (job := .save page0 false false .add) postTable (.save extra .add rfl extracted)
  exact ⟨written.snoc (.commit (.flush syncedOk
      (.disk replace err closed (Driver.Loops.executed.mpr beforeReplace)))),
    written.snoc (.commit (.flush syncedOk
      (.durable replace policy closed
        (Driver.Loops.executed.mpr beforeReplace) (by unfold fits; decide) failed))),
    written.snoc (.commit (.flush syncedOk
      (.durable replace policy closed
        (Driver.Loops.executed.mpr beforeReplace) (by unfold fits; decide) registered))),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cannotSkip (sweep : Outcome.Sweep) (z : State)
    (op : Driver.Post db primary sentinel sweep z)
    (ok : Writers.invalidate (Outcome.Request.write policy sweep).expected = false) :
    ∃ system, (Outcome.Request.write policy sweep).expected = .epilogue system false := by
  have selected := (Driver.postLaw _ db synced cur replace policy sweep z
    rfl closed (by unfold fits; decide) op).1
  exact ((selected.2 ok).2).mpr ((Driver.scanLaw _ _ _ _ decoded).2.2.1.mp
    (show Driver.pages primary.window sentinel rows ≠ [] from by intro h; cases h))

def dropArgs : Cancellation.Input := ⟨.implicitDrop, false, none⟩
def rolled := Driver.rolled privateCopy toClose privateCopy.work dropArgs

theorem abandoned :
    Driver.Run db first (rewrite ++ [.cancel toClose dropArgs]) rolled ∧
    rolled.current.user = snapshot ∧ rolled.store 1 = none :=
  ⟨written.snoc (.cancel (.stop (w := toClose) (j := privateCopy.work)
    dropArgs rfl .nil)), rfl, rfl⟩

-- An operation can fail just after allocating a page, before a
-- successful update could warrant the new root. Every cancellation
-- service uses that allocation. The old published root stays empty.
def withPage := { w with allocated := firstPage.ledger.members }
def cancelled (r : Cancellation.Input) := Driver.rolled first.start w firstPage r
def earlyInputs (r : Cancellation.Input) : List (Driver.Input Map) :=
  [.client .start, .cancel withPage r]

theorem partialEdit (r : Cancellation.Input) :
    Driver.Run db first (earlyInputs r) (cancelled r) := by
  have openTx : Driver.Run db first [.client .start] first.start :=
    .snoc .nil (.client (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩) True.intro)
  have ops : Actions db.config none first.start.work firstPage :=
    .snoc .nil (.issue 0 raw [Pages.page 1]
      (Buddy.Prepare.split (r := 0) (i := 0) (d := 0))
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩)
  exact openTx.snoc (.cancel (.stop (w := w) r rfl ops))

def abortArgs : Cancellation.Input := ⟨.explicitAbort, false, none⟩
def failedDrop : Cancellation.Input := ⟨.implicitDrop, true, none⟩
def failedAbort : Cancellation.Input := ⟨.explicitAbort, true, none⟩

theorem rollbackChoice :
    (cancelled abortArgs).store 0 = none ∧ (cancelled dropArgs).store 0 = none ∧
    (cancelled failedDrop).store 0 = some raw ∧
    (cancelled failedDrop).db.repair = false ∧
    (cancelled failedAbort).store 0 = some raw ∧
    (cancelled failedAbort).db.repair = true ∧
    ∀ r, (cancelled r).current.user.root = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨why, io, resize⟩
  cases io <;> cases why <;> rfl

-- Conversely, restore may have released the page holding the last
-- private tree. There is no replacement tree to read or roll back to.
def beforeRelease := Writers.advance w insertSeven
def freed := firstPage.free 0
def releasedDraft := { beforeRelease with allocated := freed.ledger.members }
def abandonedRelease (r : Cancellation.Input) := Driver.rolled middle beforeRelease freed r

theorem partialRelease (r : Cancellation.Input) :
    Driver.Run db first [.client .start, .client (.change insertSeven),
      .cancel releasedDraft r] (abandonedRelease r) ∧
    middle.store 0 = some raw ∧ (abandonedRelease r).store 0 = none := by
  have openTx : Driver.Run db first [.client .start] first.start :=
    .snoc .nil (.client (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩) True.intro)
  have ops : Actions db.config none middle.work freed := .snoc .nil (.free 0 rfl)
  refine ⟨(openTx.snoc (.client (.change inserted) True.intro)).snoc
    (.cancel (.stop (w := beforeRelease) r rfl ops)), rfl, ?_⟩
  rcases r with ⟨why, io, resize⟩
  cases resize with
  | none => cases io <;> cases why <;> rfl
  | some failed => cases io <;> cases why <;> cases failed <;> rfl

end MVCC.Isolation.Schedule.Post

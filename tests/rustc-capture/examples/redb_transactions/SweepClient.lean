-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DriverClient

namespace MVCC.Isolation.Schedule.Post
open Reclaim

-- Retirement 2 was pinned at publication. Drop that reader before
-- starting writer 3. No new user data is retired by this writer.
def unpinned := drop withReader [transaction] transaction
def caller := Writers.start unpinned.db
def prepared := unpinned.start.flushed caller (root 1) unpinned.start.work
def third := Writers.finishData caller (root 1) unpinned.start.work.ledger.members

def reclaim : Flush :=
  { flush swept (fun _ => false) with processed := [2], extracted := [0] }

def after := Driver.primary prepared third reclaim

theorem priorTables {x : State} {m} {b : Flush}
    (journal : x.disk.journal = primary.disk.journal) (base : x.source.id = 2)
    (available : Driver.available x.window m .data 2)
    (absent : ∀ id k, ¬b.present id k) : Driver.Tables x m b rows [] := by
  have system : Driver.Indexed x m .system [] := by
    apply emptyIndex
    intro p a entry family
    rw [journal] at entry
    cases h : a.retired with
    | none => rfl
    | some k =>
      have same := (retirement entry h).2.1
      subst a
      cases family
  refine ⟨⟨postTable.shape, ?_⟩, system, fun _ _ => by simp [absent, Driver.HasKey],
    fun _ _ h => False.elim (absent _ _ h)⟩
  intro k p
  rw [decoded]
  constructor
  · rintro ⟨a, entry, data, row⟩
    have eq := (retirement entry row).2.2
    subst k
    refine ⟨a, ⟨2, 0⟩, by rw [journal]; exact entry, data, row, ?_, available, ?_⟩
    · intro _ t hit
      rw [(retirement entry hit).2.2, base]
      exact Nat.le_refl _
    · cases m <;> rfl
  · rintro ⟨a, t, entry, data, row, _, _, eq⟩
    rw [journal] at entry
    subst k
    have same := (retirement entry row).2.2
    subst t
    exact ⟨a, entry, data, by cases m <;> exact row⟩

theorem inputRows : Driver.Complete prepared .immediate reclaim :=
  ⟨rows, [], priorTables rfl rfl True.intro (fun _ _ h => by cases h), rfl, rfl⟩

theorem clear :
    Prepared db prepared third (.normal .immediate) reclaim := by
  refine ⟨(fun h => by cases h), rfl, ?_, (fun h => by cases h), fun _ h => .inr ⟨rfl, h⟩,
    ⟨rfl, fun _ h => False.elim (vacant h)⟩, (fun _ h => by cases h),
    (fun h => by cases h), (fun _ => noSystem (fun _ h => by cases h.1)),
    (fun h => by cases h), rfl⟩
  have row : survives prepared.source.id firstRow := by
    intro _ k entry
    rw [(retirement (p := 0) (a := firstRow) rfl entry).2.2]
    exact Nat.le_refl _
  have pick : Selected prepared.window (.queued (Driver.scan prepared .immediate reclaim))
      firstRow := ⟨⟨2, 0⟩, rfl, ⟨3, rfl, .inl (by decide)⟩, True.intro⟩
  exact .snoc .nil (.release 0 firstRow rfl row pick)

theorem noChange : DataFlush db unpinned.start caller (root 1)
    (some (root 1)) unpinned.start.work :=
  ⟨rfl, (fun h => by cases h), .nil, rfl, rfl, leaf (p := 1) (v := 44) rfl⟩

def throughOpen := pinnedInputs ++ [.client (.read (.drop 0 transaction)), .client .start]

theorem releasedEarly : Driver.Run db first throughOpen unpinned.start := by
  have closed := once.1.snoc (.client (.read (.drop transaction (i := 0)
    (g := reg [transaction]) rfl (.head _))) True.intro)
  exact closed.snoc (.client (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩) True.intro)

theorem prior : Driver.Prior prepared .immediate reclaim 0 :=
  (inputRows.coverage.pages _).mp (.head _)

theorem cannotOmit (b : Flush) (complete : Driver.Complete prepared .immediate b) :
    0 ∈ b.extracted ∧ 2 ∈ b.processed := by
  have row : Driver.Prior prepared .immediate b 0 := by
    let ⟨a, entry, keep, k, key, eligible, _⟩ := prior
    exact ⟨a, entry, keep, k, key, ((bounds _ _ _ _ _).1).mpr
      ((bounds _ _ _ _ _).1.mp eligible), True.intro⟩
  refine ⟨(complete.coverage.pages _).mpr row, (complete.coverage.ids _).mpr (.inl ?_)⟩
  let ⟨a, entry, keep, k, key, eligible, _⟩ := row
  let ⟨_, same, eq⟩ := retirement entry key
  subst a
  subst k
  exact ⟨(bounds _ _ _ _ _).1.mp eligible,
    0, 0, firstRow, ⟨2, 0⟩, rfl, rfl, rfl, keep, True.intro, rfl⟩

theorem exactlyThree {inc : Increment} (law : Driver.Law inc) :
    Driver.Run db first
      (throughOpen ++ [.commit third false (.write policy (.empty false))]) after ∧
    after.current.user.id = 3 ∧ after.base.user.id = 3 ∧
    after.store 0 = none ∧ after.store 1 = some (data 44) ∧
    ∀ sweep z, Driver.Post db after sentinel sweep z →
      Writers.invalidate (Outcome.Request.write policy sweep).expected = false →
      (Outcome.Request.write policy sweep).expected = .installed .immediate false := by
  have laws := Maps.laws dir ord
  have ok := (releasedEarly.history.verify laws init).1
  have seen := (law.1.1.2 _ db _ _ _ _ clear inputRows).2 rfl
    (noChange.stable laws ok).1 rfl
  have quiet : Driver.Quiet prepared reclaim := by
    refine ⟨by decide, ?_⟩
    rintro _ ⟨_, _, _, h | h⟩
    · cases h
    · exact Nat.lt_irrefl _ h.1
  let ⟨empty, noWork⟩ := seen.quiet quiet
  have idle : Driver.Post db after sentinel (.empty false) after :=
    .scanned (rows := []) (job := .flush) empty (.idle _)
  refine ⟨releasedEarly.snoc (.commit (.flush noChange
    (.durable reclaim policy clear
      (Driver.Loops.executed.mpr inputRows) (by unfold fits; decide) idle))),
    rfl, rfl, rfl, rfl, ?_⟩
  intro sweep z post ok
  have chosen := (law.2.1 _ db prepared third reclaim policy sweep z
    rfl clear (by unfold fits; decide) post).1
  exact ((chosen.2 ok).1).mpr (noWork _)

-- Now use exactly the same user edit but make publication 2
-- non-durable. It pins its durable ancestor until publication 3.
-- The same retirement can pass the deferred cutoff, but the durable
-- pre-publication sweep must wait until after settlement to free it.
def memory := { replace with stored := ⟨true, false⟩ }
def pending2 := install synced cur (.normal .deferred) memory false
def thirdWriter := Writers.start pending2.db
def barrier := pending2.start.flushed thirdWriter (root 1) pending2.start.work
def wait := flush barrier.work (fun _ => false)
def delayed := Driver.primary barrier third wait

theorem stored : Prepared db synced cur (.normal .deferred) memory := by
  refine ⟨closed.closed, rfl, .nil, (fun h => by cases h), closed.data,
    closed.system, closed.retires, (fun h => by cases h),
    (fun h => by cases h), ?_, ⟨rfl, ?_, fun _ => rfl⟩⟩
  · intro _
    exact ⟨.nil, (closed.systemQueue rfl).list, fun _ => rfl, .nil⟩
  · exact fun _ => ⟨0, ⟨.data, 1, none, false⟩, rfl, rfl, .inl rfl⟩

def pendingInputs := rewrite ++ [
  .commit cur false (.barrier memory.stored (.register .done)), .client .start]

theorem deferredSecond : Driver.Run db first pendingInputs pending2.start := by
  have full : Driver.Complete synced .deferred memory :=
    vacantRows (noRetirements rfl) (fun _ _ h => by cases h) rfl rfl
  have installed := written.snoc (.commit (.flush syncedOk
    (.register memory false .done (fun _ => ⟨rfl, rfl⟩) stored
      (Driver.Loops.executed.mpr full))))
  exact installed.snoc (.client (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩) True.intro)

theorem flushedAgain : DataFlush db pending2.start thirdWriter (root 1)
    (some (root 1)) pending2.start.work :=
  ⟨rfl, (fun h => by cases h), .nil, rfl, rfl, leaf (p := 1) (v := 44) rfl⟩

theorem keepOld : Prepared db barrier third (.normal .immediate) wait :=
  ⟨clear.closed, rfl, .nil, (fun h => by cases h), clear.data,
    ⟨rfl, fun _ h => False.elim (vacant h)⟩, (fun _ h => by cases h),
    (fun h => by cases h), (fun _ => noSystem (fun _ h => by cases h.1)),
    (fun h => by cases h), rfl⟩

theorem fullButPinned : Driver.Complete barrier .immediate wait :=
  ⟨rows, [], priorTables rfl rfl True.intro (fun _ _ h => by cases h), rfl, rfl⟩

theorem availableNow : Driver.Complete barrier .deferred reclaim :=
  ⟨rows, [], priorTables rfl rfl (by unfold Driver.available; decide)
    (fun _ _ h => by cases h), rfl, rfl⟩

theorem delayedRows : Driver.Decoded delayed.disk rows := by
  refine ⟨postTable.shape, ?_⟩
  intro k p
  constructor
  · rintro ⟨r, h, rfl, found⟩
    have eq := List.mem_singleton.mp h
    subst r
    have same : p = 0 := List.mem_singleton.mp found
    subst p
    exact ⟨firstRow, rfl, rfl, rfl⟩
  · rintro ⟨a, entry, data, row⟩
    let u := wait.plan barrier (.normal .immediate)
    have original := Driver.carriedRow u wait.finalWork.disk
      wait.finalWork.ledger p a k entry row
    cases original with
    | inr retained =>
      let ⟨t, hit, old, _⟩ := retained
      let ⟨hp, _, hk⟩ := retirement hit old
      subst p
      subst k
      exact ⟨_, .head _, rfl, .head _⟩
    | inl current =>
      have ok := (deferredSecond.history.verify (Maps.laws dir ord) init).1
      have good := (flushedAgain.stable (Maps.laws dir ord) ok).1
      have limit := Driver.existingData (keepOld.issuable good (good.writer _ rfl))
        (keepOld.cleaned good).1.inventory (p := p) entry data row (by
          rintro ⟨_, _, _, release | younger⟩
          · cases release
          · exact Nat.lt_irrefl _ younger.1)
      rw [current] at limit
      exact False.elim ((by decide : ¬3 ≤ 2) limit)

theorem distinctCutoffs :
    Driver.upper barrier .immediate = 1 ∧ Driver.upper barrier .deferred = 3 ∧
    ¬Driver.Prior barrier .immediate wait 0 ∧
    Driver.Prior barrier .deferred reclaim 0 ∧
    Driver.Needs delayed.window sentinel delayed.disk := by
  have later := (Driver.scanLaw delayed.window sentinel delayed.disk rows delayedRows.index)
  exact ⟨rfl, rfl, fun h => List.not_mem_nil ((fullButPinned.coverage.pages 0).mpr h),
    (availableNow.coverage.pages 0).mp (.head _), later.2.2.1.mp (by intro h; cases h)⟩

def lateFree : Flush :=
  { flush { delayed.start.work with disk := Reclaim.release delayed.start.disk 0 }
    (fun _ => false) with processed := [2], extracted := [0] }

def fourth := install delayed.start (Writers.start delayed.db)
  (.epilogue sentinel) lateFree false

theorem afterSettlement : Prepared db delayed.start (Writers.start delayed.db)
    (.epilogue sentinel) lateFree := by
  refine ⟨(fun h => by cases h), rfl, ?_, (fun _ h => by cases h), fun _ h => .inr ⟨rfl, h⟩,
    ⟨rfl, fun _ h => False.elim (vacant h)⟩, (fun _ h => by cases h),
    (fun _ _ h => by cases h), (fun h => by cases h), (fun h => by cases h),
    ⟨rfl, (fun h => by cases h), (fun ⟨_, f, _⟩ => by cases f)⟩⟩
  have row : survives delayed.start.source.id firstRow := by
    intro _ k entry
    rw [(retirement (p := 0) (a := firstRow) rfl entry).2.2]
    exact Nat.le_of_lt (by decide : 2 < 3)
  have pick : Selected delayed.start.window
      (.queued ⟨.after sentinel, lateFree.present⟩) firstRow :=
    ⟨⟨2, 0⟩, rfl, ⟨4, rfl, rfl, .inl (by decide)⟩, True.intro⟩
  exact .snoc .nil (.release 0 firstRow rfl row pick)

def again := Outcome.Sweep.freed false 0 [] (.save none false false .done)

theorem exactlyFour :
    Driver.Run db first (pendingInputs ++ [.commit third false (.write policy again)])
      fourth ∧ fourth.now = 4 ∧ fourth.base.user.id = 3 ∧ fourth.store 0 = none ∧
    fourth.store 1 = some (data 44) ∧
    ∀ sweep z, Driver.Post db delayed sentinel sweep z →
      Writers.invalidate (Outcome.Request.write policy sweep).expected = false →
      ∃ r, (Outcome.Request.write policy sweep).expected = .epilogue r false := by
  have op : Driver.Post db delayed sentinel again fourth :=
    .scanned (job := .save none false false .done) delayedRows
      (.save lateFree .done rfl afterSettlement)
  refine ⟨deferredSecond.snoc (.commit (.flush flushedAgain
    (.durable wait policy keepOld
      (Driver.Loops.executed.mpr fullButPinned) (by unfold fits; decide) op))),
    rfl, rfl, rfl, rfl, ?_⟩
  intro sweep z post ok
  have chosen := (Driver.postLaw _ db barrier third wait policy sweep z
    rfl keepOld (by unfold fits; decide) post).1
  exact ((chosen.2 ok).2).mpr distinctCutoffs.2.2.2.2

-- If writer 3 also uses deferred durability, page 0 belongs to the
-- unpersisted set and transaction 2 is in range. The data vector is
-- processed without any durable slot change or epilogue.
def inMemory := install barrier third (.normal .deferred) reclaim false

theorem claimed : Prepared db barrier third (.normal .deferred) reclaim := by
  refine ⟨clear.closed, rfl, ?_, (fun h => by cases h), clear.data,
    clear.system, clear.retires, (fun h => by cases h), (fun h => by cases h),
    (fun _ => ⟨.nil, fun _ => ⟨(fun h => by cases h), fun h => by cases h.1⟩,
      fun _ => rfl, .nil⟩), ⟨rfl, (fun h => by cases h), ?_⟩⟩
  · let ⟨a, entry, keep, pick⟩ := distinctCutoffs.2.2.2.1
    exact .snoc .nil (.release 0 a entry keep pick)
  · rintro ⟨_, _, _, _, h | h⟩
    · cases h
    · exact False.elim (Nat.lt_irrefl _ h.1)

theorem deferredThird :
    Driver.Run db first (pendingInputs ++ [
      .commit third false (.barrier reclaim.stored (.register .done))]) inMemory ∧
    inMemory.now = 3 ∧ inMemory.base.user.id = 0 ∧ inMemory.store 0 = none ∧
    inMemory.tracker.pending = [3, 2, 1] ∧ pending2.tracker.work = [2] ∧
    inMemory.tracker.work = [] :=
  ⟨deferredSecond.snoc (.commit (.flush flushedAgain
    (.register reclaim false .done (fun _ => ⟨rfl, rfl⟩) claimed
      (Driver.Loops.executed.mpr availableNow)))),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The same retirement is eligible at the next commit. Before the
-- sweep it must still be present. During the sweep it may have been
-- freed, but no ids have been marked. Past the sweep it must be gone.
def notStarted := flush prepared.work (fun _ => false)
def midway := { reclaim with processed := [] }
def failure (b : Flush) :=
  discardAfter prepared third (.before .immediate) b.finalWork.disk b.processed

theorem failureOrder :
    Driver.Run db first (throughOpen ++ [.commit third false (.preparation .hold)])
      (failure notStarted) ∧
    Driver.Run db first (throughOpen ++ [.commit third false (.preparation .sweep)])
      (failure midway) ∧
    Driver.Run db first (throughOpen ++ [.commit third false (.preparation .allocated)])
      (failure reclaim) ∧
    ¬Driver.Call db prepared third third false (.preparation .hold) (failure midway) ∧
    ¬Driver.Call db prepared third third false (.preparation .allocated)
      (failure notStarted) := by
  have mode : allowed prepared .immediate := fun h => by cases h
  have part : Driver.Loops.Stopped prepared .sweep midway :=
    ⟨rfl, rows, [], fun _ => (false, false), _, _,
      priorTables rfl rfl True.intro (fun _ _ h => by cases h),
      Driver.Loops.done _ _ _ _ _, [[0]], [], rfl, rfl⟩
  refine ⟨releasedEarly.snoc (.commit (.flush noChange
    (.preparation notStarted false .hold rfl mode ⟨rfl, rfl⟩ .nil))),
    releasedEarly.snoc (.commit (.flush noChange
      (.preparation midway false .sweep rfl mode part clear.ops))),
    releasedEarly.snoc (.commit (.flush noChange
      (.preparation reclaim false .allocated rfl mode
        (Driver.Loops.executed.mpr inputRows) clear.ops))), ?_, ?_⟩
  · have before : ∀ offer quick y,
        Driver.Call db prepared third offer quick (.preparation .hold) y →
        y.disk.journal 0 = some firstRow := by
      intro offer quick y op
      cases op with
      | preparation b _ _ _ _ stop ops =>
        have empty : b.extracted = [] := stop.1
        exact ops.callbacks.untouched 0 firstRow ⟨2, 0⟩ rfl rfl
          (by rw [empty]; exact List.not_mem_nil)
    intro op
    have keep := before _ _ _ op
    cases keep
  · have after : ∀ offer quick y,
        Driver.Call db prepared third offer quick (.preparation .allocated) y →
        y.disk.journal 0 = none := by
      intro offer quick y op
      cases op with
      | preparation b _ _ _ _ stop ops =>
        have full : Driver.Complete prepared .immediate b := (Driver.Loops.cut stop).1
        exact ops.callbacks.removed 0 (cannotOmit b full).1
    intro op
    have gone := after _ _ _ op
    cases gone

-- The deferred data pass cannot fail. Even a failure opening the
-- system table sees the retirement already removed.
def pendingError := discard barrier third (.before .deferred) midway.finalWork.disk

theorem failSystem :
    Driver.Run db first (pendingInputs ++ [.commit third false (.preparation .pending)])
      pendingError ∧ pendingError.disk.journal 0 = none ∧
    ∀ b, Driver.Loops.Stopped barrier .pending b → 0 ∈ b.extracted := by
  have part : Driver.Loops.Stopped barrier .pending midway :=
    ⟨rfl, rows, [], fun _ => (false, false), _, _,
      priorTables rfl rfl (by change 0 < 2; decide) (fun _ _ h => by cases h),
      Driver.Loops.done _ _ _ _ _, [], [], rfl, rfl⟩
  refine ⟨deferredSecond.snoc (.commit (.flush flushedAgain
    (.preparation midway false .pending rfl (fun _ => ⟨rfl, rfl⟩) part claimed.ops))),
    rfl, ?_⟩
  intro b hit
  let ⟨_, data, _, tables, _, finished⟩ := Driver.Loops.cut hit
  let ⟨rest, eq⟩ := finished rfl
  rw [eq]
  apply List.mem_append.mpr
  apply Or.inl
  rw [tables.user.callbacks (b := b) (fun h => by cases h)]
  let ⟨a, entry, keep, k, row, eligible, pending⟩ := distinctCutoffs.2.2.2.1
  let ⟨_, same, _⟩ := retirement entry row
  subst a
  exact ⟨_, entry, rfl, keep, k, row, eligible, pending⟩

-- At failure both deferred scans below have already released page 0.
-- Only a completed system scan has removed id 2 from the tracker.
def barrierError :=
  discardAfter barrier third (.before .deferred) reclaim.finalWork.disk [2]

theorem markedBeforeBarrier :
    Driver.Run db first
      (pendingInputs ++ [.commit third false (.barrier reclaim.stored .io)])
        barrierError ∧
    pendingError.disk.journal 0 = none ∧ barrierError.disk.journal 0 = none ∧
    pendingError.tracker.work = [2] ∧ barrierError.tracker.work = [] ∧
    barrierError.now = 2 ∧ barrierError.db.invalid = true :=
  ⟨deferredSecond.snoc (.commit (.flush flushedAgain
    (.barrier reclaim false (fun _ => ⟨rfl, rfl⟩) claimed
      (Driver.Loops.executed.mpr availableNow)))),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

-- The epilogue has the opposite order. If registration fails, the
-- secondary slot is visible but the older work hint is still present.
def unregistered := install delayed.start (Writers.start delayed.db)
  (.epilogue sentinel) lateFree true

theorem markedAfterRegistration :
    Driver.Run db first (pendingInputs ++ [.commit third false
      (.write policy (.freed false 0 [] (.save none false false .add)))])
        unregistered ∧
    delayed.tracker.work = [2] ∧ unregistered.tracker.work = [2] ∧
    fourth.tracker.work = [] ∧ unregistered.now = 4 ∧
    unregistered.store 0 = none ∧ unregistered.db.invalid = true := by
  have op : Driver.Post db delayed sentinel
      (.freed false 0 [] (.save none false false .add)) unregistered :=
    .scanned (job := .save none false false .add) delayedRows
      (.save lateFree .add rfl afterSettlement)
  exact ⟨deferredSecond.snoc (.commit (.flush flushedAgain
    (.durable wait policy keepOld
      (Driver.Loops.executed.mpr fullButPinned) (by unfold fits; decide) op))),
    rfl, rfl, rfl, rfl, rfl, rfl⟩

-- A failed registration cannot add a hint for the new retirement.
theorem missingWork :
    let y := install synced cur (.normal .deferred) memory true
    Driver.Run db first (rewrite ++ [
      .commit cur false (.barrier memory.stored (.register .lock))]) y ∧
    y.now = 2 ∧ y.db.invalid = true ∧ y.tracker.work = [] ∧
    pending2.tracker.work = [2] := by
  have full : Driver.Complete synced .deferred memory :=
    vacantRows (noRetirements rfl) (fun _ _ h => by cases h) rfl rfl
  exact ⟨written.snoc (.commit (.flush syncedOk
    (.register memory false .lock (fun _ => ⟨rfl, rfl⟩) stored
      (Driver.Loops.executed.mpr full)))), rfl, rfl, rfl, rfl⟩

-- Iterator controls in isolation. An empty first part still reports
-- id 2. The missing second part stops point lookups. The range-based
-- durable iterator visits all parts, including the one beyond the gap.
def splitRows : List Driver.Row :=
  [⟨⟨2, 0⟩, []⟩, ⟨⟨2, 2⟩, [0]⟩, ⟨⟨3, 0⟩, [1]⟩]

theorem pagination :
    Driver.processed barrier .deferred .system splitRows = [2] ∧
    Driver.callbacks barrier .deferred .system splitRows = [] ∧
    Driver.processed prepared .immediate .system splitRows = [2] ∧
    Driver.callbacks prepared .immediate .system splitRows = [0] ∧
    Driver.ids 3 none rows ++ Driver.ids 3 none splitRows = [2, 2] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end MVCC.Isolation.Schedule.Post

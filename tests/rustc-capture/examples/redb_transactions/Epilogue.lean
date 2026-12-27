-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Overlap
import BoundaryProof

namespace MVCC.Isolation.Schedule.Post
open Reclaim

-- With no independent reader, the epilogue of the immediate publication
-- at 2 can extract retirement 2. Reuse that extent as a system leaf,
-- then let a persistent savepoint copy the leaf before the next durable
-- commit adopts it. The tracker pins the user tree at 3 throughout.
def replace := flush privateCopy.work (fun p => p == 0)
def toClose := draft published 44
def synced := privateCopy.flushed toClose (root 1) privateCopy.work
def cur := Writers.finishData toClose (root 1) privateCopy.work.ledger.members
def primary := install synced cur (.normal .immediate) replace false

theorem syncedOk :
    DataFlush db privateCopy toClose (root 1) (some (root 1)) privateCopy.work :=
  ⟨rfl, (fun h => by cases h), .nil, ⟨_, rfl, rfl⟩, rfl,
    leaf (p := 1) (v := 44) rfl⟩

theorem closed : Prepared db synced cur (.normal .immediate) replace := by
  refine ⟨(fun h => by cases h), rfl, .nil, (fun h => by cases h), ?_,
    ⟨rfl, fun _ h => False.elim (vacant h)⟩, ?_, (fun h => by cases h), ?_,
    (fun h => by cases h), rfl⟩
  · intro p path
    have eq := only (s := privateCopy.store) (p := 1) (v := 44) rfl path
    subst p
    exact .inl ⟨.head _, rfl, rfl⟩
  · intro p released
    have eq : p = 0 := eq_of_beq released
    subst p
    exact .inl ⟨⟨.data, 1, none, false⟩, rfl, rfl, Nat.le_refl _, fun _ h => by cases h⟩
  · intro _
    exact onlyData (fun _ h => eq_of_beq h) rfl rfl

-- Before flush the directory still maps the table to page 0. The
-- private tree already uses page 1. A leaked table forces rollback,
-- but a leaked dependent permits commit and retains the same slot.
def leaked := privateCopy.forget true
def poison := Writers.End.cancel .poisoned .clean
def stopped := discard leaked toClose poison (rollback leaked.work .clean)
def held := privateCopy.forget false
def final := held.flushed toClose (root 1) held.work
def intermediate := install final cur (.normal .immediate) replace false

theorem poisoned :
    History db first (opening ++ [.admin, .finish toClose poison]) stopped ∧
    Retained stopped.db ∧ stopped.current.user = snapshot ∧
    ∀ w e z, Exit db leaked w e z → Writers.writes e = false := by
  have live : History db first (opening ++ [.admin]) leaked :=
    openingOk.snoc (.admin (.forget true (w := toClose) rfl))
  have done : History db leaked [.finish toClose poison] stopped :=
    .snoc .nil (.finish (.cancel (x := leaked) (w := toClose)
      (j := leaked.work) .poisoned .clean rfl True.intro .nil))
  have laws := Maps.laws dir ord
  exact ⟨live.append done,
    (slotLaw _ _ _ _ _ laws (live.verify laws init).1 done).1 (fun h => by cases h),
    rfl, (slotLaw _ _ _ _ _ laws init live).2.2 rfl⟩

def page0 : Root := some ⟨0, 0, 1⟩
def page2 : Root := some ⟨2, 0, 1⟩
def firstRow : Allocation := ⟨.data, 1, some ⟨2, 0⟩, false⟩
def swept := { primary.start.work with disk := release primary.start.disk 0 }
def recycled := swept.issue cfg 0 raw []
def extra : Flush :=
  { flush recycled (fun _ => false) with
    system := page0
    owner := fun _ => .system
    processed := [2]
    extracted := [0] }

def post := install primary.start (Writers.start primary.db)
  (.epilogue sentinel) extra false

theorem extracted :
    Prepared db primary.start (Writers.start primary.db) (.epilogue sentinel) extra := by
  refine ⟨(fun h => by cases h), rfl, ?_, (fun _ h => by cases h), fun _ h => .inr ⟨rfl, h⟩,
    ⟨rfl, ?_⟩, fun _ h => (by cases h), (fun _ _ _ => rfl),
    (fun h => by cases h), (fun h => by cases h),
    ⟨rfl, (fun h => by cases h), (fun ⟨_, f, _⟩ => by cases f)⟩⟩
  · have row : survives primary.start.source.id firstRow := by
      intro _ k entry
      have eq : k = ⟨2, 0⟩ := (Option.some.inj entry).symm
      subst k
      exact Nat.le_refl _
    have selected : Selected primary.start.window
        (.queued ⟨.after sentinel, extra.present⟩) firstRow :=
      ⟨⟨2, 0⟩, rfl, ⟨3, rfl, rfl, .inl (by decide)⟩, True.intro⟩
    exact .snoc (.snoc .nil (.release 0 firstRow rfl row selected))
      (.allocate 0 raw [] (.reorder (.refl _))
        ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩)
  · intro p path
    have eq := onlyLeaf (s := recycled.disk.arena.store) (p := 0) (count := 1)
      (bs := raw) (xs := single.entries) rfl rfl path
    subst p
    exact .inl ⟨.head _, rfl, rfl⟩

def kept := install intermediate.start (Writers.start intermediate.db)
  (.epilogue sentinel) extra false

theorem dependent :
    History db first (opening ++ [.admin, .finish cur (.epilogue page0 false)])
      kept ∧ Retained kept.db ∧
    db.resolve held.store toClose.version.user.root = some (root 0) ∧
    db.effective held.store toClose.version.user.root toClose.pending = root 1 ∧
    ∃ r, db.resolve kept.store kept.current.user.root = some r ∧
      stamp (root 1) = stamp r := by
  have laws := Maps.laws dir ord
  have live : History db first (opening ++ [.admin]) held :=
    openingOk.snoc (.admin (.forget false (w := toClose) rfl))
  have ok := (live.verify laws init).1
  have finalized : DataFlush db held toClose (root 1) (some (root 1)) held.work :=
    ⟨rfl, (fun h => by cases h), syncedOk.ops, syncedOk.same,
      syncedOk.found, syncedOk.tree⟩
  have ready : Prepared db final cur (.normal .immediate) replace :=
    ⟨(fun h => by cases h), closed.flushed, closed.ops, closed.swept, closed.data,
      closed.system, closed.retires, closed.onlySystem, closed.systemQueue,
      (fun h => by cases h), rfl⟩
  have after : Prepared db intermediate.start (Writers.start intermediate.db)
      (.epilogue sentinel) extra :=
    ⟨(fun h => by cases h), extracted.flushed, extracted.ops, extracted.swept,
      extracted.data, extracted.system, extracted.retires, extracted.onlySystem,
      extracted.systemQueue, extracted.deferredQueue, extracted.hints⟩
  have exit : Exit db held cur (.epilogue page0 false) kept :=
    .flush finalized (.inl rfl) (.epilogue replace extra false
      (w := cur) rfl (.done ready) (by unfold fits; decide) (.done after))
  have done : History db held [.finish cur (.epilogue page0 false)] kept :=
    .snoc .nil (.finish exit)
  refine ⟨live.append done, (slotLaw _ _ _ _ _ laws ok done).1 (fun h => by cases h),
    rfl, rfl, ?_⟩
  let ⟨w, active, linked⟩ := (exit.ended laws ok).2.2.1
  have eq : toClose = w := Option.some.inj active
  subst w
  exact linked.2.2 rfl

def openingPost := opening ++ [.finish (replace.close cur) (.epilogue page0 false)]

theorem reached : History db first openingPost post :=
  openingOk.snoc (.finish (.flush syncedOk (.inl rfl)
    (.epilogue replace extra false (w := cur) rfl
      (.done closed) (by unfold fits; decide) (.done extracted))))

def saved := post.start.savepoints (post.tracker.saves.add post.current.user true)
def copied := saved.work.issue cfg 2 raw []
def editor := Writers.start post.db
def changed := metadata saved editor page2 copied

theorem growth : Buddy.Grant saved.disk.arena 2 [] := by
  refine Buddy.Prepare.grow ?_ (fun _ h => by cases h)
  intro q live
  cases Nat.decEq q 0 with
  | isTrue eq => subst q; unfold M1.separate; decide
  | isFalse ne =>
    cases Nat.decEq q 1 with
    | isTrue eq => subst q; unfold M1.separate; decide
    | isFalse away =>
      let ⟨_, entry⟩ := live
      change Pages.put (Pages.put (Pages.put published.store 1 (some (data 44)))
        0 none) 0 (some raw) q = _ at entry
      rw [Pages.away _ _ ne, Pages.away _ _ ne, Pages.away _ _ away] at entry
      change Pages.put (Pages.put (fun _ => none) 0 (some raw)) 0
        (some (data 40)) q = _ at entry
      rw [Pages.away _ _ ne, Pages.away _ _ ne] at entry
      cases entry

theorem copySystem : History db post [.start, .admin, .admin] changed := by
  have persist : History db post [.start, .admin] saved :=
    .snoc (.snoc .nil (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩))
      (.admin (.save true (w := editor) rfl rfl))
  refine persist.snoc (.admin (.system page2 (w := editor) rfl
    (.snoc (.snoc .nil (.defer 0 (Ledger.disposition _ _)))
      (.issue 2 raw [] growth ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩))
    ⟨?_, fun _ h => by cases h⟩))
  apply Pages.putFrame
  intro path
  have eq := only (s := saved.store) (p := 1) (v := 44) rfl path
  cases eq

def original : Allocation := ⟨.system, 3, none, true⟩
def taken := copied.adopt cfg 0
def system : Flush :=
  { flush taken (fun p => p == 0) with
    system := page2
    owner := fun _ => .system
    queues := ⟨.disabled, [0]⟩ }
def pending := Writers.advance editor
  (change .relocate (root 1) (pair 44) page2 copied none)
def installed := install changed pending (.normal .immediate) system false
def finished := replaceDisk installed (release installed.disk 0)

theorem adopts : Prepared db changed pending (.normal .immediate) system := by
  refine ⟨(fun h => by cases h), rfl,
    .snoc .nil (.adopt 0 original rfl rfl rfl (by decide) rfl),
    fun h => (by cases h), ?_, ⟨rfl, ?_⟩, ?_, (fun h => by cases h), ?_, (fun h => by cases h), rfl⟩
  · intro p path
    have eq := only (s := changed.store) (p := 1) (v := 44) rfl path
    subst p
    exact .inr ⟨rfl, path⟩
  · intro p path
    have eq := onlyLeaf (s := taken.disk.arena.store) (p := 2) (count := 1)
      (bs := raw) (xs := single.entries) rfl rfl path
    subst p
    exact .inl ⟨.tail _ (.head _), rfl, rfl⟩
  · intro p retired
    have eq : p = 0 := eq_of_beq retired
    subst p
    exact .inr ⟨rfl, rfl, original, rfl⟩
  · intro _
    refine ⟨.cons (fun _ m => by cases m) .nil, ?_⟩
    intro p
    constructor
    · intro m
      have eq : p = 0 := List.mem_singleton.mp m
      subst p
      exact ⟨rfl, original, .inr rfl, rfl⟩
    · intro row
      exact List.mem_singleton.mpr (eq_of_beq row.1)

def queued := { original with retired := some ⟨4, 0⟩ }

theorem direct : Drain installed.window (.direct .immediate)
    installed.disk [0] finished.disk :=
  .step (a := queued) rfl ⟨⟨4, 0⟩, rfl, rfl, rfl, rfl⟩ .done

theorem adoptedRetirement :
    installed.disk.journal 0 = some queued ∧ taken.disk.journal 0 = none ∧
    0 ∈ taken.ledger.members ∧
    (∃ es, History db first es finished ∧ Log.correct db (Log.fromWorld db.table first) es) ∧
    finished.tracker.saves.pins = [⟨3, root 1, pair 44⟩] ∧
    finished.store 0 = none ∧ finished.store 1 = some (data 44) ∧
    Sound cfg 4 5 (finished.start.work.issue cfg 0 raw []) := by
  have released : Publication db changed pending (.normal .immediate)
      system false finished := .done adopts
  have path := (reached.append copySystem).snoc (.finish
    (.installed .immediate system false (w := pending) rfl
      (fun h => by cases h) released))
  have prefixOk := path.verify (Maps.laws dir ord) init
  have next := (prefixOk.1.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩).1.1.sound
  exact ⟨rfl, rfl, .head _, ⟨_, path, prefixOk.2.2.1⟩, rfl, rfl, rfl,
    next.step (irr := none) (.issue 0 raw [] (.reorder (.refl _))
      ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩)⟩

-- The first allocator snapshot stores page 0 and runs out of room.
-- It clears two entries, then retries with no further retirements.
-- The final call sees an empty queue. It must keep the earlier row.
def retry : Flush :=
  { system with queues := ⟨.snapshot [] [⟨[0], 2⟩], []⟩ }
def rebuilt := install changed pending (.normal .immediate) retry false

theorem repaired : Publication db changed pending (.normal .immediate)
    retry false rebuilt :=
  .done ⟨adopts.closed, adopts.flushed, adopts.ops, adopts.swept, adopts.data, adopts.system,
    adopts.retires,
    adopts.onlySystem, fun _ => ⟨(adopts.systemQueue rfl).once,
      (adopts.systemQueue rfl).list⟩, (fun h => by cases h), rfl⟩

theorem persisted :
    rebuilt.disk.journal 0 = some queued ∧ rebuilt.store 0 = some raw ∧
    retry.queues.route 4 = some ([(4, 0)], []) ∧
    ∀ w tx rows, Selected w (.queued ⟨.durable tx, rows⟩) queued ↔
      Allows w.pins tx 4 := by
  have good := ((reached.append copySystem).verify (Maps.laws dir ord) init).1
  let ⟨effect, drain⟩ := (repaired.handled (Maps.laws dir ord) good rfl).1 rfl
  let ⟨_, a, entry, _, _, later⟩ := (effect.2.2 _ drain).2 0 (.head _)
  have eq : queued = a := Option.some.inj entry
  subst a
  exact ⟨rfl, rfl, effect.1.2, later⟩

-- Alternatively let the writer after the epilogue defer publication.
-- It copies the system page during cleanup without adopting it. The
-- queue sees a page born at 3 above the durable cutoff at 2. Only a
-- successful registration allows the vector to reach the allocator.
def deferSystem : Flush :=
  { flush copied (fun p => p == 0) with
    system := page2
    owner := fun _ => .system
    deferred := ⟨[0], [], []⟩ }

theorem deferredReady : Prepared db post.start editor (.normal .deferred) deferSystem := by
  refine ⟨(fun h => by cases h), rfl, .snoc .nil
    (.allocate 2 raw [] growth ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩),
    (fun h => by cases h), ?_, ⟨rfl, ?_⟩, ?_, (fun h => by cases h),
    (fun h => by cases h), ?_, ⟨rfl, (fun h => by cases h), ?_⟩⟩
  · intro p path
    have eq := only (s := post.store) (p := 1) (v := 44) rfl path
    subst p
    exact .inr ⟨rfl, path⟩
  · intro p path
    have eq := onlyLeaf (s := copied.disk.arena.store) (p := 2) (count := 1)
      (bs := raw) (xs := single.entries) rfl rfl path
    subst p
    exact .inl ⟨.head _, rfl, rfl⟩
  · intro p retired
    have eq : p = 0 := eq_of_beq retired
    subst p
    exact .inl ⟨original, rfl, rfl, Nat.le_refl _, fun _ h => by cases h⟩
  · intro _
    refine ⟨.cons (fun _ h => by cases h) .nil, ?_, fun _ => rfl, .nil⟩
    intro p
    constructor
    · intro hit
      have eq : p = 0 := List.mem_singleton.mp hit
      subst p
      exact ⟨rfl, original, .inl rfl, rfl⟩
    · intro row
      exact List.mem_singleton.mpr (eq_of_beq row.1)
  · rintro ⟨p, a, hit, kind, release | younger⟩
    · have eq : p = 0 := eq_of_beq release
      subst p
      have old : original = a := Option.some.inj hit
      subst a
      cases kind
    · exact False.elim (Nat.lt_irrefl _ younger.1)

def deferredEnd (failed : Bool) :=
  complete post.start (.normal .deferred) deferSystem failed
    (install post.start editor (.normal .deferred) deferSystem failed)

theorem diversion (failed : Bool) :
    let y := deferredEnd failed
    (∃ es, History db first es y) ∧ Valid db y ∧
    y.base.user.id = 2 ∧ y.now = 4 ∧ y.current.system = page2 ∧
    y.store 0 = (if failed then some raw else none) ∧ y.db.invalid = failed := by
  have path := (reached.snoc (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩)).snoc
    (.finish (.installed .deferred deferSystem failed (w := editor) rfl
      (fun _ => ⟨rfl, rfl⟩) (.done deferredReady)))
  exact ⟨⟨_, path⟩, (path.verify (Maps.laws dir ord) init).1, by cases failed <;> rfl,
    by cases failed <;> rfl, by cases failed <;> rfl, by cases failed <;> rfl,
    by cases failed <;> rfl⟩

end MVCC.Isolation.Schedule.Post

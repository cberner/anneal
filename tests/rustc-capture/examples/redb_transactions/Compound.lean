-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Epilogue
import DelayedProof

namespace MVCC.Isolation.Schedule.Compound
open Reclaim Anneal.Redb

-- Removing two entries in one retain or deleting the table has the
-- same per-key effect. Only deletion removes the directory binding.
def removeBoth : List Patch :=
  [⟨[3], none, some [40]⟩, ⟨[7], none, some [70]⟩]

theorem removed :
    Writers.Series db.table (pair 40) removeBoth (Readers.emptyMap ord) := by
  have one : Update (pair 40) single [3] none (some [40]) :=
    update_at_gap [3] [] single.entries (some [40]) none gap
      (pair 40).sorted single.sorted
  have two : Update single (Readers.emptyMap ord) [7] none (some [70]) :=
    update_at_gap [7] [] [] (some [70]) none (fun _ _ => ⟨rfl, rfl⟩)
      single.sorted .nil
  exact Writers.grouped one (Writers.grouped two (.nil _))

def editing := published.acquire.start
def writer := Writers.start published.acquire.db

def erase (dropTable : Bool) :=
  change (.bulk removeBoth) (if dropTable then none else root 0)
    (Readers.emptyMap ord) none editing.work (if dropTable then none else some none)

def erased (dropTable : Bool) :=
  editing.edit writer (erase dropTable) editing.work

theorem emptied (dropTable : Bool) :
    Mutation db editing (erase dropTable) (erased dropTable) := by
  refine .bulk removeBoth _ _ _ _ (w := writer) (j := editing.work) rfl
    (.snoc .nil (.defer 0 (Ledger.disposition _ _))) removed ?_
  cases dropTable with
  | true => exact ⟨(fun h => by cases h), rfl⟩
  | false => exact ⟨fun _ => rfl, rfl⟩

def releaseData : Flush :=
  { flush editing.work (fun p => p == 0) with stored := ⟨true, false⟩ }
def deleted := Writers.advance writer (erase true)
def next := install (erased true) deleted (.normal .deferred) releaseData false

theorem retiring :
    Prepared db (erased true) deleted (.normal .deferred) releaseData := by
  refine ⟨(fun h => by cases h), rfl, .nil, (fun h => by cases h),
    (fun _ h => False.elim (vacant h)), ⟨rfl, fun _ h => False.elim (vacant h)⟩,
    Post.closed.retires, (fun h => by cases h), (fun h => by cases h), ?_,
    ⟨rfl, (fun _ => ⟨0, ⟨.data, 1, none, false⟩, rfl, rfl, .inl rfl⟩),
      fun _ => rfl⟩⟩
  intro _
  exact ⟨.nil, (onlyData (fun _ h => eq_of_beq h) rfl rfl).list, fun _ => rfl, .nil⟩

-- The new commit must mark its retirement. A transaction opened
-- before deletion can still open the old table and read both rows.
theorem deletedTable :
    (∃ es, History db first es next) ∧ Valid db next ∧
    next.tracker.work = [2] ∧ next.current.user.root = none ∧
    next.owns 0 transaction snapshot ∧
    db.read next.store snapshot.root allRows (.rows oldRows) := by
  have path := ((created.snoc (.read .begin)).snoc
    (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩)).snoc (.change (emptied true))
  have done := path.snoc (.finish (.installed .deferred releaseData false
    (w := deleted) rfl (fun _ => ⟨rfl, rfl⟩) (.done retiring)))
  exact ⟨⟨_, done⟩, (done.verify (Maps.laws dir ord) init).1, rfl, rfl,
    ⟨reg [transaction], rfl, .head _, rfl⟩,
    Maps.observed (dir := dir) (r := root 0) (m := pair 40)
      (leaf (s := next.store) (p := 0) (v := 40) rfl) rfl allRows⟩

-- Project the same physical updates as the writer in Overlap onto
-- another table. Its initial directory entry may be missing or empty.
-- The next commit copies the directory to page 1 with *no* pending
-- change for this table. Page 0 is still pinned by an older reader.
def absent : Maps.Directory cfg fmt :=
  { emptyTable with
    resolve := fun _ _ => none
    empty := fun _ => rfl
    stable := fun _ _ _ _ => rfl
    root := fun _ _ _ ⟨_, h, _⟩ => by cases h
    child := fun _ _ _ _ _ _ _ edge => edge }

def setup := change (.bulk []) (root 0) (Readers.emptyMap ord) none both none
def before := first.start.edit w setup both
def privateDir := Writers.advance w setup
def old := install before privateDir (.normal .deferred) commit false
def concurrent := old.acquire.start
def other := Writers.start old.acquire.db
def copied := copy old.acquire 44
def synced := concurrent.flushed other (root 1) copied
def current := Writers.finishData other (root 1) copied.ledger.members
def newest := install synced current (.normal .immediate) Post.replace false

def path : List (Event Map) :=
  [.start, .change setup, .finish privateDir (.installed .deferred false),
   .read (.begin 0), .start, .finish current (.installed .immediate false)]

theorem projected (d : Maps.Directory cfg fmt) (binding : Option Root)
    (emptyRoot : binding.getD none = none)
    (resolve : ∀ s p, d.resolve s (root p) = binding) :
    History (Maps.api d ord) first path newest ∧ Valid (Maps.api d ord) newest := by
  let a := Maps.api d ord
  have setupOk : Mutation a first.start setup before := by
    refine .bulk [] _ _ _ _ (w := w) (j := both) rfl ?_ (.nil _) ?_
    · have alloc : Actions cfg none first.start.work firstPage :=
        .snoc .nil (.issue 0 raw [Pages.page 1]
          (Buddy.Prepare.split (r := 0) (i := 0) (d := 0))
          ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩)
      exact alloc.snoc (.write 0 (data 40) rfl rfl)
    · refine ⟨(fun h => by cases h), ?_⟩
      change a.tableTree _ ((d.resolve _ (root 0)).getD none) _
      rw [resolve, emptyRoot]
      rfl
  have canPublish : Prepared a before privateDir (.normal .deferred) commit :=
    ⟨ready.closed, rfl, .nil, ready.swept, ready.data, ready.system, ready.retires,
      ready.onlySystem, ready.systemQueue, ready.deferredQueue, ready.hints⟩
  have firstCommit : History a first
      [.start, .change setup, .finish privateDir (.installed .deferred false)] old :=
    .snoc (.snoc (.snoc .nil (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩))
      (.change setupOk)) (.finish (.installed .deferred commit false
        (w := privateDir) rfl (fun _ => ⟨rfl, rfl⟩) (.done canPublish)))
  have copyOk : DataFlush a concurrent other (root 1) binding copied := by
    refine ⟨rfl, (fun h => by cases h), ?_, resolve _ 0, resolve _ 1, ?_⟩
    · exact .snoc (.snoc .nil (.defer 0 (Ledger.disposition _ _)))
        (.issue 1 (data 44) [] (.reorder (.refl _))
          ⟨rfl, ⟨by decide, by decide, by decide⟩, rfl⟩)
    · rw [emptyRoot]
      rfl
  have later : Prepared a synced current (.normal .immediate) Post.replace :=
    ⟨Post.closed.closed, rfl, .nil, Post.closed.swept, Post.closed.data,
      Post.closed.system, Post.closed.retires, Post.closed.onlySystem,
      Post.closed.systemQueue, Post.closed.deferredQueue, Post.closed.hints⟩
  have done : History a first path newest :=
    .snoc ((firstCommit.snoc (.read .begin)).snoc
      (.start ⟨rfl, rfl, by unfold fits; decide, rfl⟩))
      (.finish (.flush copyOk (.inl rfl) (.installed .immediate Post.replace false
        (w := current) rfl (fun h => by cases h) (.done later))))
  have initial : Valid a first := by
    refine empty ⟨by change 0 < 8; decide, .cons (fun _ h => by cases h) .nil, ?_⟩
    change a.tableTree _ ((d.resolve _ none).getD none) _
    rw [d.empty]
    rfl
  exact ⟨done, (done.verify (Maps.laws d ord) initial).1⟩

theorem twoTables :
    History (Maps.api emptyTable ord) first path newest ∧
    History (Maps.api absent ord) first path newest ∧
    newest.owns 0 transaction old.current.user ∧ old.current.user.root = root 0 ∧
    newest.current.user.root = root 1 ∧
    newest.store 0 = some (data 40) ∧ newest.store 1 = some (data 44) ∧
    emptyTable.resolve newest.store newest.current.user.root = some none ∧
    absent.resolve newest.store newest.current.user.root = none :=
  ⟨(projected emptyTable (some none) rfl (fun _ _ => rfl)).1,
    (projected absent none rfl (fun _ _ => rfl)).1,
    ⟨⟨old.current.user, [transaction]⟩, rfl, .head _, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Project the same reader onto an absent table A while it opens B
-- on the pinned version and keeps an owned value. The directory for
-- B requires a real decoding of the old leaf at page 0.
def neighboring : Maps.Directory cfg fmt :=
  { absent with
    other := fun store r k => k = .otherTable ∧
      db.read store r (.point [3]) (.point (some [40])) }

def observer := Maps.api neighboring ord
def side : Handle := ⟨1, .otherTable⟩
def item : Handle := ⟨2, .value⟩
def pins (hs : List Handle) : Registration Map := ⟨old.current.user, hs⟩
def separate := newest.readers (newest.db.readers.attach 0 (pins [transaction]) .otherTable)
def collected := separate.collect 0 (pins [side, transaction]) .point
def part := collected.readers
  (collected.db.readers.release 0 (pins [item, side, transaction]) side)
def alone := part.readers (part.db.readers.release 0 (pins [item, transaction]) transaction)
def last := alone.readers (alone.db.readers.release 0 (pins [item]) item)
def take : List (Event Map) := [.read (.attach 0 transaction side),
  .read (.owned 0 side .otherGet), .read (.drop 0 side), .read (.drop 0 transaction)]

theorem otherValue :
    History observer first (path ++ take) alone ∧
    ¬observer.present newest.store old.current.user.root ∧
    ¬serves side.kind (.point [3]) ∧
    alone.owns 0 item old.current.user ∧ alone.db.readers.count 1 = 1 ∧
    Step observer alone (.read (.drop 0 item)) last ∧
    last.db.readers.active 0 = none ∧ last.db.readers.count 1 = 0 := by
  have base := projected neighboring none rfl (fun _ _ => rfl)
  have get : db.read newest.store old.current.user.root (.point [3])
      (.point (some [40])) :=
    Maps.observed (dir := dir) (r := root 0) (m := pair 40)
      (leaf (s := newest.store) (p := 0) (v := 40) rfl) rfl _
  have table : Reading observer newest (.attach 0 transaction side) separate :=
    .attach transaction .otherTable (g := pins [transaction]) rfl (.head _)
      True.intro ⟨rfl, rfl, get⟩
  have owned : Reading observer separate (.owned 0 side .otherGet) collected :=
    .owned side .otherGet (g := pins [side, transaction]) rfl (.head _) rfl True.intro
  have close : Reading observer collected (.drop 0 side) part :=
    .drop side (g := pins [item, side, transaction]) rfl (.tail _ (.head _))
  have tx : Reading observer part (.drop 0 transaction) alone :=
    .drop transaction (g := pins [item, transaction]) rfl (.tail _ (.head _))
  have kept : History observer newest take alone :=
    .snoc (.snoc (.snoc (.snoc .nil (.read table)) (.read owned)) (.read close)) (.read tx)
  exact ⟨base.1.append kept, (fun h => by cases h), fun h => h,
    ⟨pins [item], rfl, .head _, rfl⟩, rfl,
    .read (.drop item (g := pins [item]) rfl (.head _)), rfl, rfl⟩

-- A borrowed range or a cloned owned range on B must never become
-- a range on A. Its yielded key and value still arrive together.
theorem otherRange (back : Bool) :
    dependent side.kind .otherRange ∧ dependent side.kind .otherOwnedRange ∧
    dependent .otherOwnedRange .otherOwnedRange ∧
    ¬dependent .otherOwnedRange .ownedRange ∧ ¬dependent side.kind .cursor ∧
    ¬serves .otherRange allRows ∧
    (Take.otherRow back).parent = .otherOwnedRange ∧
    (Take.otherRow back).output.decode = some [.value, .value] :=
  ⟨True.intro, True.intro, True.intro, fun h => h, fun h => h, fun h => h,
    rfl, Readers.decoded _⟩

def interval : List (Event Map) :=
  [.read (.begin 0), .read (.attach 0 transaction table)]
def shrunk : Root := some ⟨1, 0, 1⟩
def released := opened.work.write 1 raw
def eraseOne := change (.update [3] none (some [44])) (root 0)
  single none released (some shrunk)
def edited := opened.edit Post.toClose eraseOne released

-- A reader starts and opens the old table while the guard retains
-- page 1. Only on drop does the single surviving entry replace the
-- two-entry leaf. The old reader still gets both entries from page 0.
theorem removeOnDrop :
    History db first (opening ++ (interval ++ [.change eraseOne])) edited ∧
    opened.store 1 = some (data 44) ∧ edited.store 1 = some raw ∧
    edited.owns 0 table snapshot ∧ db.read edited.store snapshot.root allRows
      (.rows oldRows) := by
  have good := (openingOk.verify (Maps.laws dir ord) init).1
  have waiting : Delayed.Interval db 1 privateCopy interval opened :=
    .read (.read .nil .begin) (.attach transaction .table (g := reg [transaction])
      rfl (.head _) True.intro rfl)
  let ⟨_, _, _, v, live, _, _, drop⟩ :=
    Delayed.law.2 _ _ _ _ _ Post.toClose 1 (Maps.laws dir ord) good rfl rfl waiting
  have eq : Post.toClose = v := Option.some.inj live
  subst v
  have step := drop raw rfl [3] [44] (root 0) shrunk none single rfl
  have leafOk : db.tableTree released.disk.arena.store shrunk single := by
    refine ⟨0, [1], .cons List.not_mem_nil .nil, .leaf (raw := raw) rfl rfl ?_
      single.sorted⟩
    refine ⟨by simp [single], by decide, ?_, by decide⟩
    intro e mem
    rw [(List.mem_cons.mp mem).resolve_right List.not_mem_nil]
    exact ⟨rfl, rfl⟩
  have done := step ⟨update_at_gap [3] [] single.entries (some [44]) none gap
    (pair 44).sorted single.sorted, leafOk⟩
  exact ⟨openingOk.append done.1, rfl, rfl,
    ⟨reg [table, transaction], rfl, .head _, rfl⟩,
    Maps.observed (dir := dir) (r := root 0) (m := pair 40)
      (leaf (s := edited.store) (p := 0) (v := 40) rfl) rfl allRows⟩

-- A real persistent-savepoint change can trigger a rejected
-- downgrade. Keep the writer for the following immediate commit.
theorem downgrade :
    CommitCode.touched Post.changed.tracker.saves.created
      Post.changed.tracker.saves.deleted = some true ∧
    (∀ u z, ¬Exit db Post.changed u (.before .deferred) z) ∧
    ∃ es, History db first
      (es ++ [.read .reject, .finish (Post.system.close Post.pending)
        (.installed .immediate false)]) Post.finished := by
  have prefixPath := Post.reached.append Post.copySystem
  let ⟨modified, _, rejected, denied⟩ := prefixPath.refusal Post.pending rfl rfl
  have done := rejected.snoc (.finish (.installed .immediate Post.system false
    (w := Post.pending) rfl (fun h => by cases h) (.done Post.adopts)))
  rw [List.append_assoc] at done
  exact ⟨modified, (fun u z => (denied u z).1), _, done⟩

end MVCC.Isolation.Schedule.Compound

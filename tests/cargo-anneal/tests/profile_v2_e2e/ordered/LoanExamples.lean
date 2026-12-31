-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import ProgressExamples
import ParkRead
import FieldBounds
import ScanCalls
import ScanDescend
import Init.RCases

namespace Ordered.LoanExamples
open Spec Point TableApi TableProgress TableProgress.Park
open TableApi.Examples (branchWorld)
open Tree.Sample (cfg page zeros valid)
open Point.Fork (first)
open Dispatch (Data unit)
open Ordered.ProgressExamples (owner)

private theorem progress {p : Trusted.MirAst.Program} (checked : specs.property p) :
    TableProgress.Law := checked.2.2.2.2.1.progress

private theorem slices : KeyOrder (Direct.slices cfg) compareBytes :=
  ByteKeys.total { cfg with keyWidth := none, valueWidth := none }

-- The saved leaf has the same key but different padding. Comparing
-- just that key would reattach the indexes and skip the retry.
def savedPage : Bytes := [1, 0, 1, 0, 13, 0, 0, 0, 13, 0, 0, 0, 2, 99] ++ zeros 50

private theorem fields : Fields.LeafFields (Direct.slices cfg) savedPage [first] := by
  let db : Store := fun _ => some savedPage
  have h : Spec.leaf (Direct.slices cfg) db (page 1) [first] :=
    ⟨List.cons_ne_nil _ _, by decide, Fork.singleton _,
      (by change 13 < 4294967296; decide), (by change 13 < 4294967296; decide),
      0, valid 1 (by decide), by decide, 99 :: zeros 50, rfl, rfl, by decide⟩
  obtain ⟨bs, eq, data⟩ := Fields.leaf_fields h
  cases eq
  exact data

def batch : Pinned (Direct.slices cfg) :=
  ⟨⟨.unbounded, savedPage, [0]⟩, [first], ⟨fields, by
      intro i member; cases List.eq_of_mem_singleton member; decide⟩,
    trivial, List.cons_ne_nil _ _⟩

private theorem remaining : WellFormedTree (Direct.slices cfg) Fork.pages 0 Fork.right :=
  ⟨rfl, List.cons_ne_nil _ _, by decide, Fork.singleton _,
    (by change 14 < 4294967296; decide), (by change 16 < 4294967296; decide),
    0, valid 2 (by decide), by decide, zeros 48, rfl, rfl, by decide⟩

-- Both deletions promote the right child with its original checksum.
-- Read the second 16-byte slot from the branch before retiring it.
private def rightSum :=
  readNat 16 (((Fork.pages Fork.root.root).getD []).drop (Fields.checksumPos 1))

-- Erasing by key retires the leaf before its parent. The allocator
-- then refuses the first read of the surviving root.
noncomputable def replaced : Flush.Install :=
  ⟨Flush.rootAt Fork.right rightSum,
    [TreeFlow.num (page 1), TreeFlow.num (page 0)]⟩

noncomputable def after : Flush.Owner := drained (replaced.apply owner)

noncomputable def deny : Scan.World := {branchWorld with allow := fun _ _ => false}

noncomputable def source (root : Data) (_ : Scan.Side) (_ : Bool) : Image (Direct.slices cfg) :=
  match root with
  | .tagged 1 [.fields [_, _, .word 1]] =>
    ⟨deny, rfl, slices, Scan.pointRouting false slices, 0, some Fork.right,
      rightSum, remaining, by decide, TreeFlow.num⟩
  | _ =>
    ⟨branchWorld, rfl, slices, Scan.pointRouting false slices, 1, some Fork.root, 0,
      Fork.tree, by decide, TreeFlow.num⟩

noncomputable def machine : Devices (Direct.slices cfg) :=
  { ProgressExamples.devices with
    read := source
    install := fun a op => match op with
      | .erase _ => replaced
      | _ => a.unchanged
    published := by
      intro a ok op
      cases op with
      | erase => exact fun _ _ => rfl
      | close | splice => exact ok }

private theorem current : Readable machine.read owner.root := fun _ _ => rfl
private theorem updated : Readable machine.read after.root := fun _ _ => rfl

private def leftTip :=
  let raw := (Fork.pages Fork.left.root).getD []
  Pop.atLeaf (Pop.tip (TreeFlow.immutable Fork.left.root raw) 0 1)

-- The left leaf has a sibling to its right. Closing consumes its
-- removal into a forward run. Splicing the run retires the parent
-- before the empty leaf and promotes the remaining child.
private noncomputable def closing : Devices (Direct.slices cfg) :=
  let run := Data.fields [.token 9, Filter.side .front]
  let mid := state (present leftTip) [] false false (some run)
  { machine with
    closeLeaf := fun _ => .ok (.tagged 2 [], mid)
    install := fun a op => match op with
      | .splice _ => ⟨replaced.root, [TreeFlow.num (page 0), TreeFlow.num (page 1)]⟩
      | _ => a.unchanged
    published := by
      intro a ok op
      cases op with
      | splice => exact fun _ _ => rfl
      | erase | close => exact ok }

theorem dropAfterReverse {p} (checked : specs.property p) (pred : Data) :
    let u := Filter.begin (Direct.slices cfg) owner.root pred [2] [6]
    let xs := [first, Fork.second]
    let r := closing.edit owner (some leftTip) [0] true false none
    let out := r.after.owner owner
    (terminal ProgressExamples.reverseScan [.back] u 0 xs).1.range =
      ends owner .back (live r.state) (idle (.included [2])) absent false ∧
    Keep.Cleanup owner r ∧
    out.root = present (TreeFlow.header (page 2) 0 1) ∧
    out.pool.retired = [TreeFlow.num (page 0), TreeFlow.num (page 1)] ∧
    Consumer owner closing ProgressExamples.reverseScan [] u xs ∧
    Consumer owner closing ProgressExamples.reverseScan [.back] u xs :=
  ⟨rfl, (progress checked).retain.2.1 _ _, rfl, rfl,
    (ProgressExamples.variableSkip checked pred closing current).2.2⟩

private theorem differs (q : Page) (raw : Bytes) (atPage : Fork.pages q = some raw) :
    raw ≠ savedPage := by
  intro same
  subst raw
  unfold Fork.pages at atPage
  generalize q.index = i at atPage
  cases i with
  | zero => revert atPage; decide
  | succ i =>
    cases i with
    | zero => revert atPage; decide
    | succ j =>
      cases j with
      | zero => revert atPage; decide
      | succ => cases atPage

private theorem mismatch (a : Flush.Owner) (w : Devices (Direct.slices cfg)) (retry : Bool)
    (ok : Readable w.read a.root) (t : View)
    (live : (w.read a.root .front retry).tree = some t)
    (world : (w.read a.root .front retry).w = branchWorld) :
    ∃ p, ReadAt a w batch.batch .front retry p none ∧ agrees p batch.batch = false := by
  obtain ⟨p, e, h⟩ := fetch a w ok batch .front retry
  have keep := h
  obtain ⟨_, _, _, rest⟩ := h
  rw [live, world] at rest
  obtain ⟨_, _, _, reached, result, leaf⟩ := rest
  cases reached with
  | refused no | interrupted _ _ no => cases no
  | positioned =>
    cases e with
    | some _ => cases result
    | none =>
      obtain ⟨bs, seen, eq⟩ := leaf
      subst p
      refine ⟨_, keep, ?_⟩
      change decide (bs = savedPage) = false
      exact decide_eq_false (differs _ _ seen)

private theorem denied : ReadAt after machine batch.batch .front true none
    (some (TreeFlow.num Fork.right.root)) := by
  obtain ⟨p, e, h⟩ := fetch after machine updated batch .front true
  have keep := h
  obtain ⟨_, _, _, z, x, _, reached, result, pos⟩ := h
  have no := Scan.fetch_error (w := deny) (p := Fork.right.root) (past := []) rfl
  cases reached with
  | interrupted _ get | positioned _ _ get => cases (Scan.deterministic deny no get).2.2
  | refused =>
    cases e with
    | none => cases result
    | some e =>
      change err (TreeFlow.num Fork.right.root) = err e at result
      cases result
      cases pos
      exact keep

def quiet : Rest := ⟨false, input false .unbounded⟩

noncomputable def request : Request :=
  ⟨Direct.slices cfg, owner, quiet, quiet, machine.reply, machine.erase⟩

def resetAt (a : Flush.Owner) := ends a .front quiet.data quiet.data absent false

-- The resolution law chooses the readback from the saved page. Identify
-- that witness by its indexes and bytes instead of replaying a hand-made
-- trace or accepting an arbitrary successful erase.
private theorem sameRows {rows : List Spec.Entry} (xs ys : List (Nat × Spec.Entry))
    (same : xs.map Prod.fst = ys.map Prod.fst)
    (left : ∀ i x, (i, x) ∈ xs → rows[i]? = some x)
    (right : ∀ i x, (i, x) ∈ ys → rows[i]? = some x) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons => cases same
  | cons a xs ih =>
    cases ys with
    | nil => cases same
    | cons b ys =>
      obtain ⟨i, x⟩ := a
      obtain ⟨j, y⟩ := b
      obtain ⟨eq, tail⟩ := List.cons.inj same
      change i = j at eq
      subst j
      have row := (left i x (.head ..)).symm.trans (right i y (.head ..))
      cases row
      exact congrArg ((i, x) :: ·) (ih ys tail (fun _ _ h => left _ _ (.tail _ h))
        (fun _ _ h => right _ _ (.tail _ h)))

private theorem paid (h : Progress) (r : Request) (b : Batch) (rows)
    (valid : Valid r.cfg b rows) (xs) (ids : List.map Prod.fst xs = b.indexes)
    (get : ∀ i x, (i, x) ∈ xs → rows[i]? = some x) : AtIndexes r b rows xs := by
  obtain ⟨ys, proof⟩ := h.resolution r b rows valid
  rw [sameRows xs ys (ids.trans proof.1.symm) get proof.2.1]
  exact proof

private theorem oneAttempt (h : Progress) (r : Request) (layout : r.cfg = Direct.slices cfg) :
    AtIndexes r batch.batch batch.rows [(0, first)] := by
  exact paid h r _ _ (by rw [layout]; exact batch.valid) _ rfl (by
    intro i x mem
    have eq := List.eq_of_mem_singleton mem
    cases eq
    rfl)

private theorem erased (h : Progress) :
    let a := replaced.apply owner
    (∀ it free, Multi.Drain a.pool a.root it free) ∧
      Chain machine [⟨.resolveBatch, [resetAt owner, batch.batch.data],
        Filter.returned (ok unit) (resetAt after)⟩] := by
  have done := oneAttempt h request rfl
  have erase := Chain.resolve (w := machine) request batch [(0, first)] rfl rfl rfl done
  obtain ⟨_, _, _, _, drains, _⟩ := done
  exact ⟨drains.1, erase⟩

private theorem detach (h : Progress) {a : Flush.Owner} {w : Devices (Direct.slices cfg)}
    {p : Option Focus} (read : ReadAt a w batch.batch .front false p none)
    (diff : agrees p batch.batch = false) :
    let u := quiet.data
    Chain w (Park.compare a a .front batch.batch u u absent (landed p) false ++
      [⟨.dropValue, [land (landed p)], unit⟩, grab .endMut (resetAt a) .front u]) := by
  let v := waiting batch.batch
  let u := quiet.data
  have put := Chain.fromRest (a := a) (w := w) .back quiet v absent false
  have before : Chain w (opening a a .front v u u absent none) :=
    .cons (.read ..) (put.call .park)
  have check : Chain w
      (Park.compare a a .front batch.batch u u absent (landed p) false) := by
    have start := Chain.seek (pending := true) read (h.seek a .front batch.batch true u _ none)
    rw [← diff]
    exact before.join (start.cons (.cons (.read ..) (.cons (.write ..) (.check p batch.batch))))
  exact check.join (.cons (.release (land (landed p)))
    (.write (a := a) .front u u absent false))

-- The retry fails only after a successful deletion. The returned
-- range must carry the installed root, not the old one or its queue.
theorem stale {p} (checked : specs.property p) :
    let a := replaced.apply owner
    let start := ends owner .front (waiting batch.batch) quiet.data absent false
    a.root = present (TreeFlow.header (page 2) 0 1) ∧
    a.pool.retired = [TreeFlow.num (page 1), TreeFlow.num (page 0)] ∧
    (∀ it free, Multi.Drain a.pool a.root it free) ∧
    Settles machine .activate start .front
      ⟨some (TreeFlow.num Fork.right.root), resetAt after⟩ ∧
    after.root ≠ owner.root ∧ after.pool.retired = [] := by
  have h := (progress checked).park
  obtain ⟨drains, del⟩ := erased h
  obtain ⟨p, read, diff⟩ := mismatch owner machine false current Fork.root rfl rfl
  let u := quiet.data
  have moved := detach h read diff
  let fault := TreeFlow.num Fork.right.root
  have retry := Chain.seek (pending := false) denied
    (h.seek after .front batch.batch false u absent (some fault))
  have run := ((h.repair owner owner after .front batch.batch u u absent (landed p)).2.1 fault).2
  refine ⟨rfl, rfl, drains, ⟨_, run, (moved.join del).join retry⟩, ?_, rfl⟩
  intro same
  have size := congrArg (fun root : Data => match root with
    | .tagged 1 [.fields [_, _, .word n]] => n
    | _ => 0) same
  exact (by decide : 1 ≠ (2 : Nat)) size

-- A second client starts with only the right leaf. The first saved
-- key is genuinely absent. There is still a nonempty queue to drain.
noncomputable def pending : Flush.Owner :=
  ⟨{owner.pool with retired := [TreeFlow.num (page 7)]}, after.root⟩

noncomputable def missing : Devices (Direct.slices cfg) :=
  { ProgressExamples.devices with
    read := fun _ _ _ => ⟨branchWorld, rfl, slices, Scan.pointRouting false slices, 0,
      some Fork.right, rightSum, remaining, by decide, TreeFlow.num⟩
    reply := fun _ _ => .ok none
    install := fun a _ => ⟨a.root, []⟩
    published := fun _ ok _ => ok }

noncomputable def miss : Request :=
  ⟨Direct.slices cfg, pending, quiet, quiet, missing.reply, missing.erase⟩

-- A release build does not execute the debug assertion on a missing
-- key. The no-op still drains the old queue and performs a single retry.
theorem staleMiss {p} (checked : specs.property p) :
    let t := resolve miss batch.batch [(0, first)]
    let u := quiet.data
    let start := ends pending .front (waiting batch.batch) u absent false
    lookup first.1 Fork.right.rows = none ∧ t.tried = 1 ∧ t.failure = none ∧
    t.events.drop 7 = [⟨.eraseByKey, [PlanDelete.helper miss.cfg, .bytes first.1, .word 0],
        .fields [ok absent, pending.root, .vector pending.pool.retired]⟩,
      ⟨.drainFreed, [Flush.tree pending], unit⟩, Multi.get .pageNext batch.batch.ids absent] ∧
    (∀ it free, Multi.Drain pending.pool pending.root it free) ∧
    t.owner.root = pending.root ∧ t.owner.pool.retired = [] ∧
    ∃ next, Settles missing .activate start .front
      ⟨none, ends after .front (live (land (landed next))) u absent false⟩ := by
  have h := (progress checked).park
  have proof := oneAttempt h miss rfl
  have erase := Chain.resolve (w := missing) miss batch [(0, first)] rfl rfl rfl proof
  obtain ⟨p, read, diff⟩ := mismatch pending missing false (fun _ _ => rfl) Fork.right rfl rfl
  obtain ⟨next, second, _⟩ := mismatch after missing true (fun _ _ => rfl) Fork.right rfl rfl
  let u := quiet.data
  have retry := Chain.seek (pending := false) second
    (h.seek after .front batch.batch false u (landed next) none)
  have call := (h.repair pending pending after .front batch.batch u u absent (landed p)).2.2
    (landed next)
  obtain ⟨_, _, _, _, drains, _⟩ := proof
  exact ⟨by decide, rfl, rfl, rfl, drains.1, rfl, rfl, next, _, call,
    ((detach h read diff).join erase).join
      (retry.cons (.write (a := after) .front u u absent false))⟩

-- An empty index sequence never borrows the helper or drains its queue.
theorem noAttempts {p} (checked : specs.property p) :
    let b := {batch.batch with indexes := []}
    Writes .resolveBatch [resetAt pending, b.data]
      (sides miss ++ [Multi.get .pageNext b.ids absent]) (ok unit) (resetAt pending) := by
  let b := {batch.batch with indexes := []}
  have empty : Valid miss.cfg b batch.rows := ⟨fields, fun _ h => by cases h⟩
  obtain ⟨_, _, _, _, _, run⟩ := paid (progress checked).park miss b _ empty [] rfl
    (fun _ _ h => by cases h)
  exact run

-- Two distinct saved indexes in one leaf, with both column widths
-- variable. The empty first value ends at the start of the second.
private def pair : Batch :=
  ⟨.unbounded, [1, 0, 2, 0] ++ little 4 21 ++ little 4 23 ++ little 4 23 ++ little 4 25 ++
    [2, 5, 0, 91, 87] ++ zeros 39, [0, 1]⟩

private def slots := [(0, first), (1, Fork.second)]

private def pairStore : Store := fun _ => some pair.page

private theorem pairLeaf : Spec.leaf (Direct.slices cfg) pairStore (page 1) Fork.root.rows := by
  have order : ordered (Direct.slices cfg) [first, Fork.second] := by
    refine .cons ?_ (Fork.singleton _)
    intro x mem
    cases List.eq_of_mem_singleton mem
    rfl
  exact ⟨List.cons_ne_nil _ _, by decide, order,
      (by change 23 < 4294967296; decide), (by change 25 < 4294967296; decide),
      0, valid 1 (by decide), by decide, zeros 39, rfl, rfl, by decide⟩

private theorem pairValid : Valid (Direct.slices cfg) pair Fork.root.rows := by
  obtain ⟨bs, eq, data⟩ := Fields.leaf_fields pairLeaf
  cases eq
  refine ⟨data, ?_⟩
  intro i mem
  rcases List.mem_cons.mp mem with rfl | rest
  · decide
  · cases List.eq_of_mem_singleton rest; decide

private def pairRoot : View := ⟨page 1, [], Fork.root.rows⟩
private noncomputable def pairWorld : Scan.World := {branchWorld with store := pairStore}

-- Retain stops at the excluded second row. The first is marked for
-- removal, so finishing must rebuild the underfull root leaf. Model
-- denial of that allocation after queuing the committed old page.
private def rebuilding (e : Data) : Keep.Motion :=
  let pos := Pop.atLeaf (Pop.tip (TreeFlow.immutable (page 1) pair.page) 1 2)
  ⟨fun _ s => s, fun _ _ s =>
    let queued := s.loans.now.pages ++ [TreeFlow.num (page 1)]
    {s with
      pos := some pos
      removed := [.word 0]
      leaf := .error e
      loans := {s.loans with close := {s.loans.now with pages := queued}}}⟩

theorem closeDenied {p} (checked : specs.property p) (pred e : Data) :
    let c := pairWorld.cfg
    let a : Flush.Owner := ⟨Filter.pool c, Flush.rootAt pairRoot 0⟩
    let hi := Endpoint.excluded Fork.second.1
    let w := {ProgressExamples.discard with fixed := false}
    let plan := Keep.Plan.mk a pred w compareBytes hi (rebuilding e)
    ∃ es pos,
      let r := Keep.process plan .unbounded pairRoot.rows (some pos) none
      Flush.Seek a.pool a.root .start es (ok unit) (present pos) ∧
      r.tested = 1 ∧ r.cause = none ∧ r.pending.endResult = some e ∧
      r.error = some e ∧ r.post.poisoned = true ∧ r.post.endResult = some Filter.previous ∧
      r.finalState.loans.now = ⟨a.root, [TreeFlow.num (page 1)]⟩ ∧
      Keep.Body c a.root pred .unbounded hi w compareBytes (rebuilding e)
        pairRoot.rows (some pos) none := by
  obtain ⟨_, _, es, pos, f, _, reached, answer, seek, landing, body⟩ :=
    (progress checked).retain.2.2.1 pairWorld 0 pairRoot slices (Scan.pointRouting false slices)
      ⟨rfl, pairLeaf⟩ (by decide) 0 (fun _ => unit) .unbounded (.excluded Fork.second.1) trivial
  cases reached with
  | refused no | interrupted _ _ no => cases no
  | positioned =>
    cases f with
    | some => cases answer
    | none =>
      obtain ⟨_, _, eq⟩ := landing.2
      subst pos
      exact ⟨es, _, seek, rfl, rfl, rfl, rfl, rfl, rfl, rfl, body ..⟩

-- The no-op loan is distinguished from the installation on a hit.
-- A denied deletion keeps its input root, but still runs drain_freed.
private noncomputable def attempts (fault : Option Bytes) (e : Data) : Request :=
  { miss with
    reply := fun _ k => if fault = some k then .error e else
      if k = first.1 then .ok none else .ok (some (.token 8))
    install := fun a k => if fault = some k then a.unchanged else
      ⟨absent, [TreeFlow.num Fork.right.root]⟩ }

private theorem two (h : Progress) (fault e) :
    AtIndexes (attempts fault e) pair Fork.root.rows slots := by
  refine paid h _ _ _ pairValid _ rfl ?_
  intro i x mem
  rcases List.mem_cons.mp mem with eq | rest
  · cases eq; rfl
  · cases List.eq_of_mem_singleton rest; rfl

theorem resolveTwoKeys {p} (checked : specs.property p) (e : Data) :
    let r := attempts none e
    let late := attempts (some Fork.second.1) e
    let early := attempts (some first.1) e
    let done : Flush.Owner := ⟨after.pool, absent⟩
    let next := fun a => Park.range a quiet.data quiet.data absent
    let start := fun q => sides q ++ erase q pair 0 first (ok absent)
    let args := [resetAt pending, pair.data]
    let hit := erase {r with owner := after} pair 1 Fork.second (ok (present (.token 8)))
    let fail := erase {late with owner := after} pair 1 Fork.second (err e)
    Writes .resolveBatch args (start r ++ hit ++ [Multi.get .pageNext pair.ids absent])
      (ok unit) (next done false) ∧
    Writes .resolveBatch args (start late ++ fail) (err e) (next after true) ∧
    Writes .resolveBatch args (sides early ++ erase early pair 0 first (err e))
      (err e) (next after true) ∧
    (resolve r pair slots).tried = 2 ∧ (resolve late pair slots).tried = 2 ∧
    (resolve early pair slots).tried = 1 := by
  have h := (progress checked).park
  obtain ⟨_, _, _, _, _, ok⟩ := two h none e
  obtain ⟨_, _, _, _, _, late⟩ := two h (some Fork.second.1) e
  obtain ⟨_, _, _, _, _, early⟩ := two h (some first.1) e
  exact ⟨ok, late, early, rfl, rfl, rfl⟩

-- A seek position determines the image used by the subsequent check.
-- In particular one cannot reuse a path and slot and swap in the saved
-- bytes to bypass resolution after an edit.
theorem sameImage {p q : Option Focus} (b : Batch) (h : landed p = landed q) :
    agrees p b = agrees q b := by
  cases p with
  | none => cases q with | none => rfl | some q => cases h
  | some p =>
    cases q with
    | none => cases h
    | some q =>
      have same : p.image = q.image := by
        have eq := congrArg (fun pos : Data => match pos with
          | .tagged 1 [.fields [_, .fields [.fields [.page bs, _], _, _]]] => bs
          | _ => []) h
        exact eq
      change decide (p.image = b.page) = decide (q.image = b.page)
      rw [same]

theorem snapshotImage {p q : Focus} (h : p.page = q.page) :
    p.image = q.image := by
  exact congrArg (fun page : Data => match page with
    | .fields [.page bs, _] => bs
    | _ => []) h

theorem foundLeaf {c : Config} (w : Devices c) (x : Scan.Focus) (bs : Bytes) :
    (found w x bs).leaf = Flush.located x bs := by
  rfl

theorem checkMember {c : Config} {w : Devices c} {es : List Event}
    (h : Chain w es) (p : Option Focus) (b : Batch) (out : Data) :
    Event.mk .matchesPage [land (landed p), .page b.page] out ∈ es →
      out = TreeFlow.boolean (agrees p b) := by
  induction h with
  | nil =>
    intro mem
    cases mem
  | join _ _ left right =>
    intro mem
    cases List.mem_append.mp mem with
    | inl h => exact left h
    | inr h => exact right h
  | simple site _ =>
    intro mem
    have eq := congrArg Event.service (List.eq_of_mem_singleton mem)
    cases site <;> cases eq
  | call site _ _ =>
    intro mem
    have eq := congrArg Event.service (List.eq_of_mem_singleton mem)
    cases site <;> cases eq
  | check q saved =>
    intro mem
    have eq := List.eq_of_mem_singleton mem
    have pos : landed p = landed q := by
      exact congrArg (fun e : Event => match e.inputs with
        | [.fields [v, _, _, _, _, _], _] => v
        | _ => absent) eq
    have pages : b.page = saved.page := by
      exact congrArg (fun e : Event => match e.inputs with
        | [_, .page bs] => bs
        | _ => []) eq
    have result : out = TreeFlow.boolean (agrees q saved) :=
      congrArg Event.result eq
    rw [result, sameImage b pos]
    cases q with
    | none => rfl
    | some q =>
      change TreeFlow.boolean (decide (q.image = saved.page)) =
        TreeFlow.boolean (decide (q.image = b.page))
      rw [pages]
  | _ =>
    intro mem
    have eq := congrArg Event.service (List.eq_of_mem_singleton mem)
    cases eq

theorem rejectsForgedMatch :
    ¬ ∃ p, ReadAt owner machine batch.batch .front false p none ∧
      agrees p batch.batch = false ∧
      Chain machine [⟨.matchesPage, [land (landed p), .page batch.batch.page],
        TreeFlow.boolean true⟩] := by
  intro forged
  obtain ⟨p, _, diff, run⟩ := forged
  have eq := checkMember run p batch.batch _ (List.mem_cons_self ..)
  rw [diff] at eq
  cases eq

-- With the current bytes the very same reader must also report a hit.
theorem matchesCurrent (p : Focus) (b : Batch) (same : p.image = b.page) :
    Chain machine [⟨.matchesPage, [land p.pos, .page b.page], TreeFlow.boolean true⟩] := by
  have hit : agrees (some p) b = true := decide_eq_true same
  have run := Chain.check (w := machine) (some p) b
  rw [hit] at run
  exact run

-- An outstanding mutable loan must not disappear at a segment boundary.
-- Borrow a member iterator, then force each kind of symbolic stop.
private def suspend (term : Term) (guard : Prop) :=
  let borrow := Scan.Statement.assign ⟨3, []⟩ (.borrow ⟨1, [.deref, .field 0]⟩ true)
  let code : List Block := [⟨[borrow], .call (.service .optionMut) [.move ⟨3, []⟩] 4 1⟩,
    ⟨[], term⟩]
  segment (fun _ _ _ => none) code 2 0 (Dispatch.init [.fields [absent], .test guard]) ⟨[], []⟩

theorem noLostLoan (guard : Prop) :
    suspend (.switch (.copy ⟨2, []⟩) [(0, 2)] 3) guard = none ∧
    suspend (.check (.copy ⟨2, []⟩) true 3) guard = none := by
  exact ⟨rfl, rfl⟩

-- The second close runs on the final range. Its PreviousIo reply
-- cannot replace the first error; it still records transaction poison.
private def completed (lost : Bool) : Filter.Finish :=
  ⟨if lost then some (.token 9) else none, none, false, .token 2, .token 3⟩

theorem closeAndDrop {p} (checked : specs.property p) (lost : Bool) :
    let f := completed lost
    let c : Filter.Context := ⟨.token 1, unit⟩
    let v := (⟨.token 3, unit⟩ : Filter.Context).self (.closed lost)
    let tx := some (.token 4 : Data)
    let old := Filter.publicHandle (c.self .running) tx
    let new := Filter.publicHandle v tx
    let again := Filter.closing c f (.closed lost)
    DropSite .publicClose old (Filter.closing c f .running) (Filter.answer f.error) new ∧
    Writes .publicDrop [new] (again :: Filter.poison tx lost) unit new ∧
    Writes .extractDrop [v] [again] unit v ∧
    (lost = true → again.result = Filter.returned (err Filter.previous) v) := by
  let c : Filter.Context := ⟨.token 1, unit⟩
  have done := ((progress checked).extract.2.1 c (completed lost) .running).1
  have witness := done.2.2.2.2 (some (.token 4))
  cases lost with
  | false => exact ⟨witness.1, witness.2.1, witness.2.2, fun bad => by cases bad⟩
  | true => exact ⟨witness.1, witness.2.1, witness.2.2, fun _ => rfl⟩

end Ordered.LoanExamples

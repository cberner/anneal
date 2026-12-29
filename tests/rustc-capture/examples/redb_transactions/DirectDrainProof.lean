-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DirectDrainClient

namespace MVCC.DirectDrain
open Reclaim Isolation ServiceOps

variable {w : Window} {m : Durability} {c : Config} {id base now size : Nat}
  {s t : State} {d z : Disk} {xs : List Nat} {h : Work} {u : Plan}
  {M : Type} {a : Api M} {x : World M} {draft : Draft M} {pass : Pass}
  {b : Flush} {tracked : List Nat} {failed : Bool}

theorem process (run : Drain w (.direct m) d xs z) (ready : Ready w)
    (inv : Inventory c.size w.latest d)
    (align : Aligned c w.durable (Work.start d id) s) (ops : Calls w m d s xs t) :
    Checked w m d s xs t ∧ Aligned c w.durable (Work.start z id) t := by
  induction run generalizing s with
  | done =>
    cases ops
    exact ⟨.done, align⟩
  | step entry pick _ ih =>
    cases ops with
    | step give tail =>
      have safe : Sound c w.latest id (Work.start _ id) := Sound.start inv _
      have result := reply (g := stage w m) ready safe align entry pick
      have next := (released (g := stage w m) ready safe align entry pick give).1
      let ⟨checked, link⟩ := ih (inv.release (inv.2 _ _ entry).1) next tail
      exact ⟨.step result give checked, link⟩

theorem drained {epoch} (link : MemoryOps.Aligned c h s.alloc)
    (eq : z.arena = h.disk.arena) (pass : Pass) (xs : List Nat) :
    MemoryOps.Aligned c (Work.start z epoch) (hand s epoch pass xs).alloc := by
  let ⟨bits, old⟩ := link.shards
  have empty := old.drain.2
  have same : Buddy.Prepare z.arena.store z.arena.pool s.alloc.free :=
    eq.symm ▸ link.blocks
  refine ⟨link.hash, same, link.contents, ⟨bits, ?_⟩, .nil, fun _ h => by cases h⟩
  exact ⟨empty.accurate, empty.unique, empty.member, empty.bits⟩

theorem trackedSet (ok : Sound c now id b.finalWork)
    (link : MemoryOps.Aligned c b.finalWork s.alloc)
    (record : Recorded b tracked) (empty : ∀ p, b.finalWork.adopted p = none) :
    Unpersisted.Added (b.plan x pass) b.finalWork.ledger
      (Shards.take s.alloc.privateSet).1 tracked := by
  have perm := (link.decisions ok).1
  refine ⟨perm, record.1, ?_, empty⟩
  intro p mem
  let ⟨member, own⟩ := record.2 p mem
  exact ⟨perm.mem_iff.mpr member, own⟩

-- If a pending post page acquires a retirement it was already in the
-- post set, and was still current before this writer. It is therefore
-- in the vector selected by this writer, never an old retirement.
theorem moves {ps} (inv : Inventory size now h.disk)
    (link : Unpersisted.Matches base h.disk s.pending)
    (cur : Current h s) (issue : Issuable now u h.disk h.ledger)
    (fresh : Unpersisted.Added u h.ledger ps tracked)
    {p r} (entry : (u.install h.disk h.ledger).journal p = some r)
    (flag : r.post = true) (hit : base < r.born) (row : r.retired ≠ none) :
    (SystemRow u h.disk p ∧ DeferredQueue.test base u h.disk p = true) ∧
      base < now := by
  cases owned : h.ledger.members.contains p with
  | true =>
    have mem := fresh.1.mem_iff.mpr (List.contains_iff_mem.mp owned)
    rw [fresh.fresh issue mem] at entry
    cases entry
    exact False.elim (row rfl)
  | false =>
    simp only [Plan.install, owned, Bool.false_eq_true, ite_false] at entry
    let ⟨a, old, eq⟩ := Option.map_eq_some_iff.mp entry
    subst r
    have post : a.post = true := flag
    have recent : base < a.born := hit
    have wf := (inv.2 p a old).2
    have sys := wf.2.1 post
    have inSet : s.pending.post p = true := by
      rw [link.system, Unpersisted.postPage, Unpersisted.recent, old]
      simp only [post, Option.map_some, Option.getD_some, decide_eq_true recent, Bool.and_self]
    have previous := cur p inSet a old
    have selected : u.released p = true := by
      cases release : u.released p with
      | true => rfl
      | false =>
        apply False.elim
        apply row
        simp only [Plan.update, release, Bool.false_eq_true, ite_false, Plan.carry,
          sys, previous]
    have bound := Nat.lt_of_lt_of_le recent wf.1
    refine ⟨⟨⟨selected, a, .inl old, sys⟩, ?_⟩, bound⟩
    rw [DeferredQueue.test, old]
    exact decide_eq_true recent

theorem origin (x : World M) (draft : Draft M) (pass : Pass) (b : Flush)
    (failed : Bool) (mode : pass.mode = .deferred) :
    (install x draft pass b failed).window.durable = x.window.durable := by
  change (install x draft pass b failed).base.user.id = x.base.user.id
  rw [installedBase, mode]

theorem emitted (laws : Laws a) (ok : Valid a x) (active : x.active draft)
    (prepared : Prepared a x draft pass b) (failed : Bool) :
    let y := install x draft pass b failed
    Drain y.window (.direct pass.mode) y.disk (vector x pass b failed)
      (complete x pass b failed y).disk := by
  have go : Isolation.Publication a x draft pass b failed
      (complete x pass b failed (install x draft pass b failed)) := .done prepared
  have h := go.handled laws ok active
  cases pass with
  | epilogue => exact .done
  | normal mode =>
    cases mode with
    | immediate => exact (h.1 rfl).2
    | deferred =>
      cases failed with
      | true => exact .done
      | false =>
        have run := (h.2 rfl).2
        rw [origin _ _ _ _ _ rfl] at run
        exact run

theorem linked (laws : Laws a) (ok : Valid a x) (live : Writing a x draft)
    (prepared : Prepared a x draft pass b)
    (align : Aligned a.config x.window.durable b.finalWork s)
    (track : pass.mode = .deferred → Recorded b tracked ∧
      ∀ p, b.finalWork.adopted p = none) (failed : Bool) :
    let y := install x draft pass b failed
    Aligned a.config y.window.durable y.work (hand s x.db.clock pass tracked) := by
  refine ⟨drained (z := (install x draft pass b failed).disk) (epoch := x.db.clock)
    align.memory rfl pass tracked, ?_⟩
  have after := (prepared.installed ok laws live failed).1
  cases mode : pass.mode with
  | immediate =>
    have same : (install x draft pass b failed).window.durable =
        (install x draft pass b failed).now := by
      change (install x draft pass b failed).base.user.id =
        (install x draft pass b failed).current.user.id
      rw [installedBase, installedCurrent, mode]
    dsimp only [hand]
    rw [mode, same]
    exact Unpersisted.reset after.sound.inventory
  | deferred =>
    have safe := (prepared.cleaned ok).1
    have add := trackedSet (x := x) (pass := pass) safe align.memory
      (track mode).1 (track mode).2
    dsimp only [hand]
    rw [mode, origin _ _ _ _ _ mode]
    exact Unpersisted.install safe.inventory ok.ready.ordered align.recent
      (prepared.issuable ok live) add

theorem drainedCurrent (ok : Valid a x) (live : Writing a x draft)
    (prepared : Prepared a x draft pass b)
    (align : Aligned a.config x.window.durable b.finalWork s)
    (cur : Current b.finalWork s)
    (track : pass.mode = .deferred → Recorded b tracked ∧
      ∀ p, b.finalWork.adopted p = none)
    (settled : pass.post = true → x.now = x.window.durable)
    (after : Valid a (install x draft pass b false))
    (run : Drain (install x draft pass b false).window (.direct pass.mode)
      (install x draft pass b false).disk (vector x pass b false) z)
    (link : Unpersisted.Matches (install x draft pass b false).window.durable z t.pending) :
    Current (Work.start z id) t := by
  have safe := run.safe after.ready after.sound.inventory
  intro p post r found
  change z.journal p = some r at found
  rw [link.system, Unpersisted.postPage, Unpersisted.recent, found] at post
  rw [Bool.and_eq_true] at post
  have flag : r.post = true := post.2
  have hit : (install x draft pass b false).window.durable < r.born :=
    of_decide_eq_true post.1
  have away : p ∉ vector x pass b false :=
    fun mem => by cases (found.symm.trans (safe.2.2.1 p mem).1)
  have entry := (safe.2.2.2.1 p away).1.symm.trans found
  cases mode : pass.mode with
  | immediate =>
    have same : (install x draft pass b false).window.durable =
        (install x draft pass b false).now := by
      change (install x draft pass b false).base.user.id =
        (install x draft pass b false).current.user.id
      rw [installedBase, installedCurrent, mode]
    rw [same] at hit
    exact False.elim (Nat.not_lt_of_ge (after.sound.inventory.2 p r entry).2.1 hit)
  | deferred =>
    rw [origin _ _ _ _ _ mode] at hit
    have sound := (prepared.cleaned ok).1
    have add := trackedSet (x := x) (pass := pass) sound align.memory
      (track mode).1 (track mode).2
    cases row : r.retired with
    | none => rfl
    | some k =>
      have ne : r.retired ≠ none := fun e => by cases (row.symm.trans e)
      let ⟨moved, less⟩ := moves sound.inventory align.recent cur
        (prepared.issuable ok live) add entry flag hit ne
      apply False.elim
      cases pass with
      | epilogue => exact Nat.not_lt_of_ge (Nat.le_of_eq (settled rfl)) less
      | normal m =>
        change m = .deferred at mode
        subst m
        exact away (((prepared.deferredQueue rfl).partition.2.2.2 p).1.mpr moved)

theorem frame (x : World M) (draft : Draft M) (pass : Pass) (b : Flush)
    (failed : Bool) :
    let y := install x draft pass b failed
    let z := complete x pass b failed y
    z.window = y.window ∧ z.work = Work.start z.disk x.db.clock := by
  cases pass with
  | epilogue => exact ⟨rfl, rfl⟩
  | normal mode =>
    cases mode <;> cases failed <;> exact ⟨rfl, rfl⟩

theorem law : Law := by
  intro M a x w pass b failed s tracked t laws ok active prep align cur saved post calls
  have live := ok.writer w active
  have after := (prep.installed ok laws live failed).1
  have start := linked laws ok live prep align saved failed
  have result := emitted laws ok active prep failed
  let ⟨checked, final⟩ := process result after.ready after.sound.inventory start calls
  let ⟨window, work⟩ := frame x w pass b failed
  refine ⟨start, checked, ?_, ?_⟩
  · rw [window, work]
    exact final
  · intro success
    subst failed
    constructor
    · rw [window, work]
      exact final
    · rw [work]
      exact drainedCurrent ok live prep align cur saved post after result final.recent
    · rw [work]
      exact fun _ => rfl

namespace Client
open Isolation.Schedule Isolation.Schedule.Post NativePrepare.Client

theorem nextStage :
    NativePrepare.Linked db (Driver.primary prepared third NativePrepare.Client.b)
      delivered := by
  have laws := Maps.laws dir ord
  have directory := NativePrepare.Client.directory.flush valid NativePrepare.Client.before
  have result := law _ db prepared third (.normal .immediate) NativePrepare.Client.b
    false done [] delivered laws (directory.1.stable laws valid).1 rfl
    checked.2.1 checked.2.2.1 checked.2.2.2 (fun h => by cases h)
    (fun h => by cases h) receipt.1
  exact result.2.2.2 rfl

end Client

end MVCC.DirectDrain

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MemoryOpsClient
import BitmapPoolProof
import ShardsProof
import PageTrackingProof
import GatesProof
import AllocatorViewProof

namespace MVCC.MemoryOps
open Pages Reclaim PageTracking

variable {c : Config} {h i j : Work} {x y z : State} {p now id : Nat}

theorem Aligned.ready (link : Aligned c h x) (ok : Sound c now id h) :
    Buddy.Valid c.size (x.arena h) :=
  ⟨ok.inventory.1.1, ok.inventory.1.2.prepare link.blocks⟩

theorem Aligned.decisions (link : Aligned c h x) (ok : Sound c now id h) :
    Decisions c h x id := by
  let ⟨bits, m⟩ := link.shards
  refine ⟨m.drain.1, ?_, ?_⟩
  · intro result eq
    have tracked := ((PageTracking.law.2 _ _ link.tracker).1 _ eq).2
    exact ⟨tracked.1, tracked.2.1⟩
  intro p
  have read : h.ledger.uncommitted c.hash p =
      some (Shards.contains x.privateSet p) := by
    rw [ok.accurate.lookup]
    exact congrArg some (Bool.eq_iff_iff.mpr
      (List.contains_iff_mem.trans (m.exactHit p).symm))
  have fate : h.ledger.retire p =
      some (if (Shards.remove x.privateSet p).1 then .freed else .deferred) := by
    have eq : (Shards.remove x.privateSet p).1 = h.ledger.members.contains p :=
      m.shardHas p
    rw [eq, Ledger.disposition]
  refine ⟨read, fate, ?_⟩
  intro v image site fit
  have cow := ok.cow image
  have same : allowed x p site fit = Gates.choose (c.scope id v) h.heap p site fit := by
    change _ = (h.ledger.uncommitted c.hash p).bind _
    rw [read]
    rfl
  have safe := Gates.decisions cow p site fit
  refine ⟨same, fun edit => safe.2.1 (same.symm.trans edit), ?_⟩
  intro reach
  refine ⟨same.trans (safe.2.2 reach), ?_⟩
  have later : h.ledger.retire p = some .deferred := (cow.protectedPage reach).2
  rw [later] at fate
  cases removed : (Shards.remove x.privateSet p).1 with
  | false => rfl
  | true => rw [removed] at fate; cases fate

theorem Aligned.grant {b xs} (link : Aligned c h x) (ok : Sound c now id h)
    (hit : BitmapPool.Issue (x.arena h) x.bitmap p b xs) :
    Buddy.Grant h.disk.arena p xs ∧ p ∉ h.ledger.members := by
  have got := ((BitmapPool.law.2 _ _ _ (link.ready ok)
    link.contents _ _ _).1 hit)
  exact ⟨.trans link.blocks got.1,
    fun mem => (got.2.1 p (ok.privatePages _ mem).1).ne rfl⟩

theorem Aligned.release {b xs} (link : Aligned c h x) (ok : Sound c now id h)
    (live : Live h.disk.arena.store p)
    (ret : BitmapPool.Release (x.arena h) x.bitmap p b xs) :
    Buddy.Prepare (h.free p).disk.arena.store (h.free p).disk.arena.pool xs :=
  .trans (link.blocks.release live)
    ((BitmapPool.law.2 _ _ _ (link.ready ok) link.contents _ _ _).2 live ret)

theorem Aligned.record (link : Aligned c h x) (fresh : p ∉ h.ledger.members) :
    ∃ bits, Shards.Matches (Shards.insert x.privateSet p)
      { h.ledger.insert c.hash p with bits } := by
  let ⟨bits, m⟩ := link.shards
  have miss : Shards.contains x.privateSet p = false := by
    cases r : Shards.contains x.privateSet p with
    | false => rfl
    | true => exact False.elim (fresh ((m.exactHit p).mp r))
  rw [link.hash]
  exact ⟨_, m.add miss⟩

theorem Call.refine {target : Option Nat} (op : Call c h x j y target)
    (ok : Sound c now id h) (link : Aligned c h x) :
    Aligned c j y ∧ (∀ irr, Action c irr h j) ∧
      ∀ g, (∀ n, target = some n → ¬g.frozen n) → Isolation.Cleanup c g h j [] := by
  have test := (link.decisions ok).2.2
  have track := (PageTracking.law.2 _ _ link.tracker).2
  cases op with
  | issue p raw hit size record =>
    let ⟨grant, fresh⟩ := link.grant ok hit
    exact ⟨⟨link.hash, Buddy.reflexive _ _, hit.2.1,
        link.record fresh, (track p _ _).1 record fresh⟩,
      fun _ => .issue p raw _ grant size,
      fun _ _ => .snoc .nil (.allocate p raw _ grant size)⟩
  | write p raw site fit edit size =>
    have own := ((test p).1.trans
      (congrArg some ((Gates.allowed site _ fit).mp edit).1))
    have present := (ok.privatePages _ (ok.owned own)).1
    exact ⟨⟨link.hash, link.blocks.update present _, link.contents,
        link.shards, link.tracker⟩, fun _ => .write p raw own size,
      fun _ admin => .snoc .nil (.write p raw (admin p rfl) own size)⟩
  | free p removed record system ret =>
    have result := (test p).2.1
    rw [removed] at result
    have live := (ok.privatePages _ ((owned_free _ _).mp result)).1
    let ⟨_, m⟩ := link.shards
    exact ⟨⟨link.hash, link.release ok live ret, ret.2.1, ⟨_, m.erase p⟩,
        (track p _ _).2 record system⟩, fun _ => .free p result,
      fun _ admin => .snoc .nil (.free p (admin p rfl) result)⟩
  | defer p _ _ removed =>
    have result := (test p).2.1
    rw [removed] at result
    exact ⟨⟨link.hash, link.blocks, link.contents, link.shards, link.tracker⟩,
      fun _ => .defer p result, fun _ _ => .nil⟩

theorem Run.actions (run : Run c h x j y) (ok : Sound c now id h)
    (link : Aligned c h x) : Actions c none h j ∧ Aligned c j y := by
  induction run with
  | nil => exact ⟨.nil, link⟩
  | step _ op first =>
    have step := op.refine (first.1.effect ok).1 first.2
    exact ⟨.snoc first.1 (step.2.1 none), step.1⟩
  | disable _ first =>
    let ⟨act, old⟩ := first
    exact ⟨act, old.hash, old.blocks, old.contents, old.shards, ignored _⟩

theorem law : Law := by
  intro c now id h x ok link
  refine ⟨link.decisions ok, ?_, fun _ _ _ op => op.refine ok link⟩
  intro j y run
  let ⟨actions, aligned⟩ := run.actions ok link
  exact ⟨actions, actions.effect ok, aligned⟩

end MVCC.MemoryOps

namespace MVCC.MemoryOps.Client
open Pages Reclaim BitmapPool BitmapPool.Client BitmapOps

theorem mark {a : Grid} {p : M1.Page} (ls : Lists a [p]) :
    Lists (BitmapOps.put a p true) [] := by
  intro q
  refine ⟨?_, fun h => by cases h⟩
  intro busy
  cases comparePage q p with
  | inl eq => subst q; rw [same] at busy; cases busy
  | inr ne =>
    rw [different _ _ _ _ ne] at busy
    exact False.elim (ne (List.mem_singleton.mp ((ls q).mp busy)))

theorem exercise :
    let j := (allocated.write 0 [43]).free 0
    Actions cfg none start j ∧ Effect cfg 0 1 none start j ∧ Aligned cfg j released := by
  have noFree : Lists full [] :=
    fun _ => ⟨(fun h => by cases h), fun h => by cases h⟩
  have bits := noFree.clear pair
  have afterSplit := (mark bits).clear (page 1)
  have afterMerge := (mark afterSplit).clear pair
  have once (p : M1.Page) : [p].Nodup :=
    .cons (fun _ h => by cases h) .nil
  have inv : Inventory 1 0 disk := by
    refine ⟨⟨⟨by decide, (fun _ _ e => by cases e), ?_⟩,
      .cons (fun _ h => by cases h) .nil, ?_⟩, fun _ _ e => by cases e⟩
    · intro _ _ h
      let ⟨_, e⟩ := h
      cases e
    · intro _ _ _ h
      let ⟨_, e⟩ := h
      cases e
  have aligned : Aligned cfg start init := ⟨rfl, Buddy.reflexive _ _,
    bits, ⟨_, Shards.initial 1⟩, .nil, fun _ mem => by cases mem⟩
  have run := (calls ⟨afterSplit, once _⟩ ⟨afterMerge, once _⟩).1
  exact (law cfg 0 1 start init (Sound.start inv _) aligned).2.1 _ _ run

end MVCC.MemoryOps.Client

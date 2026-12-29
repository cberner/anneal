-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativePrepareClient

namespace MVCC.NativePrepare
open Reclaim Isolation ServiceOps

variable {M : Type} {a : Api M} {x : World M} {w : Draft M} {s t : State}
  {m : Durability} {b : Flush} {pass : Pass}

theorem noAdoption {c h i y z} (op : MemoryOps.Run c h y i z)
    (empty : ∀ p, h.adopted p = none) : ∀ p, i.adopted p = none := by
  induction op with
  | nil => exact empty
  | disable _ ih => exact ih
  | step _ call ih =>
    intro p
    cases call with
    | free =>
      simp [Work.free, erase, ih]
    | _ => exact ih p

theorem Directory.flush {root binding j alloc recorded}
    (dir : Directory a x w s root binding j alloc recorded)
    (ok : Valid a x) (link : Linked a x s) :
    DataFlush a x w root binding j ∧ Linked a (x.flushed w root j) (shut alloc s) ∧
      recorded.Nodup ∧ ∀ p, p ∈ recorded → p ∈ j.ledger.members := by
  let ⟨ops, next⟩ := dir.ops.actions ok.sound link.aligned.memory
  have table := (ops.effect ok.sound).2.1 rfl
  let ⟨_, closed, order⟩ := dir.tracked
  have tracked := (next.decisions (ops.effect ok.sound).1).2.1 _ (.inr closed)
  refine ⟨⟨dir.live, dir.closed, ops, dir.same, dir.found, dir.tree⟩,
    ⟨⟨⟨next.hash, next.blocks, next.contents, next.shards,
      ⟨.nil, fun _ h => by cases h⟩⟩, sameJournal link.aligned.recent table⟩,
      ?_, noAdoption dir.ops link.privateOnly⟩, order.nodup_iff.mpr tracked.1,
    fun p mem => tracked.2 p (order.mem_iff.mp mem)⟩
  intro p flag r hit
  exact link.current p flag r (congrFun table p ▸ hit)

theorem Scanned.supply {stop} (h : Scanned x m s stop b) (link : Linked a x s) :
    NativeSweep.Supplied x m stop b := by
  let ⟨raw, data, system, d, u, out, rows, both, done, reply⟩ := h
  exact ⟨raw, s.pending, data, system, d, u, out,
    ⟨rows, link.aligned.recent, both, done⟩, reply⟩

theorem Interrupted.abort {e} (h : Interrupted x s e b)
    (link : Linked a x s) : NativeSweep.Abort x e b := by
  unfold Interrupted at h
  unfold NativeSweep.Abort
  cases st : Driver.Loops.stage e <;> rw [st] at h
  · exact h
  · let ⟨n, done⟩ := h
    exact ⟨n, done.supply link⟩
  · exact h.supply link

theorem Interrupted.cut {e} (stop : Interrupted x s e b)
    (ops : Operations a x w (.normal e.mode) b s t) (ok : Valid a x)
    (start : Linked a x s) :
    Driver.Loops.Stopped x e b ∧ Cleanup a.config
      (prepare x w a (.normal e.mode) b.present) x.work b.finalWork b.extracted := by
  let ⟨halt, eligible⟩ := NativeSweep.early (stop.abort start)
  exact ⟨halt, (Run.refine ops ok.ready ok.sound start.aligned start.current eligible).1⟩

theorem Finish.prepare (done : Finish a x w pass b s t)
    (ready : Ready x.window) (ok : Sound a.config x.window.latest x.db.clock x.work)
    (link : Linked a x s) (closed : x.db.leak ≠ .openTable) (flushed : w.pending = none)
    (nonempty : pass.post = true → b.extracted ≠ [])
    (eligible : Extracted (Isolation.prepare x w a pass b.present) x.work b.extracted) :
    Prepared a x w pass b ∧ Aligned a.config x.window.durable b.finalWork t ∧
      Current b.finalWork t := by
  let ⟨ops, link', fresh, absent⟩ :=
    Run.refine done.operations ready ok link.aligned link.current eligible
  have final := (ops.safe ready ok).1
  have ledger : QueueJournal.LedgerOf (b.plan x pass) b.finalWork.disk := by
    intro p r entry
    let ⟨live, valid, post, _⟩ := final.transferred p r entry
    exact ⟨(final.privatePages p live).2, valid.2.1 post⟩
  have empty : pass = .normal .deferred → ∀ p, b.finalWork.adopted p = none := by
    intro eq p
    subst pass
    exact absent rfl p (link.privateOnly p)
  let ⟨_, retires, queues, deferred, hints⟩ :=
    done.rows.delivery ledger empty link'.recent
  exact ⟨⟨closed, flushed, ops, nonempty, done.trees.data, done.trees.system,
    retires, done.trees.onlySystem, queues, deferred, hints⟩, link', fresh⟩

theorem Finish.normal (done : Finish a x w (.normal m) b s t) (ok : Valid a x)
    (link : Linked a x s) (closed : x.db.leak ≠ .openTable) (flushed : w.pending = none)
    (scan : Scanned x m s none b) :
    Driver.Loops.Executed x m b ∧ Prepared a x w (.normal m) b ∧
      Aligned a.config x.window.durable b.finalWork t ∧ Current b.finalWork t := by
  let ⟨allRows, eligible⟩ := NativeSweep.full (scan.supply link)
  exact ⟨allRows, done.prepare ok.ready ok.sound link closed flushed
    (fun e => by cases e) eligible⟩

theorem law : Law :=
  fun _ _ _ _ _ ok link =>
    ⟨fun _ _ _ _ _ dir => dir.flush ok link,
      fun _ _ _ stop ops => stop.cut ops ok link,
      fun _ _ _ closed flushed scan done => done.normal ok link closed flushed scan⟩

namespace Client
open Isolation.Schedule Isolation.Schedule.Post

theorem checked :
    Driver.Loops.Executed prepared .immediate Client.b ∧
      Prepared db prepared third (.normal .immediate) Client.b ∧
      Aligned cfg 2 Client.b.finalWork done ∧ Current Client.b.finalWork done :=
  let dir := directory.flush valid before
  finished.normal (dir.1.stable (Maps.laws Schedule.dir ord) valid).1
    dir.2.1 (fun h => by cases h) rfl scanned

end Client

end MVCC.NativePrepare

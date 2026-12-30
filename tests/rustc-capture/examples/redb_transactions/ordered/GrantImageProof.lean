-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GrantImageClient
import PageWordProof
import AllocEntryProof
import GrantFramesProof

namespace MVCC.GrantImage
open Reclaim PublicMap Pages PageTracking

variable {f : File} {h : Work} {x : MemoryOps.State}
variable {a : Job} {b : BitmapOps.Grid} {pool : Pool}

theorem absentFromSet {c p} (linked : MemoryOps.Aligned c h x)
    (absent : p ∉ h.ledger.members) : Shards.has x.privateSet p = false := by
  obtain ⟨_, shards⟩ := linked.shards
  cases eq : Shards.has x.privateSet p with
  | false => rfl
  | true =>
    have here := (shards.member _ _).mp (List.contains_iff_mem.mp eq)
    exact False.elim (absent here.2)

theorem bitmap (ok : Input f h x a b pool) :
    BitmapPool.Issue (x.arena h) x.bitmap a.p b pool := by
  obtain ⟨_, active, _, grew, _, _, pick, final⟩ := ok.search
  obtain ⟨_, seen, _⟩ := Candidate.located pick
  exact Reservation.law.1 _ _ _ _ _ _ _
    ⟨active, grew, (Candidate.served seen).2.issued, final⟩

private theorem updateSet {t : Policy} {xs : List Nat} {p : Nat}
    (openSet : t ≠ .closed) (linked : Tracks t xs) (absent : p ∉ xs) :
    update true true p t = some (insert p t) := by
  cases t with
  | closed => exact False.elim (openSet rfl)
  | ignore => rfl
  | track ys =>
    have miss : ys.contains p = false := by
      cases eq : ys.contains p with
      | false => rfl
      | true => exact False.elim (absent (linked.2 p (List.contains_iff_mem.mp eq)))
    unfold update
    simp only [ite_true, miss]
    rfl

private theorem vacancy {cache : Spec.Store} (fresh : Fresh h.disk.arena.store a.p)
    (old : PageEvents.Consistent h.disk.arena.store cache) :
    cache a.key = none := by
  cases eq : cache a.key with
  | none => rfl
  | some raw =>
    have found := (old _ _ eq).2
    unfold TableBytes.store at found
    cases pos : h.disk.arena.store (TableBytes.number a.key) with
    | none => rw [pos] at found; cases found
    | some bs => exact False.elim ((fresh a.p ⟨bs, pos⟩).ne rfl)

theorem deliver (ok : Input f h x a b pool) {active hints r}
    (growth : Reservation.Grow h.disk.arena.store x.bitmap a.grow active)
    (retry : GrantFrames.Retry active (GrantFrames.low a.method) (page a.p) b pool hints r) :
    ∃ u, Report f h x a b pool u ∧ u.active = active ∧ u.success.hints = hints ∧
      u.winner.region = r := by
  obtain ⟨_, _, sound⟩ := ok.writer
  have absent := (ok.aligned.grant sound (bitmap ok)).2
  obtain ⟨u, bound, method, grow, tracked, same, plan⟩ :=
    GrantFrames.deliver (x := x) (h := h) ok.search.1 growth retry
      (updateSet ok.active ok.aligned.tracker absent)
  refine ⟨u, ?_, same, plan⟩
  have ready := (PageWord.law.2 _ _ _ _ ok.located)
  have check := AllocEntry.law _ _ _ ready.1
  have seen := GrantFrames.seen bound
  have issued : GrantFrames.Grant a.method h x a.p b pool (insert a.p x.user) :=
    ⟨u, bound, method, tracked⟩
  have hit := (GrantFrames.grant issued).1
  have linked := ok.aligned
  have absent := (linked.grant sound hit).2
  have miss := absentFromSet linked absent
  have got := (BitmapPool.law.2 _ _ _ (linked.ready sound)
    linked.contents _ _ _).1 hit
  have fresh : Fresh h.disk.arena.store a.p := got.2.1
  refine ⟨method, grow, bound, seen, AllocRun.law _ _ _ ready.1 _ _,
    check.1 _ _, ?_, tracked, miss, seen.parent.recorded miss, issued, fresh, ?_, ?_⟩
  · intro M t began
    apply check.2 _ _ _ _ bound.entry
    rw [method, grow]
    exact began
  · intro q live fit
    exact got.2.2 _ _ ready.1.fits fit live
  · intro low uses cache old bs len
    have size : Shape f.size a.p (TableBytes.decode bs) := by
      rw [← ok.same] at len ⊢
      exact ready.2 bs len
    rw [uses] at issued
    exact .issue a.key bs ok.located.valid (vacancy fresh old) issued size

theorem law : Law := by
  intro f h x a b pool ok
  obtain ⟨_, active, hints, growth, _, retry⟩ := ok.search
  obtain ⟨u, report, _⟩ := deliver ok growth retry
  exact ⟨u, report⟩

end MVCC.GrantImage

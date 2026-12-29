-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeSweepClient
import SweepPlanProof
import ExtractionProof

namespace MVCC.NativeSweep
open Reclaim Isolation Isolation.Driver SweepPlan
open Isolation.Driver.Loops (Batch)

variable {M : Type} {x : World M} {m : Durability} {b : Flush}
  {a : QueueIndex.Input} {data system : List Row} {d s : Batch} {stop : Option Nat}
  {mem : Unpersisted.State} {out : Output}

theorem separate (loaded : QueueIndex.Loaded x m a data system) :
    (data.flatMap Row.pages ++ system.flatMap Row.pages).Nodup := by
  have user := loaded.user.indexed
  have admin := loaded.admin.indexed
  refine List.nodup_append.mpr ⟨user.shape.unique, admin.shape.unique, ?_⟩
  intro p l q r same
  subst q
  let ⟨u, hu, has⟩ := List.mem_flatMap.mp l
  let ⟨t, ht, found⟩ := List.mem_flatMap.mp r
  let ⟨i, _, hi, first, _⟩ := (user.index u.key p).mp ⟨u, hu, rfl, has⟩
  let ⟨j, _, hj, second, _⟩ := (admin.index t.key p).mp ⟨t, ht, rfl, found⟩
  have eq := Option.some.inj (hi.symm.trans hj)
  subst j
  rw [first] at second
  cases second

theorem tagged (f : Family) (b : Batch) :
    (tag f b).map Prod.snd = b.chunks := by
  simp [tag, List.map_map, Function.comp_def]

theorem stoppedAt (m : Durability) (d s : Batch) (n : Nat) :
    (prefixJobs m d s n).map Prod.snd =
      match m with
      | .immediate => (d.chunks ++ s.chunks).take n
      | .deferred => d.chunks ++ s.chunks.take n := by
  cases m <;> simp only [prefixJobs, jobs, List.map_take, List.map_append, tagged]

theorem allJobs (d s : Batch) :
    (jobs d s).flatMap Prod.snd = d.chunks.flatten ++ s.chunks.flatten := by
  rw [List.flatMap_def, jobs, List.map_append, tagged, tagged, List.flatten_append]

theorem taken (xs : List (List Nat)) (n : Nat) :
    (xs.take n).flatten.Sublist xs.flatten := by
  have split := congrArg List.flatten (List.take_append_drop n xs)
  rw [List.flatten_append] at split
  exact split ▸ List.sublist_append_of_sublist_left (l₂ := (xs.drop n).flatten)
    (List.Sublist.refl _)

theorem fewer (m : Durability) (d s : Batch) (stop : Option Nat) :
    ((before m d s stop).flatMap Prod.snd).Sublist ((jobs d s).flatMap Prod.snd) := by
  cases stop with
  | none => exact List.Sublist.refl _
  | some n =>
    rw [before, List.flatMap_def, stoppedAt, allJobs]
    cases m with
    | immediate =>
      rw [← List.flatten_append]
      exact taken _ _
    | deferred =>
      rw [List.flatten_append]
      exact (List.Sublist.refl _).append (taken _ _)

theorem replica (loaded : QueueIndex.Loaded x m a data system) :
    ∃ d s, both x.window x.db.clock m data system = some (d, s) ∧
      ((jobs d s).flatMap Prod.snd).Nodup ∧
      ∀ info, Loops.scan x m info data system =
        some (filtered x m d, filtered x m s) := by
  let ⟨d, hd, ld, ed⟩ :=
    planned (x := x) (m := m) (f := .data) (table := data) (hi := upper x m) none data
  let ⟨s, hs, ls, es⟩ :=
    planned (x := x) (m := m) (f := .system) (table := system) (hi := upper x m)
      none system
  refine ⟨d, s, ?_, ?_, ?_⟩
  · rw [both, (SweepPlan.bounds x.window).1, decoded]
    change Option.bind (some (upper x m)) _ = _
    simp only [Option.bind_some, hd, hs, Option.map_some]
  · rw [allJobs]
    exact (separate loaded).sublist (ld.append ls)
  · intro info
    rw [Loops.scan, decoded]
    change Option.bind (some (upper x m)) _ = _
    simp only [Option.bind_some, ed, es, Option.map_some]

theorem trace (stop : Option Nat) (loaded : QueueIndex.Loaded x m a data system)
    (align : Unpersisted.Matches x.window.durable x.disk mem) :
    ∃ d s out, Trace x m stop a mem data system d s out ∧
      Applied x m (before m d s stop) out := by
  let ⟨d, s, planEq, once, _⟩ := replica loaded
  let ⟨out, run, good⟩ := (SweepPlan.law M x).2 m mem align _
    (once.sublist (fewer m d s stop))
  exact ⟨d, s, out, ⟨loaded, align, planEq, run⟩, good⟩

theorem Trace.effects (t : Trace x m stop a mem data system d s out) :
    Applied x m (before m d s stop) out ∧
      ∀ info, Loops.scan x m info data system = some (filtered x m d, filtered x m s) := by
  let ⟨p, q, planEq, once, compare⟩ := replica t.loaded
  rw [t.schedule] at planEq
  cases planEq
  let ⟨r, done, good⟩ := (SweepPlan.law M x).2 m mem t.aligned _
    (once.sublist (fewer m d s stop))
  rw [t.calls] at done
  cases done
  exact ⟨good, compare⟩

theorem flattenJobs (x : World M) (m : Durability) (d s : Batch) :
    ((jobs d s).flatMap Prod.snd).filter (claimable x m) =
      (Loops.results (filtered x m d, filtered x m s)).1 := by
  rw [allJobs, List.filter_append, List.filter_flatten, List.filter_flatten]
  rfl

theorem Trace.whole (t : Trace x m none a mem data system d s out)
    (b : Flush) : Loops.Executed x m (supply b system d s none out) := by
  refine ⟨data, system, Unpersisted.tracking mem, t.loaded.tables rfl, ?_⟩
  rw [t.effects.2, Option.map_some]
  dsimp only [supply, marked]
  rw [t.effects.1.1, before, flattenJobs]
  rfl

theorem Trace.eligible (t : Trace x m stop a mem data system d s out)
    (b : Flush) : Eligible x m (supply b system d s stop out) := by
  let ⟨p, q, r, allRows, applied⟩ := trace none t.loaded t.aligned
  have eq := t.schedule.symm.trans allRows.schedule
  cases eq
  have cover := (Loops.executed.mp (allRows.whole b)).coverage
  refine ⟨t.effects.1.2.2.1, ?_⟩
  intro i h
  apply (cover.pages i).mp
  change i ∈ out.released at h
  change i ∈ r.released
  rw [applied.1, before]
  rw [t.effects.1.1] at h
  exact ((fewer m d s stop).filter _).subset h

theorem portion (x : World M) (m : Durability) (d s : Batch) (n : Nat) :
    Loops.RowPrefix m (filtered x m d) (filtered x m s)
      (((prefixJobs m d s n).flatMap Prod.snd).filter (claimable x m)) := by
  rw [List.flatMap_def, stoppedAt, List.filter_flatten]
  cases m with
  | immediate =>
    let xs := (filtered x .immediate d).chunks ++ (filtered x .immediate s).chunks
    refine ⟨xs.take n, xs.drop n, (List.take_append_drop _ _).symm, ?_⟩
    rw [List.map_take, List.map_append]
    rfl
  | deferred =>
    let xs := (filtered x .deferred s).chunks
    refine ⟨xs.take n, xs.drop n, (List.take_append_drop _ _).symm, ?_⟩
    rw [List.map_append, List.map_take, List.flatten_append]
    rfl

theorem full (h : Supplied x m none b) : Loops.Executed x m b ∧ Eligible x m b := by
  let ⟨_, _, _, _, _, _, _, t, eq⟩ := h
  rw [eq]
  exact ⟨t.whole b, t.eligible b⟩

theorem early {e : ReturnCode.Early} (h : Abort x e b) :
    Loops.Stopped x e b ∧ Eligible x e.mode b := by
  unfold Abort at h
  unfold Loops.Stopped
  cases st : Loops.stage e <;> rw [st] at h
  · refine ⟨h, ?_⟩
    rw [Eligible, h.1]
    exact ⟨.nil, fun _ mem => by cases mem⟩
  · let ⟨n, _, pending, rs, us, d, s, result, t, eq⟩ := h
    rw [eq]
    refine ⟨⟨rfl, rs, us, Unpersisted.tracking pending, _, _, t.loaded.tables rfl,
      t.effects.2 _, ?_⟩, t.eligible b⟩
    dsimp only [supply]
    rw [t.effects.1.1]
    exact portion _ _ _ _ _
  · exact full h

theorem post (x : World M) (purge : Nat) (rs : List Row)
    (unique : (rs.flatMap Row.pages).Nodup) :
    later x.window purge rs = some (pages x.window purge rs,
      transactions x.window purge rs) ∧ (pages x.window purge rs).Nodup := by
  let hi := high x.window (.after purge)
  let ⟨d, plannedRows, sub, sim⟩ :=
    planned (x := x) (m := .immediate) (f := .data) (table := rs) (hi := hi) none rs
  have once : ((tag .data d).flatMap Prod.snd).Nodup := by
    rw [List.flatMap_def, tagged]
    exact unique.sublist sub
  let ⟨r, actual, hit, _⟩ := performed (x := x) (m := .immediate) _
    Unpersisted.clear once (fun _ _ => rfl)
  let ⟨b, result, removed, idsEq⟩ :=
    Loops.extracted x hi (fun _ => (false, false)) rs none rs
  rw [sim] at result
  cases result
  have freed : r.released = pages x.window purge rs := by
    rw [hit, List.flatMap_def, tagged, List.filter_flatten]
    exact removed
  refine ⟨?_, ?_⟩
  · rw [later, (SweepPlan.bounds _).1, decoded]
    change Option.bind (some hi) _ = _
    have markedEq : d.ids = transactions x.window purge rs := idsEq
    simp only [Option.bind_some, plannedRows, actual, Option.map_some, freed, markedEq]
  · rw [← freed, hit]
    exact once.sublist List.filter_sublist

theorem prefixDue {file rows} (published : QueueIndex.Published x file rows)
    (purge n : Nat) :
    let rs := rows.take n
    let ps := pages x.window purge rs
    later x.window purge rs = some (ps, transactions x.window purge rs) ∧
    ps.Nodup ∧ ∀ p, p ∈ ps → Due x.window purge x.disk p := by
  have shape := (QueueIndex.law.2 M x).2 file rows published
  have once := shape.shape.unique
  have part : ((rows.take n).flatMap Row.pages).Nodup := by
    rw [List.flatMap_def, List.map_take]
    rw [List.flatMap_def] at once
    exact once.sublist (taken _ _)
  let ⟨answer, unique⟩ := post x purge (rows.take n) part
  refine ⟨answer, unique, ?_⟩
  intro p mem
  let ⟨k, ⟨r, h, key, has⟩, low⟩ := (collected _ _ _).mp mem
  have full : Appears rows k p :=
    ⟨r, (List.take_sublist n rows).subset h, key, has⟩
  let ⟨i, found, family, row⟩ := (shape.index k p).mp full
  exact ⟨i, k, found, family, row, (dueAt _ _ _).mp low⟩

theorem law : Law := by
  intro M x
  refine ⟨fun _ n _ _ _ _ => trace n, fun _ _ => full, fun _ _ => early, ?_⟩
  intro purge file rows h
  exact ⟨(QueueIndex.law.2 M x).2 file rows h, prefixDue h purge⟩

end MVCC.NativeSweep

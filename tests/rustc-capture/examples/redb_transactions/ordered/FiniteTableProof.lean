-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FiniteTableClient
import TableCallerProof
import CheckedExitProof

namespace MVCC.FiniteTable
open PublicMap TableBytes TableCaller Update.Machine
open Direct.Primitive (Returns)
open PageEvents (backend Consistent)
open Trusted.MirSemantics

variable {f : File} {s : Store} {r : Root} {a : Input}

theorem valid (ok : Accepted f s r a) : a.trial.Valid false f.format a.id :=
  ⟨ok.installed, ok.target, ok.width, ok.layout, PageHistory.valid _ _ _⟩

theorem first (a : Input) : a.log.state 0 = a.before.version := by
  change a.before.version ++ a.delivered.take 0 = _
  rw [List.take_zero, List.append_nil]

theorem size (a : Input) : a.log.writes.length = a.delivered.length := List.length_map _

theorem held (q : Schedule) (n : Nat) (out : Out)
    (saved : a.test.saved out.callerMem = a.delivered.length) :
    (a.edit q n out).held = a.before.version ++ a.delivered := by
  change a.before.version ++ a.delivered.take (a.test.saved out.callerMem) = _
  rw [saved, List.take_length]

-- Extract the transaction check and the machine check from one
-- accepted plan. In particular they agree on the request count.
theorem worker {w : Update.Plan.Work} {value : Option Spec.Bytes} {n out}
    (engine : Update.Plan.Installed a.test.id a.test.e)
    (ok : Update.Table.validates false f.format Direct.Calls.insertBytes
      Direct.Calls.deleteBytes a.before (encode a.key) value a.trial w)
    (run : Returned a n out) :
    a.log.accepts a.db f.format w.q = true ∧
    CheckedExit.Observation a.test out w.q.requests.length := by
  cases value with
  | some bytes =>
    rw [Update.Table.validates, Update.Plan.Trial.adding, Update.Plan.Trial.check,
      Bool.and_eq_true] at ok
    refine ⟨ok.1.1, CheckedExit.law _ _ _ _ ?_ ?_ ok.1.2 n out run⟩
    · exact engine
    · rfl
  | none =>
    rw [Update.Table.validates, Update.Plan.Trial.cutting, Update.Plan.Trial.check,
      Bool.and_eq_true] at ok
    refine ⟨ok.1.1, CheckedExit.law _ _ _ _ ?_ ?_ ok.1.2 n out run⟩
    · exact engine
    · rfl

theorem terminal {w : Update.Plan.Work} {n out} (ok : Accepted f s r a)
    (fits : a.validate f w) (count : w.q.requests.length = a.delivered.length)
    (run : Returned a n out) : Terminal f (a.edit w.q n out) w.q := by
  have engine : Update.Plan.Installed a.test.id a.test.e := ok.target.symm ▸ ok.installed
  obtain ⟨paid, ⟨read, entry, atReturn⟩, visits, saved⟩ := worker engine fits run
  rw [ok.target] at entry atReturn
  have last := held w.q n out (saved.trans count)
  have tail : PageHistory.suffix a.before.version (a.edit w.q n out).held = a.delivered := by
    rw [last, PageHistory.suffix, List.drop_left]
  refine ⟨⟨read, entry, atReturn⟩, visits, ?_, ?_, ?_⟩
  · change (a.edit w.q n out).held = a.before.version ++
      PageHistory.suffix a.before.version (a.edit w.q n out).held
    rw [tail, last]
  · exact (congrArg List.length tail).trans count.symm
  · change (PageHistory.history a.before.version
      (PageHistory.suffix a.before.version (a.edit w.q n out).held)).accepts a.db f.format w.q = true
    rw [tail]
    exact paid

theorem checked (tables : Update.Table.Law) (ordered : Ordered.Production)
    (ok : Accepted f s r a) :
    ∃ q out n, Returns (a.respond f) q ∧ (∀ j, Returned a (n+j) out) ∧
      (∀ j v, Returned a j v → v = out) ∧
      a.test.saved out.callerMem = a.delivered.length ∧
      ∀ fuel, Returned a fuel out → Refined f s r (a.edit q fuel out) := by
  obtain ⟨q, generated, complete, ⟨_, verify⟩, _⟩ := tables.2 f.layout _ a.db
    (PageEvents.contract _ _) a.before a.supply (encode a.key) (a.value.map encode)
    ok.table ok.space
  obtain ⟨out, n, ready, only, saved, count, agrees, live, ⟨w, matchPlan, _, fits⟩, actual⟩ :=
    verify a.state a.test a.log a.budget (valid ok) (first a) ok.check
  subst q
  refine ⟨_, _, _, generated, ready, only, saved.trans (size a), ?_⟩
  intro fuel run
  have observed := terminal ok fits (count.trans (size a)) run
  have image := initialImage ok.initial ok.cache ok.table
  rw [← saved] at agrees
  exact ⟨ok.cache, image, run, agrees, live, completed ordered generated complete observed actual⟩

theorem law (tables : Update.Table.Law) (ordered : Ordered.Production) : Law := by
  intro f s r
  constructor
  · intro a ok
    obtain ⟨q, out, n, got, ready, only, saved, verified⟩ := checked tables ordered ok
    exact ⟨q, out, n, got, ready, only, saved, fun j =>
      ⟨⟨a, q, _, out, ok, got, ready j, rfl⟩, held _ _ _ saved, verified _ (ready j)⟩⟩
  · rintro e ⟨a, q, fuel, out, ok, issued, run, rfl⟩
    obtain ⟨p, v, _, got, _, only, _, verified⟩ := checked tables ordered ok
    have same : p = q := (got (fun t => t = q)).mp ((issued _).mpr rfl)
    subst p
    cases only _ _ run
    exact verified fuel run

end MVCC.FiniteTable

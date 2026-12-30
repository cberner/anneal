-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TablePaymentClient
import TableEventsProof

namespace MVCC.TablePayment
open PublicMap Reclaim TableBytes PageEvents Update.Machine
open FiniteTable (Input)
open TableCaller (Completion)

variable {f : File} {h i j : Work} {x z y : MemoryOps.State}
  {s : Spec.Store} {v w : PageEvents.Version} {e : TableCaller.Edit} {result : Completion}

theorem append (first : PageEvents.Run f s h x v i z)
    (second : PageEvents.Run f (readAt s v) i z w j y) :
    PageEvents.Run f s h x (v ++ w) j y := by
  induction second with
  | nil =>
    rw [List.append_nil]
    exact first
  | @step u _ _ _ _ event _ next prior =>
    rw [← List.append_assoc]
    apply PageEvents.Run.step prior
    rw [readAt, List.foldl_append]
    exact next

theorem suffix {due} (owed : Memory.owed e.call.pages e.out = some due)
    (returned : TableCaller.finish f e = some result) :
    ∃ late, Drop f ((backend e.base).read e.held) due late ∧
      result.after = e.held ++ late := by
  have after : TableCaller.release f e.base e.held due = some result.after := by
    unfold TableCaller.finish at returned
    rw [owed] at returned
    simp only [Option.bind_eq_bind, Option.bind_some] at returned
    simp only [Option.bind_eq_some_iff] at returned
    obtain ⟨_, _, _, _, _, release, eq⟩ := returned
    cases eq
    exact release
  cases due with
  | none =>
    rw [TableCaller.release] at after
    exact ⟨[], .idle, (Option.some.inj after).symm.trans (List.append_nil _).symm⟩
  | some d =>
    rw [TableCaller.release] at after
    cases value : (backend e.base).read e.held d.page with
    | none => rw [value] at after; cases after
    | some bs =>
      rw [value] at after
      exact ⟨_, .erase _ value, (Option.some.inj after).symm⟩

theorem law (caller : FiniteTable.Law) (tables : TableEvents.Law) : Law := by
  intro f now id h x r a valid linked ok scope
  obtain ⟨q, out, n, _, ran, _, _, checked⟩ := (caller f _ r).1 a ok
  let e := a.edit q (n+0) out
  obtain ⟨legal, held, actual⟩ := checked 0
  obtain ⟨result, returned, observed, _, _, changed, _⟩ := actual.result
  obtain ⟨_, due, pending, _, _, _, _, _, _, owed, _, deferred, _⟩ := observed
  obtain ⟨late, drop, after⟩ := suffix owed returned
  have cache : (backend e.base).read e.held = readAt (start a) a.delivered := by
    rw [show e.held = _ from held]
    exact List.foldl_append
  rw [cache] at drop
  rw [held, List.append_assoc] at after
  refine ⟨q, n+0, out, result, due, late, ran 0, returned, ?_, owed, drop,
    changed.old.symm, ?_, ?_⟩
  · rw [← changed.old]
    exact actual.live
  · intro empty
    cases drop with
    | idle => rfl
    | erase =>
      obtain ⟨_, _, _, someValue, _⟩ := deferred
      rw [empty] at someValue
      cases someValue
  intro i z first j y second
  have step : TableEvents.Call f h x r e result (a.delivered ++ late) j y :=
    ⟨legal, scope, returned, after, append first second⟩
  exact ⟨step, tables _ _ _ _ _ _ _ _ _ _ _ valid linked step⟩

end MVCC.TablePayment

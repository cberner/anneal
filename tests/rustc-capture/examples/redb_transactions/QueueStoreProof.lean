-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueStoreClient
import QueueCodeProof
import RepairCodeProof
import DeferredQueueProof

namespace MVCC.QueueStore
open Reclaim Isolation

theorem rotate (xs ys zs : List Nat) : (ys ++ (xs ++ zs)).Perm (xs ++ ys ++ zs) := by
  rw [← List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem written {cap ps extra rows} (ok : write cap ps extra = some rows) :
    rows.flatten.Perm (ps ++ extra.flatten) ∧ (ps = [] → extra = []) := by
  induction extra generalizing ps rows with
  | nil =>
    cases ps with
    | nil => cases ok; exact ⟨.nil, fun _ => rfl⟩
    | cons => cases ok
  | cons add rest ih =>
    rw [write] at ok
    split at ok
    · cases ok
    · rename_i ne
      let current := ps ++ add
      let start := current.length - min current.length cap
      change (write cap (current.take start) rest).map _ = _ at ok
      cases result : write cap (current.take start) rest with
      | none => rw [result] at ok; cases ok
      | some tail =>
        rw [result] at ok
        cases ok
        have keep := (ih result).1
        have same := (keep.append_left (current.drop start)).trans (rotate _ _ _)
        rw [List.take_append_drop] at same
        refine ⟨?_, fun eq => False.elim (ne (eq ▸ rfl))⟩
        rw [List.flatten_cons, List.flatten_cons, ← List.append_assoc ps]
        exact same

theorem diverted {r mem q rows} (ok : defer r mem = some (q, rows)) :
    q.initial = r.initial ∧ q.added = r.additions.flatten ∧
    q.callbacks.Perm (q.waiting mem.pages ++ q.added) ∧
    (q.waiting mem.pages = [] → q.added = []) ∧
    rows.flatten = q.saved mem.pages ∧
    q.execute mem.pages = some (q.direct mem.pages) := by
  unfold defer at ok
  let waiting := r.initial.filter fun p => !mem.pages p
  dsimp only at ok
  cases done : write 200 waiting r.additions with
  | none => rw [done] at ok; cases ok
  | some out =>
    rw [done] at ok
    cases ok
    let ⟨perm, skipped⟩ := written done
    refine ⟨rfl, rfl, perm, ?_, ?_, ?_⟩
    · intro empty
      rw [skipped empty]; rfl
    · simp only [retained, DeferredQueue.saved, List.filter_flatten]
    · simp only [DeferredQueue.execute, DeferredQueue.selected, Option.bind_some,
        Option.map_some, DeferredQueue.direct]

theorem redo {last : Feed} {pages rs attempts} (finish : last.store = some pages)
    (tried : retries rs = some attempts) :
    (batches pages.flatten attempts).Perm (inputs last rs) := by
  induction rs generalizing attempts with
  | nil =>
    cases tried
    exact (written finish).1
  | cons r rs ih =>
    rw [retries] at tried
    cases done : r.feed.store with
    | none => rw [done] at tried; cases tried
    | some out =>
      rw [done, Option.bind_some] at tried
      cases tail : retries rs with
      | none => rw [tail] at tried; cases tried
      | some rest =>
        rw [tail] at tried
        cases tried
        exact (written done).1.append (ih tail)

theorem repaired {r damaged q} (ok : Durable.run r damaged = some q) :
    q.pages.Perm (r.queued damaged) ∧
    q.repair.path = (ReturnCode.policy r.requested damaged).ds ∧
    (match q.repair with | .disabled => false | _ => true) = r.requested := by
  rw [Durable.run] at ok
  cases mode : r.requested with
  | false =>
    rw [mode] at ok
    cases ok
    rw [Durable.queued, mode]
    exact ⟨.refl _, rfl, rfl⟩
  | true =>
    rw [mode] at ok
    cases damaged with
    | true =>
      cases ok
      rw [Durable.queued, mode]
      exact ⟨.refl _, rfl, rfl⟩
    | false =>
      change (retries r.failures).bind _ = _ at ok
      cases tried : retries r.failures with
      | none => rw [tried] at ok; cases ok
      | some rs =>
        rw [tried, Option.bind_some] at ok
        cases finish : r.last.store with
        | none => rw [finish] at ok; cases ok
        | some out =>
          rw [finish] at ok
          cases ok
          rw [Durable.queued, mode]
          exact ⟨(redo finish tried).append_right _, rfl, rfl⟩

theorem law : Law := by
  refine ⟨QueueCode.law, RepairCode.law, fun _ _ _ _ => written,
    fun _ _ _ _ => diverted, ?_⟩
  intro r damaged q ok
  let ⟨order, path, quick⟩ := repaired ok
  exact ⟨order, path, quick, routed q⟩

end MVCC.QueueStore

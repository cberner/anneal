-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstWriteClient
import TablePaymentProof

namespace MVCC.FirstWrite
open PublicMap Reclaim TableBytes Update.Machine
open Trusted.MirSemantics

variable {a : Seed} {f : File}

theorem noLoan {pages s out} (h : Memory.value pages s out = some none) :
    Memory.agrees pages s out = true := by
  unfold Memory.agrees
  split
  · rename_i raw ret
    rw [Memory.value, Memory.readWith, ret] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, eq⟩ := h
    cases eq
  · rfl

-- Use the plan theorem before checking the terminal guard. It consumes
-- just the service history and the finite worker check. The checker
-- reports the very same output as the invocation of the raw query.
theorem observed (plans : Update.Plan.Law) (ok : Checked a f) (s : Store) :
    FiniteTable.Accepted f s none (a.input f) ∧
    ∀ n out, FiniteTable.Returned (a.input f) n out →
      Memory.root a.raw.e.program (insertId false) a.raw.q out.callerMem =
        some (some ⟨a.page, 999, 1⟩) := by
  let t := (a.input f).trial
  let w := a.plan f
  let m := Update.Call.put false f.format blank.header (encode a.key) (encode a.value)
  let init := TreeFlow.Grow.initial f.format (.bytes (encode a.key))
    (.bytes (encode a.value)) blank.header
  have valid : t.Valid false f.format (insertId false) :=
    ⟨ok.entry, ok.target, ok.width, ok.layout, PageHistory.valid _ _ _⟩
  have create := (plans.2 f.layout).2.1
  obtain ⟨out, _, _, only, _, _, _, ⟨old, field, _⟩, _⟩ :=
    create _ _ t blank.directory a.page a.reserve (encode a.key) (encode a.value)
      valid (PageEvents.contract _ _) (fun _ => rfl) ok.pages ok.size ok.room ok.run
  have steps : t.check Direct.Calls.insertBytes m init w = true := ok.run
  rw [Update.Plan.Trial.check, Bool.and_eq_true] at steps
  have prepared : (t.worker Direct.Calls.insertBytes m w).Prepared m t.db t.history := by
    refine ⟨rfl, ok.layout.symm, ok.width.symm, rfl, valid.service, ?_⟩
    change t.history.accepts t.db a.raw.c w.q = true
    rw [ok.layout]
    exact steps.1
  obtain ⟨_, x, v, start, path, _, report⟩ :=
    EditCheck.Worker.accepted prepared steps.2
  dsimp only [Update.Plan.Trial.worker, EditCheck.Worker.t] at start path
  obtain ⟨n, works⟩ := Caller.finite path
  have raw : Caller.invoke t.raw.e t.raw.f t.raw.q (n+0) = some v := by
    rw [Caller.invoke, start]
    exact works 0
  refine ⟨⟨rfl, (fun _ _ h => by cases h),
    ⟨fun _ => rfl, ok.pages, rfl, by change 0 < 2 ^ 64; decide, fun _ h => by cases h⟩,
    ⟨ok.size, ok.room⟩, ok.entry, ok.target, ok.width, ok.layout, ?_⟩, ?_⟩
  · change _ ∧ Update.Table.confirms t Direct.Calls.insertBytes m init w = true
    refine ⟨ok.run, ?_⟩
    rw [Update.Table.confirms, report, only _ _ raw]
    exact noLoan old
  · intro fuel z ran
    rw [only fuel z ran, ← ok.target]
    exact field

theorem law (plans : Update.Plan.Law) (payment : TablePayment.Law) : Law := by
  intro a f ok
  refine ⟨fun s => (observed plans ok s).1, ?_⟩
  intro now id h x j y valid aligned sent
  obtain ⟨accepted, field⟩ := observed plans ok h.disk.arena.store
  obtain ⟨q, n, out, result, ran, miss, call, installed⟩ :=
    TablePayment.Client.first payment valid aligned accepted rfl rfl sent
  refine ⟨q, n, out, result, ran, miss, ?_, call, installed⟩
  have finished := call.returned
  unfold TableCaller.finish at finished
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at finished
  obtain ⟨_, _, b, found, _, _, _, _, eq⟩ := finished
  have same : b = some ⟨a.page, 999, 1⟩ := Option.some.inj (found.symm.trans (field n out ran))
  cases eq
  rw [same]
  rfl

end MVCC.FirstWrite

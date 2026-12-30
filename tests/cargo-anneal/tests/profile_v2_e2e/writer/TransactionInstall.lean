-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TransactionCaller

namespace TransactionReplace
open MVCC MVCC.PublicMap MVCC.Reclaim
open TransactionInsert (file results)
open TransactionDirectory (page)
open TransactionCreate (root)

noncomputable def finalWork (h : Work) := h.write TransactionCreate.number (TableBytes.decode result)

theorem size : Pages.capacity file.size TransactionCreate.number = (TableBytes.decode result).length := by
  redb_kernel_refl

-- The private directory is already present. Pay the single page
-- publication as an in-place edit and discharge the guard at this
-- version, with no further edit, reservation or retirement.
theorem place {now id : Nat} {h : Work} {x : MemoryOps.State}
    (ran : check = true) (live : Loaded h.disk.arena.store)
    (ok : Sound (api file).config now id h) (aligned : MemoryOps.Aligned (api file).config h x)
    (writable : PageCalls.Edit x TransactionCreate.number .insert true) :
    ∃ q n out, ∃ (fin : TableCaller.Completion), let e := update.edit q n out
      fin.table = root ∧
      TableEvents.Call file h x root e fin update.delivered (finalWork h) x ∧
      TableEvents.Installed file h x root e fin update.delivered (finalWork h) x := by
  obtain ⟨q, n, out, fin, due, late, raw, finished, _, owed, drop, _, _, install⟩ :=
    results.tablePayment file _ _ h x _ update ok aligned (accepted live ran) (scope live)
  obtain ⟨field, cleared⟩ := (call ran).2 n out raw
  have eq : due = none := Option.some.inj (owed.symm.trans cleared)
  subst due
  cases drop
  have sent : PageEvents.Run file cache h x update.delivered (finalWork h) x :=
    .step .nil (.write page result .insert true ⟨by decide, by decide, by decide⟩
      (fun bad => by cases bad) writable size)
  obtain ⟨event, got⟩ := install _ _ sent _ _ .nil
  refine ⟨q, n, out, fin, ?_, event, got⟩
  unfold TableCaller.finish at finished
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at finished
  obtain ⟨_, _, b, found, _, _, _, _, done⟩ := finished
  have same : b = some ⟨page, 999, 1⟩ := Option.some.inj (found.symm.trans field)
  cases done
  rw [same]
  rfl

end TransactionReplace

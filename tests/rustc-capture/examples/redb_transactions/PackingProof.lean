-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Packing
import PackCodeProof
import PackSitesProof
import PathProof

namespace MVCC.Packing
open Pages Cow

variable {c : Scope} {h i j : Heap} {s : Site} {grant : Nat}

theorem targetGrant (site : Site) (n : Nat) : target site n = some n := by
  cases site <;> rfl

theorem fate (l : Ledger) (p : Nat) : disposition l p = l.retire p := by
  rw [Ledger.disposition]
  unfold disposition
  cases l.members.contains p <;> rfl

theorem Writes.prefixes (writes : Writes c s grant i j)
    (good : Safe c i) (member : grant ∈ i.ledger.members) :
    Run c i j ∧ Safe c j ∧ j.ledger = i.ledger ∧
      ∀ p, p ≠ grant → j.store p = i.store p := by
  induction writes with
  | nil => exact ⟨.nil, good, rfl, fun _ _ => rfl⟩
  | @next k p _ dest raw size ih =>
    rw [targetGrant, Option.some.injEq] at dest
    subst p
    let ⟨run, ok, same, unchanged⟩ := ih
    have owned : grant ∈ k.ledger.members := by rw [same]; exact member
    have step := (ok.writable owned).2 raw size
    exact ⟨.snoc run step.1, step.2.1, same,
      fun p ne => (away k.store _ ne).trans (unchanged p ne)⟩

theorem copy (ok : Safe c h) : Copy c h := by
  intro site q buf out fresh shape writes
  have initial := (ok.allocate fresh shape).1
  let ⟨more, safe, same, unchanged⟩ := writes.prefixes initial (.head _)
  have run := Moves.appendRun (.snoc .nil (.allocate _ _ fresh shape)) more
  have member : q ∈ out.ledger.members := by rw [same]; exact .head _
  refine ⟨run, safe, safe.writable member, fun _ => fresh.directory,
    (ok.run run).2.preserves ok.covered, ?_⟩
  intro p live
  have ne : p ≠ q := Ne.symm (fresh _ live).ne
  have old : disposition out.ledger p = h.ledger.retire p := by
    rw [fate, same, Ledger.disposition, Ledger.disposition h.ledger]
    simp [reserve, Ledger.insert, ne]
  exact ⟨fresh _ live, (unchanged p ne).trans (away h.store _ ne), old,
    fun seen => old.trans (ok.protectedPage seen).2⟩

theorem retire (ok : Safe c h) : Retire c h := by
  intro p
  rw [fate]
  refine ⟨rfl, ?_, fun deferred => .defer p deferred⟩
  intro free
  have after := ok.free free
  exact ⟨ok.exclusive ((ok.immediate p).mp free), .free p free, after.1,
    after.2.preserves ok.covered⟩

theorem law : Law :=
  ⟨PackCode.law, PackSites.law, targetGrant, fun _ _ ok => ⟨copy ok, retire ok⟩⟩

end MVCC.Packing

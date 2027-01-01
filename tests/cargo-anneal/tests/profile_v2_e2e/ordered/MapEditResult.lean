-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MapEditRows
import OrderedSpec
import TableLoan

namespace Ordered.Edit
open Trusted.MirSemantics
open Spec Dispatch TreeFlow PageLog Update Update.Machine Update.Table

variable {σ τ : Type} {fixed : Bool} {c : Config} {cmp : Compare}
    {db : Direct.Backend τ} {s t : Snapshot τ} {k : Bytes} {value : Option Bytes}

private theorem rootPage (t : Snapshot τ) :
    (Plan.Trial.headerAt t.root (rows t.tree).length).map Memory.Root.page =
      t.tree.map View.root := by
  unfold Snapshot.root
  cases t.tree <;> rfl

-- The M2 and map proofs may produce different witnesses. Match their
-- roots in the actual store before using either witness for readback.
private theorem published (order : KeyOrder c cmp) (reads : Ordered.Law fixed c cmp)
    (before : Ready db c s) (after : Ready db c t)
    (effect : Output fixed c cmp (db.read s.version) s.height s.tree k value
      (lookup k (rows s.tree)) (db.read t.version) t.root (rows t.tree).length) :
    Published fixed c cmp db s k value
      (Plan.Trial.headerAt t.root (rows t.tree).length) t := by
  obtain ⟨level, tree, same, _, _, _, changed⟩ := effect
  have page : t.root.map Prod.fst = t.tree.map View.root := by
    unfold Snapshot.root
    cases t.tree <;> rfl
  obtain ⟨rfl, rfl⟩ := uniqueView changed.valid after.valid (same.trans page)
  have sorted := (reads.initial _ _ _ before.valid before.count).keys
  have reader := (reads.initial _ _ _ after.valid after.count).reopen
  refine ⟨after, rfl, ?_, ?_, changed, ?_, length t.sum reader, reader⟩
  · unfold Snapshot.root
    cases t.tree <;> rfl
  · intro h v valid eq
    exact uniqueView valid after.valid (eq.trans (rootPage t))
  · rw [changed.exactRows]
    exact conserve order k value sorted

theorem result (order : KeyOrder c cmp) (reads : Ordered.Law fixed c cmp)
    (before : Ready db c s) {q : Schedule} {i : ServiceCall σ τ} {out : Out}
    (outcome : Outcome fixed c cmp db s k value q i out)
    (live : Memory.live i.pages out = some (lookup k (rows s.tree))) :
    Result fixed c cmp db s k value q i out := by
  obtain ⟨run, _, root, n, due, header, size, count, owed, ⟨release, drop⟩,
    next⟩ := outcome
  rw [header] at size
  have len : Memory.size (Plan.Trial.headerAt root n) = n := Option.some.inj size
  refine ⟨live, _, due, header, ?_, owed, run, drop, release, ?_⟩
  · rw [len]
    exact count
  intro after released
  obtain ⟨pending, t, deferred, paid, directory, version, rootEq, ready,
    rowsEq, _, effect⟩ := next after released
  subst after root n
  exact ⟨pending, t, deferred, paid, rfl, directory, published order reads before ready effect⟩

-- Resolve a pending guard through its token and the actual held version.
-- This rules out stale bytes even if the old and new values have the
-- same size or another slot contains the same bytes.
theorem live {pages : Memory.Pages} {store : Store} {out : Out} {old}
    (read : Table.Readback pages store out old)
    (loan : Leased pages store out)
    (owed : ∃ due, Memory.owed pages out = some due) :
    Memory.live pages out = some old := by
  obtain ⟨due, charge⟩ := owed
  cases due with
  | none => exact read.1 charge
  | some r =>
    obtain ⟨raw, lo, n, token, current, image, v, ret, _,
      ⟨start, len, drop, rfl⟩, _, handle, _, stored, span, _, observed⟩ := read.2 r charge
    have same := loan token start len drop _ _ ret handle
    cases Option.some.inj (same.symm.trans stored)
    exact observed.mpr span

end Ordered.Edit

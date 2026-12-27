-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Path
import GatesProof
import MovesProof

namespace MVCC.Cow
open Gates Pages
variable {c : Scope} {h i j : Heap} {p q : Nat}

theorem Safe.writable (ok : Safe c h) (mem : p ∈ h.ledger.members) :
    Writable c h p := by
  have own := (ok.owns p).mpr mem
  refine ⟨ok.exclusive own, ?_⟩
  intro raw size
  have after := ok.write own size
  exact ⟨.write _ _ own size, after.1, after.2.preserves ok.covered⟩

theorem Safe.obtain {site fit} (ok : Safe c h)
    (choice : Obtain c h p site fit j q) : Selected c h p j q := by
  cases choice with
  | edit selected =>
    have mem := ((decisions ok p site fit).1.mp selected).1
    exact ⟨.nil, ok, ok.writable mem, fun _ e => e,
      fun reach => False.elim ((ok.privatePages _ mem).2 reach)⟩
  | copy selected q buf fresh shape =>
    have after := (ok.allocate fresh shape).1
    exact ⟨.snoc .nil (.allocate _ _ fresh shape), after, after.writable (.head _),
      fun _ e => .tail _ e, fun reach =>
        ⟨fresh p (ok.covered _ reach), fun _ => fresh.directory⟩⟩

theorem Safe.descend {ps} (ok : Safe c h) (path : Path c h j ps) :
    Run c h j ∧ Safe c j ∧ ∀ p, p ∈ ps → Writable c j p := by
  induction path with
  | root first =>
    have got := ok.obtain first
    refine ⟨got.1, got.2.1, ?_⟩
    intro x mem
    rw [List.mem_singleton.mp mem]
    exact got.2.2.1
  | @down i j p ps child q parent next raw size ih =>
    let ⟨before, prev, perm⟩ := ih
    let ⟨run, good, acquired, keep, _⟩ := prev.obtain next
    have old := (perm p (.head _)).1.2.1
    -- Selecting the child did not consume the parent.
    have parentWrite := (good.writable (keep p old)).2 raw size
    refine ⟨.snoc (Moves.appendRun before run) parentWrite.1,
      parentWrite.2.1, ?_⟩
    intro x mem
    apply parentWrite.2.1.writable
    cases mem with
    | head => exact acquired.1.2.1
    | tail _ earlier => exact keep x (perm x earlier).1.2.1

theorem access : Access := ⟨fun _ _ _ _ _ _ _ ok => ok.obtain,
  fun _ _ _ _ ok => ok.descend⟩

theorem snapshots : Snapshots := by
  intro Map db c s j included phys cover run snap seen
  let ⟨ok, frame⟩ := (start c s phys cover).run run
  have incl := included snap seen
  have f := frame.narrow incl
  refine ⟨f.preserves (fun p reach => cover p (reach.mono incl)), ?_⟩
  intro p reach
  have live := (f.forward reach).mono incl
  exact ⟨(ok.protectedPage live).2,
    fun site fit => (decisions ok p site fit).2.2 live⟩

end MVCC.Cow

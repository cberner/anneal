-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LookupSpec
import ProbeBounds

namespace Point
open Spec Fields

-- A checked probe reads exactly the bytes used in the decision.
private theorem sampled {image off ks cmp q lo hi probes i hit}
    (checked : Checked image off ks cmp q lo hi probes i hit)
    {fuel} (space : hi - lo < fuel) :
    sample image off cmp q fuel lo hi = some (i, hit) := by
  induction checked generalizing fuel with
  | miss =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ space)
    | succ => rw [sample, ite_eq_right (Nat.lt_irrefl _)]
  | hit w eq =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ space)
    | succ =>
      rw [sample, ite_eq_left w.lt]
      dsimp only
      rw [← w.middle, w.bytes.bytes, eq]
  | left w lt _ ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ space)
    | succ =>
      rw [sample, ite_eq_left w.lt]
      dsimp only
      rw [← w.middle, w.bytes.bytes, lt]
      exact ih (Nat.lt_of_lt_of_le (Nat.sub_lt_sub_right w.low w.high)
        (Nat.le_of_lt_succ space))
  | right w gt _ ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_lt_zero _ space)
    | succ =>
      rw [sample, ite_eq_left w.lt]
      dsimp only
      rw [← w.middle, w.bytes.bytes, gt]
      exact ih (Nat.lt_of_lt_of_le
        (Nat.sub_lt_sub_left w.lt (Nat.lt_succ_of_le w.low))
        (Nat.le_of_lt_succ space))

theorem checkedSample {image off ks cmp q n probes i hit}
    (checked : Checked image off ks cmp q 0 n probes i hit) :
    sample image off cmp q (n + 1) 0 n = some (i, hit) :=
  sampled checked (by rw [Nat.sub_zero]; exact Nat.lt_succ_self _)

variable {req : ReadArgs} {fixed : Bool} {c : Config} {cmp : Compare} {s : Store}
  {q : Bytes} {fault : Fault} {r : Snapshot} {a : Reply}

private theorem branchTag {page n} (hdr : Header page 2 n) :
    page.head? ≠ some 1 := by
  rw [hdr.kind]
  decide

theorem observed {owned es}
    (path : Descent req fixed c cmp s q fault r owned es a) :
    Observed c cmp s q fault r a := by
  induction path with
  | miss fields find =>
    let ⟨_, path, _⟩ := find.2.2.1
    apply Observed.done
    unfold inspect
    dsimp only
    rw [ite_eq_left fields.header.kind, fields.header.count.read]
    rw [checkedSample path]
  | hit fields find start stop _ =>
    let ⟨_, path, _⟩ := find.2.2.1
    apply Observed.done
    unfold inspect
    dsimp only
    rw [ite_eq_left fields.header.kind, fields.header.count.read]
    rw [checkedSample path, start, stop]
  | failed fields choose error =>
    let ⟨_, path, _⟩ := choose.2.2.2.2
    apply Observed.done
    unfold inspect
    dsimp only
    rw [ite_eq_right (branchTag fields.header), ite_eq_left fields.header.kind,
      fields.header.count.read]
    rw [checkedSample path]
    dsimp only
    rw [choose.2.2.1.read, error]
  | child fields choose success bytes _ ih =>
    let ⟨_, path, _⟩ := choose.2.2.2.2
    refine .down ?_ ih
    unfold inspect
    dsimp only
    rw [ite_eq_right (branchTag fields.header), ite_eq_left fields.header.kind,
      fields.header.count.read]
    rw [checkedSample path]
    dsimp only
    rw [choose.2.2.1.read, success]
    dsimp only
    rw [bytes]

theorem Observed.unique (run : Observed c cmp s q fault r a)
    {b} (other : Observed c cmp s q fault r b) : b = a := by
  induction run with
  | done step =>
    cases other with
    | done eq => rw [step] at eq; cases eq; rfl
    | down eq => rw [step] at eq; cases eq
  | down step _ ih =>
    cases other with
    | done eq => rw [step] at eq; cases eq
    | down eq tail => rw [step] at eq; cases eq; exact ih tail

private theorem observeRead {n} (run : Read req fixed c cmp s r n q fault a) :
    Observed c cmp s q fault r a := by
  let ⟨_, _, path⟩ := run.2.2
  exact observed path

theorem uniqueReply {n} (run : Read req fixed c cmp s r n q fault a) :
    UniqueReply req fixed c cmp s r n q fault a := by
  have obs := observeRead run
  intro b
  exact ⟨⟨fun other => obs.unique other, fun eq => eq.symm ▸ obs⟩,
    ⟨fun other => obs.unique (observeRead other), fun eq => eq.symm ▸ run⟩⟩

theorem pins {owned es} (walk : Descent req fixed c cmp s q fault r owned es a)
    (g : Guard) (hit : a = .hit g) :
    g.source.image.head? = some 1 ∧
      ∃ used, (used = false ↔ owned = false ∧ g.source = r) ∧
        PinHistory fixed g.source g used es := by
  induction walk with
  | miss => cases hit
  | failed => cases hit
  | @hit leaf used xs i lo hi fields _ _ _ make =>
    cases hit
    refine ⟨fields.header.kind, used, ⟨fun eq => ⟨eq, rfl⟩, And.left⟩,
      leafCalls fixed c q leaf xs.length i true,
      leafArgs c leaf.image xs.length, i, lo, hi, rfl, make, rfl, ?_⟩
    intro n
    have both : Held leaf ⟨n + 2, leaf.image⟩ := .cloned (.clone n)
    have kept : Held leaf ⟨n + 1, leaf.image⟩ :=
      .later both .drop (Nat.succ_pos _)
    refine ⟨.clone n, both, .drop (n + 1), ?_, kept⟩
    cases used
    · exact both
    · exact kept
  | @child parent next owned used ps ks i found rest a fields _ _ _ _ ih =>
    obtain ⟨kind, last, source, earlier, accessor, slot, lo, hi, repr, make,
      tail, keep⟩ := ih hit
    have fresh : g.source ≠ parent := by
      intro eq
      rw [eq] at kind
      exact branchTag fields.header kind
    have notRoot : last = false ↔ owned = false ∧ g.source = parent :=
      ⟨fun h => False.elim (Bool.false_ne_true (source.mp h).1.symm),
        fun h => False.elim (fresh h.2)⟩
    refine ⟨kind, last, notRoot,
      (branchCalls req fixed c q parent ks.length i next.page (ok next.handle) ++
        release owned parent) ++ earlier, accessor, slot, lo, hi, repr, make, ?_, keep⟩
    rw [tail]
    exact (List.append_assoc _ _ _).symm

theorem survives {n g} (run : Read req fixed c cmp s r n q fault (.hit g)) :
    Survives req fixed c cmp s r n q fault g := by
  obtain ⟨es, path, walk⟩ := run.2.2
  obtain ⟨_, used, src, live⟩ := pins walk g rfl
  exact ⟨es, used, path, walk,
    ⟨fun h => (src.mp h).2, fun h => src.mpr ⟨rfl, h⟩⟩, live⟩

theorem outcome {n} (run : Read req fixed c cmp s r n q fault a)
    (exactRun : ∀ out, Execution fixed c cmp s fault (cached req r n) q out ↔
      out = a.result) :
    Outcome req fixed c cmp s r n q fault a := by
  refine ⟨uniqueReply run, exactRun, ?_⟩
  intro g eq
  subst a
  have live := survives run
  refine ⟨live, ?_⟩
  intro v reads others
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, history⟩ := live
  exact reads.2 _ (history others).2.2.2.2

end Point

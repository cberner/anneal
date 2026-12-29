-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocExamples

namespace Reloc.Sample
open Spec Tree.Sample

-- Exercise the separate requirements for page order, disjointness
-- from the live tree, pairwise disjoint grants and write permission.
def badPlan (q : Page) : Plan :=
  { plan allRequested with request := fun p =>
      if ((plan allRequested).request p).isSome then some q else none }

theorem rejectOrder :
    ¬Grants (config .word) (source .word) (badPlan ⟨1, 0, 1⟩) (view .word).pages := by
  intro g
  have wrong := (g.reserved (page 0) (.head _) ⟨1, 0, 1⟩ rfl).2.1
  nomatch wrong

theorem rejectOverlap :
    ¬Grants (config .bytes) (source .bytes) (badPlan (page 1)) (view .bytes).pages := by
  intro g
  have grant := g.reserved (page 0) (.head _) (page 1) rfl
  exact distinct (grant.2.2.2.2 _ (.tail _ (.head _))) rfl

theorem rejectCollision :
    ¬Grants (config .word) (source .word) (badPlan (dest 1)) (view .word).pages := by
  intro g
  exact distinct (g.disjoint _ (.head _) _ (.tail _ (.head _))
    (separated 0 1 (by decide)) (dest 1) (dest 1) rfl rfl) rfl

-- A different-order key at the same address would trip redb's Ord
-- assertion even if the particular lookup was supposed to miss.
theorem rejectOrderTie :
    ¬CanLookup (plan allRequested) ⟨0, 1, 1⟩ := by
  intro safe
  have tie := (safe.2 (page 2) rfl).2 rfl rfl
  nomatch tie

-- The same ordering check applies when free_if_uncommitted tries to
-- remove a page. Destination 0 and this block share their start and
-- select the same shard.
theorem rejectSetTie :
    ¬CanRemove (plan noneRequested) ⟨1, 0, 1⟩ := by
  intro safe
  have tie := (safe.2 (dest 0) rfl).2 rfl rfl
  nomatch tie

theorem rejectCommitted :
    ¬Grants (config .bytes) (source .bytes)
      { plan allRequested with uncommitted := fun _ => false } (view .bytes).pages := by
  intro g
  have wrong := (g.reserved (page 0) (.head _) (dest 0) rfl).2.2.1
  nomatch wrong

def visited : Memory := fun _ => ⟨none, 1, 0, 0, 0⟩
def raw := branchBytes .bytes ++ padding (branchBytes .bytes)

-- Copied permits arbitrary new checksums. A branch with correct new
-- numbers and stale checksums must fail the stronger slot postcondition.
noncomputable def stale :=
  rewriteChildren (address (plan allRequested) visited) 2 raw
    (little 16 11 ++ little 16 22)

theorem rejectStaleChecksum :
    Copied (address (plan allRequested) visited) raw (some stale) ∧
    ¬Slots (plan allRequested) visited (page 0) raw stale := by
  refine ⟨⟨little 16 11 ++ little 16 22, rfl, rfl⟩, ?_⟩
  intro slots
  have eq := (slots rfl 1 (page 2) rfl).2.1
  have bad : (22 : BitVec 8) = 231 :=
    congrArg (fun xs : Bytes => xs.headD 0) eq
  exact (by decide : (22 : BitVec 8) ≠ 231) bad

theorem rejectStaleNumber :
    ¬Slots (plan sparse) visited (page 0) raw raw := by
  intro slots
  have eq := (slots rfl 1 (page 2) rfl).2.2
  have bad : (0 : BitVec 8) = 16 :=
    congrArg (fun xs : Bytes => (xs.drop 2).headD 0) eq
  exact (by decide : (0 : BitVec 8) ≠ 16) bad

theorem rejectUnrequestedChecksum :
    ¬Slots (plan sparse) visited (page 0) raw
      (rewriteChildren (address (plan sparse) visited) 2 raw (deferred ++ deferred)) := by
  intro slots
  have eq := (slots rfl 0 (page 1) rfl).2.1
  have bad : (231 : BitVec 8) = 11 :=
    congrArg (fun xs : Bytes => xs.headD 0) eq
  exact (by decide : (231 : BitVec 8) ≠ 11) bad

-- The return and receiver of any other execution must agree with the
-- witness. A typed wrapper that drops the old length cannot qualify.
theorem rejectLostLength (k : Kind) (after : Memory) :
    ¬Executes k (plan allRequested) k.typed [typed (header (page 0) 77 2), .map]
      (initial (source k)) (ok (flag true)) (typed (header (dest 0) 999 0))
      after := by
  obtain ⟨_, _, run⟩ := moveAll k
  intro other
  have wrong := (run.1.2.2.1.2 _ _ _ other).2.1
  nomatch wrong

-- Exercise the receipt on both actual programs. There must be a
-- returning run, and an implementation losing the length cannot be one.
def Moves (p : Trusted.MirAst.Program) (k : Kind) :=
  let call := Decode.Runs p k (plan allRequested) .typed
    [typed (header (page 0) 77 2), .map] (initial (source k)) (ok (flag true))
  (∃ m, call (typed (header (dest 0) 999 2)) m ∧ SampleResult k allRequested m) ∧
  ∀ m, ¬call (typed (header (dest 0) 999 0)) m

theorem observed {p : Trusted.MirAst.Program} (receipt : Decode.Correct p)
    (k : Kind) : Moves p k := by
  have verified := receipt.2.2 k _ _ _ _ _ (support k).1 (well k)
    (grants k allRequested) (show 2 < 2^64 by decide) 77
  have runs := verified.2.2 (support k).2
  obtain ⟨m, run⟩ := runs.1
  refine ⟨⟨m, run, (runs.2 _ _ _ run).2.2⟩, ?_⟩
  intro out bad
  have wrong := (runs.2 _ _ _ bad).2.1
  nomatch wrong

theorem bothProfiles {p : Trusted.MirAst.Program} (receipt : RelocSpec.specs.property p)
    (k : Kind) : Moves MoveSeq.program k ∧ Moves MoveMir.program k := by
  obtain ⟨_, _, _, _, _, _, _, seq, mir⟩ := receipt
  exact ⟨observed seq k, observed mir k⟩

end Reloc.Sample

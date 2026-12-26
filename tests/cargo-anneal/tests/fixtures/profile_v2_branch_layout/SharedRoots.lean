-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import CountRoots
import SharedHeap
import Trusted.MirSemantics.Boundary

namespace SharedRoots
open SharedHeap Trusted.MirAst Trusted.MirSemantics

/-- Track the registered root of each live allocation. Keeping the lookup
witness lets us recover the tag bound from `CountRoots.regs_root`. -/
noncomputable def initial (cm : CallerMemory) : Loans :=
  ⟨(CountRoots.regs cm).tbState, 1, (CountRoots.regs cm).nextTag,
    fun id t => ∃ size, Found (entryMemoryWithCaller cm) id size ∧
      tbLookupRootTag id (CountRoots.regs cm).allocRootTags = some t⟩

-- Even a zero-byte allocation has a root node. Only positive sizes
-- require a segment with a unique permission for that root.
private theorem root_good {known : SharedTree.Tags} {root : Nat}
    (origin : known root) (onlyRoot : ∀ t, known t → t = root)
    (id size : Nat) :
    SharedTree.Good root size known (CountRoots.rootTree id root size) := by
  refine ⟨origin, ⟨rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    rw [onlyRoot t ht]
    refine ⟨⟨root, none, []⟩, ?_⟩
    simp only [CountRoots.rootTree, miriFindTopoNode?, List.foldl,
      Nat.beq_refl, ite_true]
  · intro n hn
    cases hn with
    | head => exact ⟨origin, (fun _ h => nomatch h), fun _ h => nomatch h⟩
    | tail _ h => cases h
  · cases size with
    | zero => rfl
    | succ n => exact ⟨rfl, Nat.succ_pos n, Nat.zero_add _⟩
  · intro s hs
    cases size with
    | zero => cases hs
    | succ n =>
      cases hs with
      | tail _ h => cases h
      | head =>
        intro t ht
        rw [onlyRoot t ht]
        refine ⟨⟨root, miriNewAccessed .unique .none⟩, ?_, .inr ⟨rfl, rfl⟩⟩
        simp only [miriFindTagEntry?, List.foldl, Nat.beq_refl, ite_true]

-- Registration and lookup both use the first occurrence of each ID,
-- so this step does not need the caller's allocation validity checks.
theorem valid (cm : CallerMemory) :
    Valid (entryMemoryWithCaller cm) (initial cm) := by
  have frames : (initial cm).tree.frames = [] :=
    (CountRoots.regs_preserves cm).1
  have registered {id : Nat} {a : Allocation}
      (ha : miriFindAllocation id cm.allocations = some a) :=
    CountRoots.regs_root (cm := cm)
      ((CountRoots.miriFindAllocation_eq _ _).symm.trans ha)
  refine ⟨?_, ?_, ?_⟩
  · rw [frames]
    intro f hf
    cases hf
  · intro id t ht
    let ⟨_, ⟨_, ha, _, _⟩, tag⟩ := ht
    let ⟨root, lt, hr, _⟩ := registered ha
    rw [Option.some.inj (tag.symm.trans hr)]
    exact lt
  · intro id size found
    let ⟨a, ha, _, len⟩ := found
    let ⟨root, _, tag, tree⟩ := registered ha
    subst size
    refine ⟨root, ⟨_, tree, rfl, root_good ⟨_, found, tag⟩ ?_ _ _⟩, ?_⟩
    · intro t ht
      let ⟨_, _, other⟩ := ht
      exact Option.some.inj (other.symm.trans tag)
    · rw [frames]
      intro f hf
      cases hf

end SharedRoots

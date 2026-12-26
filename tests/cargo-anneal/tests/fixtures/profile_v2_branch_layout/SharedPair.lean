-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedRules

namespace SharedPair
open SharedHeap Trusted.MirAst Trusted.MirSemantics

-- EntryAccessor::new receives two slices of the same page. The interpreter
-- appends each protector to the frame in parameter order and releases both
-- in that order before popping the frame.
structure Paired (x y : Loans) (id : Nat) : Prop where
  stack : y.tree.frames =
    ⟨x.frame, [(id, x.next), (id, x.next + 1)]⟩ :: x.tree.frames
  frames : x.frame < y.frame
  keep : Includes x y
  left : y.known id x.next
  right : y.known id (x.next + 1)

theorem Paired.extend {x y z : Loans} {id : Nat} (h : Paired x y id)
    (g : Extends y z) : Paired x z id :=
  ⟨g.stack.trans h.stack, Nat.lt_of_lt_of_le h.frames g.frames,
    fun j t ht => g.keep j t (h.keep j t ht), g.keep _ _ h.left,
    g.keep _ _ h.right⟩

-- For the validity proof alone, put the second protector on a separate
-- frame so that valid_borrow applies. Combining the two records preserves
-- every protected pair. The allocation trees and tag sets stay unchanged.
private theorem combine {m x p id} {st : MiriTbState} (vx : Valid m x)
    (active : Active x p id)
    (stack : st.frames =
      ⟨x.frame, [(id, x.next), (id, p.next)]⟩ :: x.tree.frames)
    (separate : Valid m (SharedRules.retag p id
      ⟨⟨p.frame, [(id, p.next)]⟩ :: p.tree.frames, st.allocTrees⟩
      (p.frame + 1))) :
    Valid m (SharedRules.retag p id st p.frame) := by
  refine ⟨?_, separate.bound, ?_⟩
  · change Short st.frames p.frame
    rw [stack]
    intro f hf
    cases hf with
    | head => exact active.frames
    | tail _ h => exact Nat.lt_trans (vx.frames f h) active.frames
  · intro j n hit
    let ⟨root, tracked, absent⟩ := separate.trees j n hit
    refine ⟨root, tracked, ?_⟩
    dsimp only [SharedRules.retag] at absent ⊢
    rw [active.stack] at absent
    rw [stack]
    intro f hf hp
    cases hf with
    | head =>
      cases List.mem_cons.mp hp with
      | inl eq =>
        exact absent _ (.tail _ (.head _)) (List.mem_singleton.mpr eq)
      | inr last => exact absent _ (.head _) last
    | tail _ h => exact absent _ (.tail _ (.tail _ h)) hp

theorem beginCall {m x id size t u off len start count}
    (valid : Valid m x) (found : Found m id size)
    (knownA : x.known id t) (knownB : x.known id u)
    (fitA : off + len ≤ size) (fitB : start + count ≤ size) :
    ∃ tree first y, miriBeginFrame x.tree x.frame = .ok tree ∧
      miriReborrowTagRanged m tree (some x.frame) id x.next t .shared false
        .fnEntry true {} off len = .ok (first, x.next) ∧
      miriReborrowTagRanged m first (some x.frame) id (x.next + 1) u .shared
        false .fnEntry true {} start count = .ok (y.tree, x.next + 1) ∧
      y.frame = x.frame + 1 ∧ y.next = x.next + 2 ∧ Valid m y ∧
      Paired x y id := by
  let ⟨tree, p, opened, first, frame, tag, vp, active⟩ :=
    SharedRules.shared.beginCall m x valid id size found t off len true
      knownA fitA
  let ⟨root, old⟩ := vp.trees id size found
  let ⟨a, ha, live, _⟩ := found
  have check : miriCheckFrameOpt (some x.frame) p.tree.frames = .ok () := by
    simp only [active.stack, miriCheckFrameOpt, miriFindFrame?, List.foldl_cons,
      Nat.beq_refl, ite_true, SharedRules.lookup_skips_older valid.frames]
  have borrow := SharedBorrow.borrow SharedNodes.insertLaw SharedRange.split
    (SharedRange.ranged (SharedSegment.segment SharedNodes.eventLaw))
  let ⟨st, second, tracked, registered, _, same⟩ :=
    borrow id root size _ p.tree old.1 (SharedRules.free_of_absent old.2)
      m a ha live p.next u start count (SharedRules.fresh vp id)
      (active.keep id u knownB) fitB (some x.frame) .fnEntry true check rfl rfl
  have stack : st.frames =
      ⟨x.frame, [(id, x.next), (id, p.next)]⟩ :: x.tree.frames := by
    simp only [registered, miriRegisterProtectorOpt, active.stack,
      List.map_cons, Nat.beq_refl, ite_true,
      SharedRules.register_skips_older valid.frames, List.cons_append,
      List.nil_append]
  let ⟨separate, keep, tagged⟩ := SharedRules.valid_borrow
    (st := ⟨⟨p.frame, [(id, p.next)]⟩ :: p.tree.frames, st.allocTrees⟩)
    vp found old tracked same (p.frame + 1) (by
      intro f hf
      refine ⟨?_, hf⟩
      cases hf with
      | head => exact Nat.lt_succ_self _
      | tail _ h => exact Nat.lt_succ_of_lt (vp.frames f h))
  have vy := combine valid active stack separate
  rw [tag] at second stack tagged
  exact ⟨tree, p.tree, SharedRules.retag p id st p.frame, opened, first,
    second, frame, congrArg Nat.succ tag, vy, stack, active.frames,
    fun j k h => keep j k (active.keep j k h), keep _ _ active.tagged, tagged⟩

theorem exitCall {m x y id size} (vx : Valid m x) (vy : Valid m y)
    (found : Found m id size) (active : Paired x y id) :
    ∃ z, miriExitCallFrame m y.tree x.frame = .ok z.tree ∧
      z.frame = y.frame ∧ z.next = y.next ∧ Valid m z ∧ Extends x z ∧
      Includes y z := by
  let ⟨root, old⟩ := vy.trees id size found
  let ⟨a, ha, live, _⟩ := found
  have top : ⟨x.frame, [(id, x.next), (id, x.next + 1)]⟩ ∈ y.tree.frames := by
    rw [active.stack]
    exact .head _
  have nonroot (t : Nat) (ht : (id, t) ∈ [(id, x.next), (id, x.next + 1)]) :
      t ≠ root := by
    intro eq
    subst t
    exact old.2 _ top ht
  have release :=
    SharedRelease.release (SharedSegment.segment SharedNodes.eventLaw)
  let ⟨first, okA, tracked, frames, same⟩ :=
    release id root size _ y.tree old.1 (SharedRules.free_of_absent old.2)
      _ active.left (nonroot _ (.head _))
  let ⟨last, okB, tracked', frames', same'⟩ :=
    release id root size _ first tracked
      (SharedRules.free_of_absent (frames.symm ▸ old.2))
      _ active.right (nonroot _ (.tail _ (.head _)))
  let st := miriEndCall last x.frame
  have exited : miriExitCallFrame m y.tree x.frame = .ok st := by
    simp only [miriExitCallFrame, miriFindFrame?, active.stack,
      List.foldl_cons, Nat.beq_refl, ite_true,
      SharedRules.lookup_skips_older vx.frames, miriReleaseTagListForward,
      List.foldl_nil, ha, live, okA, okB, st]
  have stack : st.frames = x.tree.frames := by
    simp only [st, miriEndCall, frames', frames, active.stack, List.foldl_cons,
      Nat.beq_refl, ite_true, SharedRules.end_keeps_older vx.frames,
      List.nil_append]
  refine ⟨{ y with tree := st }, exited, rfl, rfl,
    SharedRules.valid_access (st := st) vy found old tracked'
      (fun j ne => (same' j ne).trans (same j ne)) ?_,
    ⟨stack, Nat.le_of_lt active.frames, active.keep⟩, fun _ _ h => h⟩
  rw [stack, active.stack]
  exact fun _ h => .tail _ h

end SharedPair

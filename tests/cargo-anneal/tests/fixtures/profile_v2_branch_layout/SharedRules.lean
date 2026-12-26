-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedHeap
import SharedRange
import SharedNodes
import SharedBorrow
import SharedSegment
import SharedRelease

namespace SharedRules
open SharedHeap SharedTree Trusted.MirAst Trusted.MirSemantics

-- The interpreter collects protectors by allocation before testing a tag.
-- A tag on another allocation cannot protect this allocation's root.
theorem free_of_absent {st : MiriTbState} {id root : Nat}
    (absent : ∀ f, f ∈ st.frames → (id, root) ∉ f.protectedTags) :
    Free id root st := by
  have missing : root ∉ miriProtectedTagsOnAlloc id st.frames := by
    unfold miriProtectedTagsOnAlloc
    refine List.foldlRecOn (motive := fun ts : List Nat => root ∉ ts)
      st.frames _ List.not_mem_nil ?_
    intro _ ih f hf
    refine List.foldlRecOn (motive := fun ts : List Nat => root ∉ ts)
      f.protectedTags _ ih ?_
    intro ts prior pair hp
    cases eq : Nat.beq pair.1 id with
    | false => exact prior
    | true =>
      intro mem
      cases List.mem_append.mp mem with
      | inl old => exact prior old
      | inr last =>
        apply absent f hf
        rw [← Nat.eq_of_beq_eq_true eq, List.mem_singleton.mp last]
        exact hp
  unfold Free miriNatListMem
  refine List.foldlRecOn (motive := fun b => b = false) _ _ rfl ?_
  intro _ ih t ht
  rw [ih]
  exact Bool.eq_false_iff.mpr fun eq =>
    missing ((Nat.eq_of_beq_eq_true eq).symm ▸ ht)

variable {fs : List MiriFrameProtectors} {fid : Nat}

private theorem older (short : Short fs fid)
    (f : MiriFrameProtectors) (hf : f ∈ fs) : Nat.beq f.frameId fid = false :=
  Bool.eq_false_iff.mpr fun eq =>
    Nat.ne_of_lt (short f hf) (Nat.eq_of_beq_eq_true eq)

-- Frame lookup returns the last match. A fresh frame at the head remains
-- the only match even after any nested calls have returned.
theorem lookup_skips_older (short : Short fs fid)
    (acc : Option MiriFrameProtectors) :
    fs.foldl (fun a f => if Nat.beq f.frameId fid then some f else a) acc =
      acc := by
  refine List.foldlRecOn (motive := fun a => a = acc) fs _ rfl ?_
  intro _ ih f hf
  rw [older short f hf]
  exact ih

theorem register_skips_older (short : Short fs fid) (id tag : Nat) :
    fs.map (fun f => if Nat.beq f.frameId fid then
      { f with protectedTags := f.protectedTags ++ [(id, tag)] }
      else f) = fs := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    rw [List.map_cons, older short f (.head _),
      ih (fun g hg => short g (.tail _ hg))]
    rfl

theorem end_keeps_older (short : Short fs fid)
    (acc : List MiriFrameProtectors) :
    fs.foldl (fun a f => if Nat.beq f.frameId fid then a else a ++ [f]) acc =
      acc ++ fs := by
  induction fs generalizing acc with
  | nil => exact (List.append_nil acc).symm
  | cons f rest ih =>
    rw [List.foldl_cons, older short f (.head _), List.append_cons acc f rest]
    exact ih (fun g hg => short g (.tail _ hg)) _

variable {m : MemoryState} {x : Loans} {id size root : Nat}

-- Each step updates at most one allocation tree. A new frame can
-- protect only the fresh tag. Every old root lies below that tag, so
-- even roots in the unchanged trees remain unprotected.
theorem valid_step {y : Loans} (v : Valid m x) (found : Found m id size)
    (old : Tracks id root size (x.known id) x.tree ∧
      ∀ f, f ∈ x.tree.frames → (id, root) ∉ f.protectedTags)
    (tracked : Tracks id root size (y.known id) y.tree)
    (same : Same id x.tree y.tree)
    (others : ∀ j, j ≠ id → y.known j = x.known j)
    (bound : ∀ j t, y.known j t → t < y.next)
    (frames : ∀ f, f ∈ y.tree.frames → f.frameId < y.frame ∧
      f ∈ ⟨x.frame, [(id, x.next)]⟩ :: x.tree.frames) : Valid m y := by
  refine ⟨fun f hf => (frames f hf).1, bound, ?_⟩
  have keep {j r n : Nat} (prior : Tracks j r n (x.known j) x.tree ∧
      ∀ f, f ∈ x.tree.frames → (j, r) ∉ f.protectedTags) :
      ∀ f, f ∈ y.tree.frames → (j, r) ∉ f.protectedTags := by
    intro f hf hp
    cases (frames f hf).2 with
    | head =>
      let ⟨_, _, _, good⟩ := prior.1
      exact Nat.ne_of_lt (v.bound j r good.origin)
        (congrArg Prod.snd (List.mem_singleton.mp hp))
    | tail _ h => exact prior.2 _ h hp
  intro j n hit
  cases Decidable.em (j = id) with
  | inl eq =>
    subst j
    let ⟨a, ha, _, len⟩ := found
    let ⟨a', ha', _, len'⟩ := hit
    have eq := Option.some.inj (ha.symm.trans ha')
    subst a'
    rw [← len', len]
    exact ⟨root, tracked, keep old⟩
  | inr ne =>
    let ⟨r, prior⟩ := v.trees j n hit
    refine ⟨r, ?_, keep prior⟩
    unfold Tracks
    rw [same j ne, others j ne]
    exact prior.1

-- Reads and call exits keep all known tags. An exit removes a frame,
-- so only membership in the old stack is required.
theorem valid_access {st : MiriTbState} (v : Valid m x)
    (found : Found m id size)
    (old : Tracks id root size (x.known id) x.tree ∧
      ∀ f, f ∈ x.tree.frames → (id, root) ∉ f.protectedTags)
    (tracked : Tracks id root size (x.known id) st)
    (same : Same id x.tree st)
    (subset : ∀ f, f ∈ st.frames → f ∈ x.tree.frames) :
    Valid m { x with tree := st } :=
  valid_step v found old tracked same (fun _ _ => rfl) v.bound
    fun f hf => ⟨v.frames f (subset f hf), .tail _ (subset f hf)⟩

def retag (x : Loans) (id : Nat) (st : MiriTbState) (frame : Nat) :
    Loans :=
  ⟨st, frame, x.next + 1, fun j =>
    if j = id then add (x.known id) x.next else x.known j⟩

theorem valid_borrow {st : MiriTbState} (v : Valid m x)
    (found : Found m id size)
    (old : Tracks id root size (x.known id) x.tree ∧
      ∀ f, f ∈ x.tree.frames → (id, root) ∉ f.protectedTags)
    (tracked : Tracks id root size (add (x.known id) x.next) st)
    (same : Same id x.tree st) (frame : Nat)
    (frames : ∀ f, f ∈ st.frames → f.frameId < frame ∧
      f ∈ ⟨x.frame, [(id, x.next)]⟩ :: x.tree.frames) :
    let y := retag x id st frame
    Valid m y ∧ Includes x y ∧ y.known id x.next := by
  let y := retag x id st frame
  have hit : y.known id = add (x.known id) x.next := ite_eq_left rfl
  have miss (j : Nat) (ne : j ≠ id) : y.known j = x.known j := ite_eq_right ne
  have tags (j t : Nat) :
      (x.known j t → y.known j t) ∧ (y.known j t → t < x.next + 1) := by
    cases Decidable.em (j = id) with
    | inl eq =>
      subst j
      rw [hit]
      refine ⟨Or.inl, ?_⟩
      intro ht
      cases ht with
      | inl prior => exact Nat.lt_succ_of_lt (v.bound id t prior)
      | inr eq => subst t; exact Nat.lt_succ_self _
    | inr ne =>
      rw [miss j ne]
      exact ⟨fun h => h, fun h => Nat.lt_succ_of_lt (v.bound j t h)⟩
  refine ⟨valid_step (y := y) v found old ?_ same miss
    (fun j t => (tags j t).2) frames, fun j t => (tags j t).1, ?_⟩
  · rw [hit]
    exact tracked
  · change y.known id x.next
    rw [hit]
    exact .inr rfl

theorem fresh (v : Valid m x) (id : Nat) : ¬ x.known id x.next :=
  fun ht => Nat.lt_irrefl _ (v.bound id _ ht)

-- Lift the per-allocation laws to the heap used by the reader proofs.
-- A call protects a fresh receiver tag while the caller's tags for the
-- receiver and backing slice remain available for repeated reads.
theorem rules (r : SharedTree.RangeLaw) (b : SharedTree.BorrowLaw)
    (e : SharedTree.ReleaseLaw) : SharedHeap.Rules where
  read m x v id size found t off len ht fit := by
    let ⟨root, old⟩ := v.trees id size found
    let ⟨st, ok, tracked, stack, same⟩ := r id root size _ x.tree old.1
      (free_of_absent old.2) t off len .visitChildrenOfAccessed ht fit
    refine ⟨{ x with tree := st }, ok, rfl, rfl,
      valid_access v found old tracked same ?_,
      stack, Nat.le_refl _, fun _ _ h => h⟩
    rw [stack]
    exact fun _ h => h

  borrow m x v id size found t off len ht fit := by
    let ⟨root, old⟩ := v.trees id size found
    let ⟨a, ha, live, _⟩ := found
    let ⟨st, ok, tracked, stack, _, same⟩ := b id root size _ x.tree old.1
      (free_of_absent old.2) m a ha live x.next t off len (fresh v id)
      ht fit none .default_ false rfl rfl rfl
    let ⟨valid, keep, tagged⟩ := valid_borrow v found old tracked same x.frame
      (by
        rw [stack]
        exact fun f hf => ⟨v.frames f hf, .tail _ hf⟩)
    exact ⟨retag x id st x.frame, ok, rfl, rfl, valid,
      ⟨stack, Nat.le_refl _, keep⟩, tagged⟩

  beginCall m x v id size found t off len implicitWrites ht fit := by
    let ⟨root, old⟩ := v.trees id size found
    let ⟨a, ha, live, _⟩ := found
    let tree : MiriTbState :=
      ⟨⟨x.frame, []⟩ :: x.tree.frames, x.tree.allocTrees⟩
    have start : miriBeginFrame x.tree x.frame = .ok tree := by
      simp only [tree, miriBeginFrame, miriFindFrame?,
        lookup_skips_older v.frames]
    have check : miriCheckFrameOpt (some x.frame) tree.frames = .ok () := by
      simp only [tree, miriCheckFrameOpt, miriFindFrame?, List.foldl_cons,
        Nat.beq_refl, ite_true, lookup_skips_older v.frames]
    let ⟨st, ok, tracked, registered, _, same⟩ := b id root size _ tree old.1
      (free_of_absent (st := x.tree) old.2) m a ha live x.next t off len
      (fresh v id) ht fit (some x.frame) .fnEntry implicitWrites check rfl rfl
    have stack : st.frames = ⟨x.frame, [(id, x.next)]⟩ :: x.tree.frames := by
      simp only [registered, tree, miriRegisterProtectorOpt, List.map_cons,
        Nat.beq_refl, ite_true, register_skips_older v.frames, List.nil_append]
    let ⟨valid, keep, tagged⟩ := valid_borrow v found old tracked same
      (x.frame + 1) (by
        rw [stack]
        intro f hf
        refine ⟨?_, hf⟩
        cases hf with
        | head => exact Nat.lt_succ_self _
        | tail _ h => exact Nat.lt_succ_of_lt (v.frames f h))
    exact ⟨tree, retag x id st (x.frame + 1), start, ok, rfl, rfl,
      valid, stack, Nat.lt_succ_self _, keep, tagged⟩

  exitCall m x y vx vy id size found active := by
    let ⟨root, old⟩ := vy.trees id size found
    let ⟨a, ha, _, _⟩ := found
    have top : ⟨x.frame, [(id, x.next)]⟩ ∈ y.tree.frames := by
      rw [active.stack]
      exact .head _
    have ne : x.next ≠ root := by
      intro eq
      apply old.2 _ top
      rw [eq]
      exact .head _
    have lookup : miriFindFrame? x.frame y.tree.frames =
        some ⟨x.frame, [(id, x.next)]⟩ := by
      simp only [active.stack, miriFindFrame?, List.foldl_cons, Nat.beq_refl,
        ite_true, lookup_skips_older vx.frames]
    let ⟨st, ok, tracked, removed, same⟩ :=
      SharedRelease.exit_one e m old.1 (free_of_absent old.2)
        active.tagged ne ha lookup
    have stack : st.frames = x.tree.frames := by
      simp only [removed, miriEndCall, active.stack, List.foldl_cons,
        Nat.beq_refl, ite_true, end_keeps_older vx.frames, List.nil_append]
    refine ⟨{ y with tree := st }, ok, rfl, rfl,
      valid_access vy found old tracked same ?_,
      ⟨stack, Nat.le_of_lt active.frames, active.keep⟩, fun _ _ h => h⟩
    rw [stack, active.stack]
    exact fun _ h => .tail _ h

-- All premises come from the interpreter's concrete shared accesses.
theorem shared : SharedHeap.Rules :=
  let step := SharedSegment.segment SharedNodes.eventLaw
  let range := SharedRange.ranged step
  rules range (SharedBorrow.borrow SharedNodes.insertLaw SharedRange.split range)
    (SharedRelease.release step)

end SharedRules

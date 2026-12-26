-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedTree
import Init.Data.List.Lemmas
import Anneal.MirWp.TbFraming

namespace SharedRelease
open SharedTree Trusted.MirSemantics

-- A lookup keeps the last matching tree. Replacing all matches therefore
-- maps any successful lookup to the replacement, even with duplicate IDs.
private theorem find_replaced {id : Nat} {trees : List MiriAllocTree}
    {old : MiriAllocTree} (found : miriFindAllocTree? id trees = some old)
    (a : MiriAllocTree) (aid : a.allocId = id) :
    miriFindAllocTree? id (miriReplaceAllocTree a trees) = some a := by
  subst id
  unfold miriFindAllocTree? at found
  unfold miriFindAllocTree? miriReplaceAllocTree
  rw [List.foldl_map]
  refine Eq.trans ?_ (congrArg (Option.map (fun _ => a)) found)
  apply List.foldl_hom (Option.map (fun _ => a)) (init := none)
  intro acc x
  cases hx : Nat.beq x.allocId a.allocId with
  | true => simp only [ite_true, Nat.beq_refl, Option.map_some]
  | false => simp only [Bool.false_eq_true, ite_false, hx]

-- The release loop appends to a prefix. Induct on the unprocessed suffix
-- so the tiling starts at the next segment's offset.
private theorem fold_segments {root size pos : Nat} {known : Tags}
    {segs acc : List MiriSegment}
    {f : List MiriSegment × Option MiriTbError → MiriSegment →
      List MiriSegment × Option MiriTbError}
    {result : List MiriSegment × Option MiriTbError}
    (folded : segs.foldl f (acc, none) = result)
    (tiles : Tiled size pos segs)
    (entries : ∀ s, s ∈ segs → Entries root known s.entries)
    (process : ∀ (s : MiriSegment), Entries root known s.entries → ∀ pre,
      ∃ next, f (pre, none) s = (pre ++ [next], none) ∧
        next.offset = s.offset ∧ next.size = s.size ∧
        Entries root known next.entries) :
    ∃ next, result = (acc ++ next, none) ∧ Tiled size pos next ∧
      ∀ s, s ∈ next → Entries root known s.entries := by
  subst result
  induction segs generalizing pos acc with
  | nil => exact ⟨[], by rw [List.append_nil]; rfl, tiles, entries⟩
  | cons s rest ih =>
    let ⟨s', hs, offset, sizeEq, entries'⟩ :=
      process s (entries s (.head _)) acc
    rw [List.foldl_cons, hs]
    let ⟨tail, ht, tiled, restEntries⟩ :=
      ih (acc := acc ++ [s']) tiles.2.2 (fun x hx => entries x (.tail s hx))
    refine ⟨s' :: tail, ?_, ?_, ?_⟩
    · rw [ht, List.append_cons acc s' tail]
    · unfold Tiled
      rw [offset, sizeEq]
      exact ⟨tiles.1, tiles.2.1, tiled⟩
    · intro x hx
      cases hx with
      | head => exact entries'
      | tail _ h => exact restEntries x h

private theorem beq_false {i j : Nat} (ne : i ≠ j) : Nat.beq j i = false :=
  Bool.eq_false_iff.mpr fun eq => ne (Nat.eq_of_beq_eq_true eq).symm

/-- Releasing a shared non-root tag reads only previously accessed segments.
The root stays unprotected throughout the release. -/
theorem release (step : SegmentLaw) : ReleaseLaw := by
  intro id root size known st tracked free tag ht ne
  let ⟨a, found, _, good⟩ := tracked
  let ⟨_, hnode⟩ := good.nodes.complete tag ht
  rw [miriReleaseOneProtector, found]
  dsimp only
  rw [hnode]
  dsimp only
  cases folded : a.segments.foldl _
      (([], none) : List MiriSegment × Option MiriTbError) with
  | mk out err =>
    refine (fold_segments folded good.tiles good.entries ?_).elim ?_
    · intro s entries pre
      let ⟨e, lookup, perm⟩ := entries tag ht
      have frozen : e.loc.perm = .frozen :=
        perm.elim (fun eq => eq) (fun hp => False.elim (ne hp.1))
      dsimp only
      rw [lookup]
      dsimp only
      rw [frozen]
      dsimp only [miriAssociatedAccess]
      cases e.loc.accessed with
      | false => exact ⟨s, rfl, rfl, rfl, entries⟩
      | true =>
        let ⟨next, read, kept⟩ := step root known a.tree good.nodes tag ht
          _ free .skipChildrenOfAccessed s entries
        rw [read]
        exact ⟨next, rfl, kept⟩
    · intro next hnext
      rw [hnext.1]
      let a' : MiriAllocTree := ⟨id, a.tree, next⟩
      refine ⟨⟨st.frames, miriReplaceAllocTree a' st.allocTrees⟩, rfl,
        ⟨a', find_replaced found a' rfl, rfl,
          good.origin, good.nodes, hnext.2.1, hnext.2.2⟩, rfl, ?_⟩
      intro j hj
      exact Anneal.MirWp.miriFindAllocTree?_miriReplaceAllocTree_ne j a'
        st.allocTrees (beq_false hj)

theorem free_nil {id root : Nat} {st : MiriTbState} (empty : st.frames = []) :
    Free id root st := by
  unfold Free
  rw [empty]
  rfl

/-- The frame stack can already contain calls if none owns a protector. -/
theorem free_empty {id root : Nat} {st : MiriTbState}
    (empty : ∀ f, f ∈ st.frames → f.protectedTags = []) :
    Free id root st := by
  unfold Free miriProtectedTagsOnAlloc
  revert empty
  induction st.frames with
  | nil => exact fun _ => rfl
  | cons f frames ih =>
    intro empty
    rw [List.foldl_cons, empty f (.head _)]
    exact ih (fun g hg => empty g (.tail f hg))

-- The general List.foldl_append proof uses quotient soundness. Registration
-- appends just one pair, so induction on the existing pairs suffices.
private theorem foldl_snoc {α β : Type} {f : α → β → α} {acc : α}
    {xs : List β} {x : β} :
    (xs ++ [x]).foldl f acc = f (xs.foldl f acc) x := by
  induction xs generalizing acc with
  | nil => rfl
  | cons y ys ih => exact ih (acc := f acc y)

/-- Registering the receiver's protector leaves the backing allocation's
root free, even if the same tag number occurs on both allocations. -/
theorem free_register_ne {id root other : Nat} {st : MiriTbState}
    (free : Free id root st) (ne : id ≠ other) (fid : Option Nat) (tag : Nat) :
    Free id root (miriRegisterProtectorOpt st fid other tag) := by
  cases fid with
  | none => exact free
  | some fid =>
    unfold Free at free
    unfold Free
    refine Eq.trans (congrArg (miriNatListMem root) ?_) free
    unfold miriProtectedTagsOnAlloc
    dsimp only [miriRegisterProtectorOpt]
    rw [List.foldl_map]
    apply List.foldl_hom (fun xs => xs)
    intro acc f
    cases Nat.beq f.frameId fid with
    | false => rfl
    | true =>
      simp only [ite_true, foldl_snoc]
      rw [beq_false ne]
      rfl

theorem exit_empty (mem : MemoryState) {st : MiriTbState} {fid : Nat}
    (frame : miriFindFrame? fid st.frames = some ⟨fid, []⟩) :
    miriExitCallFrame mem st fid = .ok (miriEndCall st fid) := by
  rw [miriExitCallFrame, frame]
  rfl

/-- A frame with one shared protector releases its tag before the frame
is removed. The interpreter skips the release for a dead allocation. -/
theorem exit_one (law : ReleaseLaw) (mem : MemoryState)
    {id root size tag fid : Nat} {known : Tags} {st : MiriTbState}
    {a : Allocation} (tracked : Tracks id root size known st)
    (free : Free id root st) (ht : known tag) (ne : tag ≠ root)
    (found : miriFindAllocation id mem.allocations = some a)
    (frame : miriFindFrame? fid st.frames = some ⟨fid, [(id, tag)]⟩) :
    ∃ next, miriExitCallFrame mem st fid = .ok next ∧
      Tracks id root size known next ∧
      next.frames = (miriEndCall st fid).frames ∧ Same id st next := by
  rw [miriExitCallFrame, frame]
  dsimp only [miriReleaseTagListForward, List.foldl_cons, List.foldl_nil]
  rw [found]
  dsimp only
  cases a.live with
  | false => exact ⟨miriEndCall st fid, rfl, tracked, rfl, fun _ _ => rfl⟩
  | true =>
    let ⟨next, ok, tracks, frames, same⟩ :=
      law id root size known st tracked free tag ht ne
    rw [ok]
    refine ⟨miriEndCall next fid, rfl, tracks, ?_, same⟩
    dsimp only [miriEndCall]
    rw [frames]

end SharedRelease

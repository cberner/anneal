-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbBorrowRanges

@[expose] public section

/-!
A read of one known byte range. Segments on either side need not
form a particular partition and are preserved byte-for-byte.
-/

namespace Anneal.MirWp.SharedBorrow

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

private abbrev ReadAcc := List MiriSegment × Nat × Option MiriTbError

-- Name the existing read fold so its accumulator can be generalized.
private abbrev visit (tree : List MiriTopoNode) (prot : List Nat)
    (aid tag off size : Nat) (acc : ReadAcc) (seg : MiriSegment) : ReadAcc :=
  match acc.2.2 with
  | some err => (acc.1 ++ [seg], acc.2.1, some err)
  | none =>
    if miriSegmentOverlaps off size seg then
      if !Nat.beq seg.offset (off + acc.2.1) then
        (acc.1 ++ [seg], acc.2.1, some (.uncoveredRange aid))
      else match miriPerformSegmentAccess tree prot tag .read .visitChildrenOfAccessed seg with
        | .ok seg' => (acc.1 ++ [seg'], acc.2.1 + seg.size, none)
        | .err partialSeg err => (acc.1 ++ [partialSeg], acc.2.1, some err)
    else (acc.1 ++ [seg], acc.2.1, none)

private theorem skip {off size : Nat} {xs : List MiriSegment}
    (h : Each (misses off size) xs) (tree : List MiriTopoNode) (prot : List Nat)
    (aid tag : Nat) (ys : List MiriSegment) (count : Nat) :
    xs.foldl (visit tree prot aid tag off size) (ys, count, none) = (ys ++ xs, count, none) := by
  induction h generalizing ys with
  | nil => rw [List.append_nil]; rfl
  | cons hx _ ih =>
    rw [List.foldl]
    have advance : ∀ s, misses off size s →
        visit tree prot aid tag off size (ys, count, none) s = (ys ++ [s], count, none) := by
      intro s miss
      dsimp only [visit]
      exact ifFalse (disjoint miss)
    rw [advance _ hx, ih, List.append_assoc]
    rfl

private theorem scan {off size : Nat} {preSegs postSegs : List MiriSegment}
    {tree : List MiriTopoNode} {prot : List Nat} {tag : Nat} {es es' : List MiriTagEntry}
    (pre : Each (misses off size) preSegs) (post : Each (misses off size) postSegs)
    (pos : 0 < size) (aid : Nat)
    (read : miriPerformSegmentAccess tree prot tag .read .visitChildrenOfAccessed
      ⟨off, size, es⟩ = .ok ⟨off, size, es'⟩) :
    (preSegs ++ ⟨off, size, es⟩ :: postSegs).foldl (visit tree prot aid tag off size) ([], 0, none) =
      (preSegs ++ ⟨off, size, es'⟩ :: postSegs, size, none) := by
  have step : visit tree prot aid tag off size (preSegs, 0, none) ⟨off, size, es⟩ =
      (preSegs ++ [⟨off, size, es'⟩], size, none) := by
    dsimp only [visit]
    rw [ifTrue (overlaps pos off es),
      ifFalse (show (!Nat.beq off (off + 0)) = false from by rw [Nat.add_zero, nat_beq_refl]; rfl), read]
    dsimp only
    rw [Nat.zero_add]
  rw [fold_append, skip pre, List.nil_append, List.foldl, step, skip post, List.append_assoc]
  rfl

abbrev replace (st : MiriTbState) (aid : AllocId) (tree : List MiriTopoNode)
    (segs : List MiriSegment) : MiriTbState :=
  ⟨st.frames, miriReplaceAllocTree ⟨aid, tree, segs⟩ st.allocTrees⟩

private abbrev finishRead (st : MiriTbState) (aid size : Nat) (tree : List MiriTopoNode)
    (acc : ReadAcc) : MiriTbResult MiriTbState :=
  let st' := replace st aid tree acc.1
  match acc.2.2 with
  | some err => .err st' err
  | none => if Nat.beq acc.2.1 size then .ok st' else .err st' (.uncoveredRange aid)

theorem range_read {st : MiriTbState} {aid tag off size : Nat}
    {tree : List MiriTopoNode} {segs preSegs postSegs : List MiriSegment}
    {es es' : List MiriTagEntry} {node : MiriTopoNode} (pos : 0 < size)
    (found : miriFindAllocTree? aid st.allocTrees = some ⟨aid, tree, segs⟩)
    (key : miriFindTopoNode? tag tree = some node)
    (split : miriSplitSegmentsAt off size segs = preSegs ++ ⟨off, size, es⟩ :: postSegs)
    (pre : Each (misses off size) preSegs) (post : Each (misses off size) postSegs)
    (read : miriPerformSegmentAccess tree (miriProtectedTagsOnAlloc aid st.frames) tag
        .read .visitChildrenOfAccessed ⟨off, size, es⟩ = .ok ⟨off, size, es'⟩) :
    miriPerformRangedAccess st aid tag off size .read .visitChildrenOfAccessed =
      .ok (replace st aid tree (preSegs ++ ⟨off, size, es'⟩ :: postSegs)) := by
  unfold miriPerformRangedAccess
  rw [found]
  dsimp only
  rw [key]
  dsimp only
  rw [split]
  have done := scan pre post pos aid read
  change finishRead st aid size tree ((preSegs ++ ⟨off, size, es⟩ :: postSegs).foldl
    (visit tree (miriProtectedTagsOnAlloc aid st.frames) aid tag off size) ([], 0, none)) = _
  rw [done]
  dsimp only [finishRead]
  rw [nat_beq_refl]
  rfl

abbrev protector (aid c : Nat) : List MiriFrameProtectors := [⟨1, [(aid, c)]⟩]

theorem protected_tag (aid c : Nat) :
    miriProtectedTagsOnAlloc aid (protector aid c) = [c] := by
  dsimp only [miriProtectedTagsOnAlloc, protector, List.foldl]
  rw [nat_beq_refl]
  rfl

end Anneal.MirWp.SharedBorrow

/-!
Retag an initial shared, frozen reference at function entry. Only
the borrowed range becomes accessed by the child. Neither its start
nor its end needs to coincide with an allocation boundary.
-/

namespace Anneal.MirWp.SharedBorrow

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

abbrev entered (trees : List MiriAllocTree) : MiriTbState := ⟨[⟨1, []⟩], trees⟩
abbrev active (trees : List MiriAllocTree) (aid c : Nat) : MiriTbState :=
  ⟨protector aid c, trees⟩
abbrev inside (off size : Nat) : MiriPreparedSpan := ⟨off, size, .frozen, ⟨.frozen, true, .read⟩⟩
abbrev outside : MiriLocState := ⟨.frozen, false, .read⟩

abbrev rootPieces (r off size total : Nat) : List MiriSegment :=
  part 0 off [unique r] ++ ⟨off, size, [unique r]⟩ :: part (off + size) total [unique r]

abbrev sharedPieces (r c off size total : Nat) : List MiriSegment :=
  part 0 off (frozen r c false .read) ++ ⟨off, size, frozen r c true .read⟩ ::
    part (off + size) total (frozen r c false .read)

structure Shared (st : MiriTbState) (aid r c off size total : Nat) : Prop where
  frames : st.frames = protector aid c
  tree : miriFindAllocTree? aid st.allocTrees =
    some ⟨aid, topology r c, sharedPieces r c off size total⟩
  distinct : Tags r c

private theorem not_zero {n : Nat} (h : 0 < n) : Nat.beq n 0 = false := by
  cases e : Nat.beq n 0 with
  | false => rfl
  | true => exact False.elim (Nat.ne_of_lt h (Nat.eq_of_beq_eq_true e).symm)

private theorem split_root {off size total : Nat} (pos : 0 < size)
    (bound : off + size ≤ total) (r : Nat) :
    miriSplitSegmentsAt off size [⟨0, total, [unique r]⟩] = rootPieces r off size total := by
  have right : off + size ≤ 0 + total := by rw [Nat.zero_add]; exact bound
  have h := split_window (xs := []) (ys := []) .nil .nil (Nat.zero_le off) pos right [unique r]
  rw [Nat.zero_add, List.append_nil] at h
  exact h

private theorem parent_read {trees : List MiriAllocTree} {aid r c off size total : Nat}
    (pos : 0 < size) (bound : off + size ≤ total)
    (found : miriFindAllocTree? aid trees = some (initialTree aid r total)) (isShared : Bool) :
    miriRunInsideParentAccesses (active trees aid c) aid r isShared [inside off size] =
      .ok (replace (active trees aid c) aid (rootTopology r) (rootPieces r off size total)) := by
  have totalPos : 0 < total := Nat.lt_of_lt_of_le pos (Nat.le_trans (Nat.le_add_left _ _) bound)
  unfold initialTree at found
  rw [ifFalse (not_zero totalPos)] at found
  have h := range_read (st := active trees aid c) pos found (root_found r)
    (split_root pos bound r) (left_part 0 off size _) (right_part total off size _) (by
      change miriPerformSegmentAccess _ (miriProtectedTagsOnAlloc aid (protector aid c))
        _ _ _ _ = .ok (MiriSegment.mk off size [unique r])
      rw [protected_tag]
      exact root_read r c off size)
  dsimp only [miriRunInsideParentAccesses, inside]
  rw [not_zero pos]
  change (match miriPerformRangedAccess (active trees aid c) aid r off size .read
          .visitChildrenOfAccessed with
    | .err st err => MiriTbResult.err st err
    | .ok st => .ok st) = _
  rw [h]

private abbrev addChild (r c off size : Nat) (seg : MiriSegment) : MiriSegment :=
  let w := miriWeakenSegmentAncestors [r] .read seg
  let loc := miriSelectChildLocForSeg seg outside [inside off size]
  ⟨w.offset, w.size, w.entries ++ [⟨c, loc⟩]⟩

private theorem add_one (r c off size lo n : Nat) :
    addChild r c off size ⟨lo, n, [unique r]⟩ =
      ⟨lo, n, frozen r c (miriSegmentOverlaps off size ⟨lo, n, [unique r]⟩) .read⟩ := by
  have weak : miriWeakenSegmentAncestors [r] .read ⟨lo, n, [unique r]⟩ =
      ⟨lo, n, [unique r]⟩ := by
    dsimp only [miriWeakenSegmentAncestors, miriNatListMem, List.foldl, List.map, unique]
    simp only [nat_beq_refl]
    rfl
  unfold addChild
  rw [weak]
  dsimp only [miriSelectChildLocForSeg, inside]
  cases miriSegmentOverlaps off size ⟨lo, n, [unique r]⟩ <;> rfl

private theorem add_part {r c off size lo hi : Nat}
    (h : Each (misses off size) (part lo hi [unique r])) :
    (part lo hi [unique r]).map (addChild r c off size) =
      part lo hi (frozen r c false .read) := by
  unfold part at h
  unfold part
  cases test : Nat.blt lo hi with
  | false => rfl
  | true =>
    rw [test] at h
    change Each _ [MiriSegment.mk lo (hi - lo) [unique r]] at h
    cases h with
    | cons miss _ =>
      change [addChild r c off size ⟨lo, hi - lo, [unique r]⟩] = _
      rw [add_one, disjoint miss]
      rfl

private theorem add_all {size : Nat} (pos : 0 < size) (r c off total : Nat) :
    (rootPieces r off size total).map (addChild r c off size) =
      sharedPieces r c off size total := by
  unfold rootPieces sharedPieces
  rw [map_append, add_part (left_part _ _ _ _), List.map, add_one, overlaps pos,
    add_part (right_part _ _ _ _)]

private theorem insert (r c : Nat) :
    miriInsertChildTopo (rootTopology r) r c = topology r c := by
  dsimp only [miriInsertChildTopo, rootTopology, List.map]
  rw [nat_beq_refl]
  rfl

private theorem absent {r c : Nat} (h : Tags r c) :
    miriFindTopoNode? c (rootTopology r) = none := by
  dsimp only [miriFindTopoNode?, rootTopology, List.foldl]
  rw [h.rc]
  rfl

private abbrev childState (trees : List MiriAllocTree) (aid r c off size total : Nat) :=
  replace (replace (active trees aid c) aid (rootTopology r) (rootPieces r off size total))
    aid (topology r c) (sharedPieces r c off size total)

private theorem prepared {m : MemoryState} {a : Allocation} {trees : List MiriAllocTree}
    {aid r c off size : Nat} (h : Tags r c) (pos : 0 < size)
    (bound : off + size ≤ a.bytes.length)
    (find : findAllocation aid m.allocations = some a) (live : a.live = true)
    (found : miriFindAllocTree? aid trees = some (initialTree aid r a.bytes.length)) :
    miriReborrowPrepared m (entered trees) (some 1) aid c r [inside off size] outside size =
      .ok (childState trees aid r c off size a.bytes.length) := by
  have first := allocation find
  have second := find_replace found
    (MiriAllocTree.mk aid (rootTopology r) (rootPieces r off size a.bytes.length)) rfl
  have same : miriSplitSegmentsAll [inside off size] (rootPieces r off size a.bytes.length) =
      rootPieces r off size a.bytes.length :=
    split_same (left_part _ _ _ _) (right_part _ _ _ _) pos _
  unfold miriReborrowPrepared
  rw [show miriCheckFrameOpt (some 1) (entered trees).frames = .ok () from rfl]
  dsimp only [miriIsAllocLiveIn]
  rw [first]
  dsimp only
  rw [live, found]
  dsimp only [initialTree]
  rw [absent h, root_found]
  dsimp only
  rw [show miriRegisterProtectorOpt (entered trees) (some 1) aid c =
    active trees aid c from rfl, parent_read (c := c) pos bound found]
  dsimp only [replace]
  rw [second]
  dsimp only
  rw [root_path, insert, ifFalse (not_zero pos), same]
  exact congrArg (fun segs => MiriTbResult.ok (replace
    (replace (active trees aid c) aid (rootTopology r) (rootPieces r off size a.bytes.length))
      aid (topology r c) segs)) (add_all pos r c off a.bytes.length)

theorem reborrow {m : MemoryState} {a : Allocation} {trees : List MiriAllocTree}
    {aid r c off size : Nat} (older : r < c) (pos : 0 < size)
    (bound : off + size ≤ a.bytes.length)
    (find : findAllocation aid m.allocations = some a) (live : a.live = true)
    (found : miriFindAllocTree? aid trees = some (initialTree aid r a.bytes.length)) :
    ∃ st, miriReborrowTagRanged m (entered trees) (some 1) aid c r .shared false
      .fnEntry true { isFreeze := true } off size = .ok (st, c) ∧ Shared st aid r c off size a.bytes.length := by
  have h := tags older
  refine ⟨childState trees aid r c off size a.bytes.length, ?_, rfl, ?_, h⟩
  · have facts : miriNormalizeFreezeSpans size { isFreeze := true } = some [⟨0, size, true⟩] := by
      unfold miriNormalizeFreezeSpans
      rw [ifFalse (not_zero pos)]
      rfl
    unfold miriReborrowTagRanged
    rw [facts]
    dsimp only
    change (match miriReborrowPrepared m (entered trees) (some 1) aid c r
      (if Nat.beq size 0 then [] else [inside off size]) outside size with
      | .ok st => MiriTbResult.ok (st, c) | .err st err => .err (st, c) err) = _
    rw [ifFalse (not_zero pos), prepared h pos bound find live found]
  · exact find_replace (find_replace found
      (MiriAllocTree.mk aid (rootTopology r) (rootPieces r off size a.bytes.length)) rfl)
      _ rfl

end Anneal.MirWp.SharedBorrow

/-!
Reading a subfield leaves all segments eligible for releasing the shared
borrow. This covers the parent bytes before and after the borrowed object,
the bytes of the object outside the field, and the bytes just read.
-/

namespace Anneal.MirWp.SharedBorrow

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

abbrev releasable (r c : Nat) (s : MiriSegment) : Prop :=
  ∃ seen sifa, s.entries = frozen r c seen sifa

structure Protected (st : MiriTbState) (aid r c : Nat) : Prop where
  frames : st.frames = protector aid c
  tree : ∃ segs, miriFindAllocTree? aid st.allocTrees = some ⟨aid, topology r c, segs⟩ ∧
    Each (releasable r c) segs
  distinct : Tags r c

private theorem release_part {lo hi r c : Nat} {seen : Bool} {sifa : MiriSifa} :
    Each (releasable r c) (part lo hi (frozen r c seen sifa)) :=
  each_part (fun _ => ⟨seen, sifa, rfl⟩)

theorem read_field {st : MiriTbState} {aid r c off size total start width : Nat}
    (h : Shared st aid r c off size total)
    (left : off ≤ start) (pos : 0 < width) (right : start + width ≤ off + size) :
    ∃ st', miriPerformRangedAccess st aid c start width .read .visitChildrenOfAccessed = .ok st' ∧
      Protected st' aid r c := by
  let outer := frozen r c false .read
  let inner := frozen r c true .read
  have pre : Each (misses start width) (part 0 off outer) := by
    apply each_part
    intro bound
    apply Or.inl
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_of_lt bound))) left
  have post : Each (misses start width) (part (off + size) total outer) :=
    each_part (fun _ => .inr right)
  have split := split_window pre post left pos right inner
  have read : miriPerformSegmentAccess (topology r c) (miriProtectedTagsOnAlloc aid st.frames)
      c .read .visitChildrenOfAccessed ⟨start, width, inner⟩ =
      .ok ⟨start, width, frozen r c true .none⟩ := by
    rw [h.frames, protected_tag]
    exact child_read h.distinct _ _ _ _
  have done := range_read pos h.tree (child_found r c) split
    (pre.append (left_part _ _ _ _)) ((right_part _ _ _ _).append post) read
  refine ⟨_, done, h.frames, ⟨_, find_replace h.tree _ rfl, ?_⟩, h.distinct⟩
  exact (release_part.append release_part).append
    (.cons ⟨true, .none, rfl⟩ (release_part.append release_part))

private abbrev ReleaseAcc := List MiriSegment × Option MiriTbError

-- Name the existing protector fold to induct on its remaining segments.
private abbrev release (r c : Nat) (acc : ReleaseAcc) (seg : MiriSegment) : ReleaseAcc :=
  match acc.2 with
  | some err => (acc.1 ++ [seg], some err)
  | none =>
    match miriFindTagEntry? c seg.entries with
    | none => (acc.1 ++ [seg], some (.missingTag c))
    | some e =>
      match miriAssociatedAccess e.loc.perm with
      | none => (acc.1 ++ [seg], none)
      | some kind =>
        if e.loc.accessed then
          match miriPerformSegmentAccess (topology r c) [c] c kind .skipChildrenOfAccessed seg with
          | .ok seg' => (acc.1 ++ [seg'], none)
          | .err partialSeg err => (acc.1 ++ [partialSeg], some err)
        else (acc.1 ++ [seg], none)

private theorem release_one {r c : Nat} (h : Tags r c) (s : MiriSegment)
    (hs : releasable r c s) (acc : List MiriSegment) :
    ∃ ys, release r c (acc, none) s = (ys, none) := by
  cases s with
  | mk off width es =>
    let ⟨seen, sifa, eq⟩ := hs
    change es = _ at eq
    subst es
    dsimp only [release]
    rw [child_entry]
    cases seen with
    | false => exact ⟨_, rfl⟩
    | true =>
      change ∃ ys, (match miriPerformSegmentAccess (topology r c) [c] c .read
          .skipChildrenOfAccessed ⟨off, width, frozen r c true sifa⟩ with
        | .ok t => (acc ++ [t], none)
        | .err t err => (acc ++ [t], some err)) = (ys, none)
      rw [child_read h]
      exact ⟨_, rfl⟩

private theorem release_all {r c : Nat} {segs : List MiriSegment}
    (h : Tags r c) (hs : Each (releasable r c) segs) (acc : List MiriSegment) :
    ∃ ys, segs.foldl (release r c) (acc, none) = (ys, none) := by
  induction hs generalizing acc with
  | nil => exact ⟨_, rfl⟩
  | cons hx _ ih =>
    let ⟨ys, done⟩ := release_one h _ hx acc
    rw [List.foldl, done]
    exact ih ys

private abbrev finishRelease (st : MiriTbState) (aid r c : Nat) (acc : ReleaseAcc) :
    MiriTbResult MiriTbState :=
  let st' := replace st aid (topology r c) acc.1
  match acc.2 with | none => .ok st' | some err => .err st' err

private theorem release_ok {st : MiriTbState} {aid r c : Nat} (h : Protected st aid r c) :
    ∃ st', miriReleaseOneProtector st aid c = .ok st' := by
  let ⟨segs, found, all⟩ := h.tree
  let ⟨ys, done⟩ := release_all h.distinct all []
  unfold miriReleaseOneProtector
  rw [found]
  dsimp only
  rw [child_found]
  dsimp only
  rw [h.frames, protected_tag]
  change ∃ st', finishRelease (active st.allocTrees aid c) aid r c
    (segs.foldl (release r c) ([], none)) = .ok st'
  rw [done]
  exact ⟨_, rfl⟩

theorem exit {m : MemoryState} {a : Allocation} {st : MiriTbState} {aid r c : Nat}
    (h : Protected st aid r c) (find : findAllocation aid m.allocations = some a)
    (live : a.live = true) : ∃ st', miriExitCallFrame m st 1 = .ok st' := by
  let ⟨s, releaseOk⟩ := release_ok h
  have frame : miriFindFrame? 1 st.frames = some ⟨1, [(aid, c)]⟩ := by rw [h.frames]; rfl
  have done : miriReleaseTagListForward m st [(aid, c)] = .ok s := by
    dsimp only [miriReleaseTagListForward, List.foldl]
    rw [allocation find]
    dsimp only
    rw [ifTrue live]
    exact releaseOk
  unfold miriExitCallFrame
  rw [frame]
  dsimp only
  rw [done]
  exact ⟨_, rfl⟩

end Anneal.MirWp.SharedBorrow

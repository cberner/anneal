-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedTree
import Anneal.MirWp.TbFraming

namespace SharedBorrow
open SharedTree Trusted.MirSemantics

private theorem beq_false {x y : Nat} (h : x ≠ y) : Nat.beq x y = false := by
  cases eq : Nat.beq x y with
  | false => rfl
  | true => exact False.elim (h (Nat.eq_of_beq_eq_true eq))

private theorem fold_push {α β : Type} (f : β → α → β) (acc : β)
    (xs : List α) (x : α) :
    (xs ++ [x]).foldl f acc = f (xs.foldl f acc) x := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a _ ih => exact ih (f acc a)

-- The allocation and tag lookups both keep the last matching entry.
-- A key-preserving map lets us update that entry without assuming uniqueness.
private theorem lookup_map {α : Type} (key : α → Nat) (f : α → α)
    (stable : ∀ a, key (f a) = key a) (k : Nat) (xs : List α)
    (acc : Option α) :
    let step := fun (prev : Option α) a =>
      if Nat.beq (key a) k then some a else prev
    (xs.map f).foldl step (acc.map f) = (xs.foldl step acc).map f := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.map, List.foldl]
    rw [stable]
    cases Nat.beq (key x) k with
    | true => exact ih (some x)
    | false => exact ih acc

private theorem find_replaced {id : Nat} {trees : List MiriAllocTree}
    {old new : MiriAllocTree} (found : miriFindAllocTree? id trees = some old)
    (oldId : old.allocId = id) (newId : new.allocId = id) :
    miriFindAllocTree? id (miriReplaceAllocTree new trees) = some new := by
  let replace := fun (a : MiriAllocTree) =>
    if Nat.beq a.allocId new.allocId then new else a
  have stable (a : MiriAllocTree) : (replace a).allocId = a.allocId := by
    unfold replace
    cases h : Nat.beq a.allocId new.allocId with
    | true => exact (Nat.eq_of_beq_eq_true h).symm
    | false => rfl
  have mapped := lookup_map MiriAllocTree.allocId replace stable id trees none
  refine mapped.trans ?_
  change (miriFindAllocTree? id trees).map replace = some new
  rw [found]
  change some (replace old) = some new
  unfold replace
  rw [oldId, newId, Nat.beq_refl]
  rfl

private theorem map_entries {root : Nat} {known : Tags}
    {xs : List MiriTagEntry} (entries : Entries root known xs)
    (f : MiriTagEntry → MiriTagEntry)
    (kept : ∀ e, (f e).tag = e.tag ∧ (f e).loc.perm = e.loc.perm) :
    Entries root known (xs.map f) := by
  intro t ht
  let ⟨e, found, perm⟩ := entries t ht
  refine ⟨f e, ?_, ?_⟩
  · exact (lookup_map MiriTagEntry.tag f (fun a => (kept a).1) t xs none).trans
      (congrArg (Option.map f) found)
  · rw [(kept e).2]
    exact perm

private theorem insert_entries {root fresh : Nat} {known : Tags}
    {xs : List MiriTagEntry} (entries : Entries root known xs)
    {loc : MiriLocState} (unused : ¬ known fresh)
    (frozen : loc.perm = .frozen) :
    Entries root (add known fresh) (xs ++ [⟨fresh, loc⟩]) := by
  intro t ht
  have find :
      miriFindTagEntry? t (xs ++ [⟨fresh, loc⟩]) =
        if Nat.beq fresh t then some ⟨fresh, loc⟩ else miriFindTagEntry? t xs :=
    fold_push (fun acc (e : MiriTagEntry) =>
      if Nat.beq e.tag t then some e else acc) none xs ⟨fresh, loc⟩
  cases ht with
  | inl knownTag =>
    let ⟨e, found, perm⟩ := entries t knownTag
    have neq : fresh ≠ t := fun h => unused (h.symm ▸ knownTag)
    rw [beq_false neq] at find
    exact ⟨e, find.trans found, perm⟩
  | inr eq =>
    subst t
    rw [Nat.beq_refl] at find
    exact ⟨⟨fresh, loc⟩, find, .inl frozen⟩

private theorem mem_push (root : Nat) (xs : List Nat) (x : Nat) :
    miriNatListMem root (xs ++ [x]) =
      (miriNatListMem root xs || Nat.beq root x) :=
  fold_push (fun seen y => seen || Nat.beq root y) false xs x

private def collect (id : Nat) (tags : List Nat) (p : Nat × Nat) : List Nat :=
  if Nat.beq p.1 id then tags ++ [p.2] else tags

private theorem collect_eq (id root : Nat) (pairs : List (Nat × Nat))
    (xs ys : List Nat) (eq : miriNatListMem root xs = miriNatListMem root ys) :
    miriNatListMem root (pairs.foldl (collect id) xs) =
      miriNatListMem root (pairs.foldl (collect id) ys) := by
  induction pairs generalizing xs ys with
  | nil => exact eq
  | cons p ps ih =>
    apply ih
    unfold collect
    cases Nat.beq p.1 id with
    | false => exact eq
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl, mem_push, mem_push, eq]

-- Registration can extend several frame lists. It cannot change membership
-- of the root, even when the protected tag lists already contain duplicates.
private theorem register_free {id root fresh : Nat} {st : MiriTbState}
    (free : Free id root st) (ne : root ≠ fresh) (frame : Option Nat) :
    Free id root (miriRegisterProtectorOpt st frame id fresh) := by
  cases frame with
  | none => exact free
  | some fid =>
    let register := fun (f : MiriFrameProtectors) =>
      if Nat.beq f.frameId fid then
        { f with protectedTags := f.protectedTags ++ [(id, fresh)] }
      else f
    let step := fun tags (f : MiriFrameProtectors) =>
      f.protectedTags.foldl (collect id) tags
    have frames (fs : List MiriFrameProtectors) (xs ys : List Nat)
        (eq : miriNatListMem root xs = miriNatListMem root ys) :
        miriNatListMem root ((fs.map register).foldl step xs) =
          miriNatListMem root (fs.foldl step ys) := by
      induction fs generalizing xs ys with
      | nil => exact eq
      | cons f fs ih =>
        apply ih
        have same := collect_eq id root f.protectedTags xs ys eq
        unfold step register
        cases Nat.beq f.frameId fid with
        | false => exact same
        | true =>
          rw [ite_eq_left rfl, fold_push]
          unfold collect
          dsimp only
          rw [Nat.beq_refl, ite_eq_left rfl, mem_push, beq_false ne,
            Bool.or_false]
          exact same
    exact (frames st.frames [] [] rfl).trans free

-- With the default type facts, both locations are frozen. Only the
-- nonempty range needs an accessed location and a read through the parent.
private def inside (off : Nat) : Nat → List MiriPreparedSpan
  | 0 => []
  | n + 1 => [⟨off, n + 1, .frozen, ⟨.frozen, true, .read⟩⟩]

private def outside : MiriLocState := ⟨.frozen, false, .read⟩

private theorem shared_prepare {mem : MemoryState} {st : MiriTbState}
    {frame : Option Nat} {id fresh t off len : Nat} {mode : MiriRetagMode}
    {implicitWrites : Bool}
    (prot : miriModeMatchesProt mode (miriIsProtectedOpt frame) = true)
    (retag : miriShouldRetag .shared false mode {} = true) :
    miriReborrowTagRanged mem st frame id fresh t .shared false mode
        implicitWrites {} off len =
      match miriReborrowPrepared mem st frame id fresh t (inside off len)
          outside len with
      | .ok next => .ok (next, fresh)
      | .err partialSt err => .err (partialSt, fresh) err := by
  dsimp only [miriReborrowTagRanged]
  rw [retag, prot]
  cases len <;> rfl

private theorem parent_access (access : RangeLaw)
    {id root size t off len : Nat} {known : Tags} {st : MiriTbState}
    (tracks : Tracks id root size known st) (free : Free id root st)
    (parent : known t) (bound : off + len ≤ size) :
    ∃ next, (∀ shared, miriRunInsideParentAccesses st id t shared
        (inside off len) = .ok next) ∧
      Tracks id root size known next ∧ next.frames = st.frames := by
  cases len with
  | zero => exact ⟨st, fun _ => rfl, tracks, rfl⟩
  | succ n =>
    let ⟨next, read, tracked, frames, _⟩ :=
      access id root size known st tracks free t off (n + 1)
        .visitChildrenOfAccessed parent bound
    refine ⟨next, fun _ => ?_, tracked, frames⟩
    change (match miriPerformRangedAccess st id t off (n + 1) .read
        .visitChildrenOfAccessed with
      | .err partialSt err => .err partialSt err
      | .ok state => .ok state) = MiriTbResult.ok next
    rw [read]

private theorem child_frozen (off len : Nat) (s : MiriSegment) :
    (miriSelectChildLocForSeg s outside (inside off len)).perm = .frozen := by
  cases len with
  | zero => rfl
  | succ n =>
    unfold inside miriSelectChildLocForSeg
    cases miriSegmentOverlaps off (n + 1) s <;> rfl

-- Both locations start with SIFA set to `.read`, so the same bound
-- applies to the ancestors' caches even when the range is empty.
private def withChild (path : List Nat) (fresh off len : Nat)
    (s : MiriSegment) : MiriSegment :=
  let child := miriSelectChildLocForSeg s outside (inside off len)
  { s with entries := (miriWeakenSegmentAncestors path .read s).entries ++
      [⟨fresh, child⟩] }

private theorem insert_segments {root fresh size pos : Nat} {known : Tags}
    {segs : List MiriSegment} (path : List Nat) (off len : Nat)
    (unused : ¬ known fresh) (tiles : Tiled size pos segs)
    (entries : ∀ s, s ∈ segs → Entries root known s.entries) :
    let result := segs.map (withChild path fresh off len)
    Tiled size pos result ∧
      ∀ s, s ∈ result → Entries root (add known fresh) s.entries := by
  induction segs generalizing pos with
  | nil => exact ⟨tiles, fun _ h => by cases h⟩
  | cons s rest ih =>
    let ⟨start, positive, tail⟩ := tiles
    let ⟨tiled, valid⟩ := ih tail
      (fun x hx => entries x (.tail s hx))
    refine ⟨⟨start, positive, tiled⟩, ?_⟩
    intro x hx
    cases hx with
    | head =>
      refine insert_entries ?_ unused (child_frozen off len s)
      apply map_entries (entries s (.head _))
      intro e
      cases miriNatListMem e.tag path <;> exact ⟨rfl, rfl⟩
    | tail _ h => exact valid x h

private def inserted (id fresh t off len : Nat) (a : MiriAllocTree) :
    MiriAllocTree :=
  let path := miriAncestorPath a.tree t
  let segs := miriSplitSegmentsAll (inside off len) a.segments
  ⟨id, miriInsertChildTopo a.tree t fresh,
    segs.map (withChild path fresh off len)⟩

private theorem inserted_good (nodes : InsertLaw) (cut : SplitLaw)
    {root size fresh t : Nat} {known : Tags} {a : MiriAllocTree}
    (good : Good root size known a) (unused : ¬ known fresh) (parent : known t)
    (id off len : Nat) :
    Good root size (add known fresh) (inserted id fresh t off len a) := by
  have split :
      let segs := miriSplitSegmentsAll (inside off len) a.segments
      Tiled size 0 segs ∧ ∀ s, s ∈ segs → Entries root known s.entries := by
    cases len with
    | zero => exact ⟨good.tiles, good.entries⟩
    | succ n =>
      exact cut (Entries root known) size 0 a.segments good.tiles
        good.entries off (n + 1)
  let ⟨tiles, entries⟩ := insert_segments (miriAncestorPath a.tree t) off len
    unused split.1 split.2
  have topo := (nodes known a.tree good.nodes t fresh parent unused).2
  exact ⟨.inl good.origin, topo, tiles, entries⟩

/-- A shared reborrow preserves the reader's tags and adds a frozen child.
The parent read runs after the optional protector registration. -/
theorem borrow (nodes : InsertLaw) (cut : SplitLaw) (access : RangeLaw) :
    BorrowLaw := by
  intro id root size known st tracks free mem a alloc live fresh t off len
    unused parent bound frame mode implicitWrites frameOk prot retag
  let ⟨before, found, _, good⟩ := tracks
  have absent := (nodes known before.tree good.nodes t fresh parent unused).1
  let ⟨_, present⟩ := good.nodes.complete t parent
  let reg := miriRegisterProtectorOpt st frame id fresh
  have regTracks : Tracks id root size known reg := by
    unfold Tracks reg
    rw [Anneal.MirWp.miriRegisterProtectorOpt_preserves_allocTrees]
    exact tracks
  have rootNe : root ≠ fresh := fun eq => unused (eq ▸ good.origin)
  have regFree : Free id root reg := register_free free rootNe frame
  let ⟨after, read, afterTracks, frames⟩ :=
    parent_access access regTracks regFree parent bound
  let ⟨tree, lookup, treeId, valid⟩ := afterTracks
  let child := inserted id fresh t off len tree
  let next : MiriTbState :=
    ⟨after.frames, miriReplaceAllocTree child after.allocTrees⟩
  have prepared : miriReborrowPrepared mem st frame id fresh t (inside off len)
      outside len = .ok next := by
    dsimp only [miriReborrowPrepared, miriIsAllocLiveIn]
    rw [frameOk, alloc, found]
    dsimp only
    rw [live, absent, present, read]
    dsimp only
    rw [lookup]
    cases len <;> rfl
  have borrowed : miriReborrowTagRanged mem st frame id fresh t .shared false
      mode implicitWrites {} off len = .ok (next, fresh) := by
    rw [shared_prepare prot retag, prepared]
  refine ⟨next, borrowed, ⟨child, find_replaced lookup treeId rfl, rfl,
    inserted_good nodes cut valid unused parent id off len⟩, frames, ?_, ?_⟩
  · dsimp only [Free, next]
    rw [frames]
    exact regFree
  · intro j ne
    exact Anneal.MirWp.miriReborrowTagRanged_preserves_other_alloc mem st next
      frame id j fresh t fresh .shared false mode implicitWrites {} off len
      (beq_false (Ne.symm ne)) borrowed

end SharedBorrow

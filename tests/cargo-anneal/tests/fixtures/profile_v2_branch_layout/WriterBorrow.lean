-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterTree
import SharedBorrow
import SharedRange

namespace WriterBorrow
open Trusted.MirAst Trusted.MirSemantics
open WriterTree

-- Registration precedes the parent access. A tag already in the tree
-- either had a protector before registration or stays unprotected.
private theorem register_safe {id fresh : Nat} {p : Path} {st : MiriTbState}
    (safe : Protected id p st) (unused : ¬ p.seen fresh) (frame : Option Nat) :
    Protected id p (miriRegisterProtectorOpt st frame id fresh) := by
  intro t seen protectedTag
  cases h : miriNatListMem t (miriProtectedTagsOnAlloc id st.frames) with
  | true => exact safe t seen h
  | false =>
    have ne : t ≠ fresh := fun eq => unused (eq ▸ seen)
    have free := SharedBorrow.register_free (id := id) (st := st) h ne frame
    exact nomatch free.symm.trans protectedTag

-- With Freeze type facts, all inside locations start accessed. A protected
-- mutable borrow restricts the ancestor caches even outside the byte range.
private def location (kind : MiriRefKind) (prot writes inside : Bool) :
    MiriLocState :=
  let sifa := match kind with
    | .shared => MiriSifa.read
    | .mutable => if prot then .none else .read
  ⟨miriSelectRetagPerm kind inside true prot (prot && writes), inside, sifa⟩

private def spans (kind : MiriRefKind) (prot writes : Bool) (off : Nat) :
    Nat → List MiriPreparedSpan
  | 0 => []
  | n + 1 =>
    let loc := location kind prot writes true
    [⟨off, n + 1, loc.perm, loc⟩]

private theorem prepare {mem : MemoryState} {st : MiriTbState}
    {frame : Option Nat} {id fresh t off len : Nat} {kind : MiriRefKind}
    {mode : MiriRetagMode} {writes : Bool}
    (modeOk : miriModeMatchesProt mode (miriIsProtectedOpt frame) = true)
    (retag : miriShouldRetag kind false mode {} = true) :
    miriReborrowTagRanged mem st frame id fresh t kind false mode
        writes {} off len =
      match miriReborrowPrepared mem st frame id fresh t
          (spans kind (miriIsProtectedOpt frame) writes off len)
          (location kind (miriIsProtectedOpt frame) writes false) len with
      | .ok next => .ok (next, fresh)
      | .err partialSt err => .err (partialSt, fresh) err := by
  dsimp only [miriReborrowTagRanged]
  rw [retag, modeOk]
  cases kind <;> cases miriIsProtectedOpt frame <;> cases writes <;>
    cases len <;> rfl

private theorem active {p : Path} {t : Nat} {kind : MiriRefKind}
    (allowed : Kind p t kind) : p.active t :=
  allowed.elim And.right (fun h => .inl h.2.1)

-- Only a protected mutable reborrow with implicit writes creates a unique
-- child inside the range. Every other nonempty span reads the parent.
private def parentKind (kind : MiriRefKind) (prot writes : Bool) :
    MiriAccessKind :=
  match kind with
  | .shared => .read
  | .mutable => if prot && writes then .write else .read

private theorem parent_step {kind : MiriRefKind} {isShared : Bool}
    (writable : kind = .mutable → isShared = false) (st : MiriTbState)
    (id t off n : Nat) (prot writes : Bool) :
    miriRunInsideParentAccesses st id t isShared
        (spans kind prot writes off (n + 1)) =
      match miriPerformRangedAccess st id t off (n + 1)
          (parentKind kind prot writes) .visitChildrenOfAccessed with
      | .err partialSt err => .err partialSt err
      | .ok next => .ok next := by
  cases kind with
  | shared => rfl
  | mutable =>
    rw [writable rfl]
    cases prot <;> cases writes <;> rfl

private theorem parent_access (range : RangeLaw)
    {id size t off len : Nat} {p : Path} {st : MiriTbState}
    {kind : MiriRefKind}
    (tracked : Tracks id size p st) (safe : Protected id p st)
    (allowed : Kind p t kind)
    (bound : off + len ≤ size) (prot writes : Bool) :
    ∃ next, (∀ isShared, (kind = .mutable → isShared = false) →
        miriRunInsideParentAccesses st id t isShared
          (spans kind prot writes off len) = .ok next) ∧
      Tracks id size p next ∧ next.frames = st.frames := by
  cases len with
  | zero => exact ⟨st, fun _ _ => rfl, tracked, rfl⟩
  | succ n =>
    have access : Access p t (parentKind kind prot writes)
        .visitChildrenOfAccessed := by
      refine ⟨.inl (active allowed), ?_⟩
      cases allowed with
      | inl shared =>
        rw [shared.1]
        exact fun h => nomatch h
      | inr writer =>
        let ⟨_, _, _, good⟩ := tracked
        exact fun _ => ⟨writer.2.1.symm ▸ good.shape.tip, writer.2.2⟩
    let ⟨next, step, tracks, frames, _⟩ :=
      range id size p st tracked safe t _ _ off (n + 1) access bound
    refine ⟨next, fun _ writable => ?_, tracks, frames⟩
    rw [parent_step writable, step]

private theorem child_perm (kind : MiriRefKind) (prot writes : Bool)
    (off len : Nat) (s : MiriSegment) :
    let child := miriSelectChildLocForSeg s (location kind prot writes false)
      (spans kind prot writes off len)
    (kind = .mutable → Writable child.perm) ∧
      (kind = .shared → child.perm = .frozen) := by
  have perm (inside : Bool) :
      let loc := location kind prot writes inside
      (kind = .mutable → Writable loc.perm) ∧
        (kind = .shared → loc.perm = .frozen) := by
    constructor
    · intro h
      subst kind
      simp only [location, miriSelectRetagPerm, Bool.or_true, ite_true]
      cases (prot && writes && inside) with
      | true => exact .inl rfl
      | false => exact .inr rfl
    · intro h
      subst kind
      rfl
  cases len with
  | zero => exact perm false
  | succ n =>
    dsimp only [spans, miriSelectChildLocForSeg]
    cases miriSegmentOverlaps off (n + 1) s with
    | true => exact perm true
    | false => exact perm false

-- Weakening changes only the ancestors' caches. Lookup keeps the last
-- matching entry, so appending the fresh tag leaves every seen tag intact.
private theorem insert_entries {p : Path} {fresh : Nat} {kind : MiriRefKind}
    {xs : List MiriTagEntry} {loc : MiriLocState}
    (entries : Entries p xs) (unused : ¬ p.seen fresh)
    (noWriter : ¬ p.writer fresh)
    (perm : (kind = .mutable → Writable loc.perm) ∧
      (kind = .shared → loc.perm = .frozen))
    (f : MiriTagEntry → MiriTagEntry)
    (kept : ∀ e, (f e).tag = e.tag ∧ (f e).loc.perm = e.loc.perm) :
    Entries (p.fork fresh kind) (xs.map f ++ [⟨fresh, loc⟩]) := by
  intro t ht
  have find :
      miriFindTagEntry? t (xs.map f ++ [⟨fresh, loc⟩]) =
        if Nat.beq fresh t then some ⟨fresh, loc⟩
        else miriFindTagEntry? t (xs.map f) :=
    SharedBorrow.fold_push (fun acc (e : MiriTagEntry) =>
      if Nat.beq e.tag t then some e else acc) none (xs.map f) ⟨fresh, loc⟩
  have seen : p.seen t ∨ t = fresh := by cases kind <;> exact ht
  cases seen with
  | inl old =>
    let ⟨e, found, writer, reader⟩ := entries t old
    have ne : t ≠ fresh := fun eq => unused (eq ▸ old)
    rw [SharedBorrow.beq_false (Ne.symm ne)] at find
    have mapped := SharedBorrow.lookup_map MiriTagEntry.tag f
      (fun a => (kept a).1) t xs none
    refine ⟨f e, find.trans (mapped.trans (congrArg (Option.map f) found)), ?_⟩
    rw [(kept e).2]
    cases kind with
    | shared => exact ⟨writer, fun h => reader (Or.resolve_right h ne)⟩
    | mutable =>
      exact ⟨fun h => writer (Or.resolve_right h ne), fun h => nomatch h⟩
  | inr eq =>
    subst t
    rw [Nat.beq_refl] at find
    refine ⟨⟨fresh, loc⟩, find, ?_⟩
    cases kind with
    | shared => exact ⟨fun h => False.elim (noWriter h), fun _ => perm.2 rfl⟩
    | mutable => exact ⟨fun _ => perm.1 rfl, fun h => nomatch h⟩

private def withChild (path : List Nat) (fresh : Nat) (sifa : MiriSifa)
    (inside : List MiriPreparedSpan) (outside : MiriLocState)
    (s : MiriSegment) : MiriSegment :=
  let child := miriSelectChildLocForSeg s outside inside
  { s with entries := (miriWeakenSegmentAncestors path sifa s).entries ++
      [⟨fresh, child⟩] }

-- The permission argument works for any ancestor cache bound. This covers
-- both the outside bound for an empty range and the minimum over all spans.
private theorem insert_segments {p : Path} {fresh size pos : Nat}
    {segs : List MiriSegment} (path : List Nat) (sifa : MiriSifa)
    (kind : MiriRefKind) (prot writes : Bool) (off len : Nat)
    (unused : ¬ p.seen fresh) (noWriter : ¬ p.writer fresh)
    (tiles : SharedTree.Tiled size pos segs)
    (entries : ∀ s, s ∈ segs → Entries p s.entries) :
    let result := segs.map (withChild path fresh sifa
      (spans kind prot writes off len) (location kind prot writes false))
    SharedTree.Tiled size pos result ∧
      ∀ s, s ∈ result → Entries (p.fork fresh kind) s.entries := by
  induction segs generalizing pos with
  | nil => exact ⟨tiles, fun _ h => nomatch h⟩
  | cons s rest ih =>
    let ⟨start, positive, tail⟩ := tiles
    let ⟨tiled, valid⟩ := ih tail (fun x hx => entries x (.tail s hx))
    refine ⟨⟨start, positive, tiled⟩, ?_⟩
    intro x hx
    cases hx with
    | head =>
      refine insert_entries (entries s (.head _)) unused noWriter
        (child_perm kind prot writes off len s) _ ?_
      intro e
      cases miriNatListMem e.tag path <;> exact ⟨rfl, rfl⟩
    | tail _ h => exact valid x h

private theorem insert_good (insert : InsertLaw) {p : Path}
    {size fresh t : Nat} {kind : MiriRefKind} {a : MiriAllocTree}
    (good : Good p size a) (allowed : Kind p t kind)
    (unused : ¬ p.seen fresh) (newer : p.tip < fresh)
    (id off len : Nat) (prot writes : Bool) (sifa : MiriSifa) :
    let inside := spans kind prot writes off len
    let pieces := miriSplitSegmentsAll inside a.segments
    let result := pieces.map (withChild (miriAncestorPath a.tree t) fresh sifa
      inside (location kind prot writes false))
    Good (p.fork fresh kind) size
      ⟨id, miriInsertChildTopo a.tree t fresh, result⟩ := by
  have split :
      let pieces := miriSplitSegmentsAll (spans kind prot writes off len)
        a.segments
      SharedTree.Tiled size 0 pieces ∧
        ∀ s, s ∈ pieces → Entries p s.entries := by
    cases len with
    | zero => exact ⟨good.tiles, good.entries⟩
    | succ n =>
      exact SharedRange.split (Entries p) size 0 a.segments
        good.tiles good.entries off (n + 1)
  have noWriter : ¬ p.writer fresh :=
    fun h => unused (good.shape.known fresh (.inl h))
  let ⟨tiles, entries⟩ := insert_segments (miriAncestorPath a.tree t) sifa
    kind prot writes off len unused noWriter split.1 split.2
  have topo := (insert p a.tree good.shape t fresh (active allowed) unused).2
  refine ⟨?_, tiles, entries⟩
  cases allowed with
  | inl shared =>
    rw [shared.1]
    exact topo.1
  | inr writer =>
    rw [writer.1]
    exact topo.2 writer.2.1 newer

/-- A shared reborrow extends the reader set. A mutable reborrow at a tip
without readers extends the writer path. Both preserve other allocations. -/
theorem borrow (insert : WriterTree.InsertLaw) (range : WriterTree.RangeLaw) :
    WriterTree.BorrowLaw := by
  intro id size p st tracked safe mem a alloc live fresh t kind off len
    allowed writable unused newer bound frame mode writes frameOk modeOk retag
  let ⟨before, found, _, good⟩ := tracked
  have parent := active allowed
  have absent := (insert p before.tree good.shape t fresh parent unused).1
  have seen := good.shape.known t (parent.elim
    (fun h => .inl (h.symm ▸ good.shape.tip)) Or.inr)
  let ⟨_, present⟩ := good.shape.nodes.complete t seen
  let reg := miriRegisterProtectorOpt st frame id fresh
  have regTracks : Tracks id size p reg := by
    unfold Tracks reg
    rw [Anneal.MirWp.miriRegisterProtectorOpt_preserves_allocTrees]
    exact tracked
  let prot := miriIsProtectedOpt frame
  let ⟨after, run, afterTracks, frames⟩ := parent_access range regTracks
    (register_safe safe unused frame) allowed bound prot writes
  let ⟨tree, lookup, treeId, valid⟩ := afterTracks
  have prepared :
      ∃ next, miriReborrowPrepared mem st frame id fresh t
          (spans kind prot writes off len)
          (location kind prot writes false) len = .ok next ∧
        Tracks id size (p.fork fresh kind) next ∧
        next.frames = reg.frames := by
    dsimp only [miriReborrowPrepared, miriIsAllocLiveIn]
    rw [frameOk, alloc, found]
    dsimp only
    rw [live, absent, present, run]
    · dsimp only
      rw [lookup]
      refine ⟨_, rfl, ⟨_, SharedBorrow.find_replaced lookup treeId rfl, rfl,
        ?_⟩, frames⟩
      exact insert_good insert valid allowed unused newer id off len
        prot writes _
    · intro h
      rw [writable h]
  let ⟨next, ok, nextTracks, nextFrames⟩ := prepared
  have borrowed : miriReborrowTagRanged mem st frame id fresh t kind false
      mode writes {} off len = .ok (next, fresh) := by
    rw [prepare modeOk retag, ok]
  refine ⟨next, borrowed, nextTracks, nextFrames, ?_⟩
  intro j ne
  exact Anneal.MirWp.miriReborrowTagRanged_preserves_other_alloc mem st next
    frame id j fresh t fresh kind false mode writes {} off len
    (SharedBorrow.beq_false (Ne.symm ne)) borrowed

end WriterBorrow

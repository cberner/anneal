-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterRoots
import WriterFrame
import Anneal.MirWp.Reflection
import Anneal.MirWp.V2ReturnMem
import Init.Data.List.TakeDrop

namespace WriterSpill
open Trusted.MirAst Trusted.MirSemantics WriterHeap WriterRoots
open SharedHeap (Found)
open Anneal.MirWp Anneal.InitLemmas
open TbTrace (Slots Tags tag slot)

-- A full write through the fresh root leaves the tree unchanged. The
-- root already has unique permission and has no children to invalidate.
private theorem root_segment (t n : Nat) (prot : List Nat) :
    let seg : MiriSegment := ⟨0, n, [⟨t, miriNewAccessed .unique .none⟩]⟩
    miriPerformSegmentAccess [⟨t, none, []⟩] prot t .write
        .visitChildrenOfAccessed seg = .ok seg := by
  have events (seg : MiriSegment) :
      miriTraverseSegmentEvents [⟨t, none, []⟩] seg t .write
        .visitChildrenOfAccessed = [⟨t, .localAccess⟩] := by
    have path : miriAncestorPath [⟨t, none, []⟩] t = [t] := by
      simp only [miriAncestorPath, List.length_cons, List.length_nil,
        natFold, miriFindTopoNode?, List.foldl, Nat.beq_refl, ite_true]
      rfl
    simp only [miriTraverseSegmentEvents, path, miriInitialForeignRoots,
      miriChildrenOfTag,
      miriFindTopoNode?, List.foldl, Nat.beq_refl, ite_true]
    rfl
  have loc (b : Bool) : miriPerformLocAccess t
      (miriNewAccessed .unique .none) .write .localAccess b =
      .ok (miriNewAccessed .unique .none) := by
    cases b <;> rfl
  have entry : miriFindTagEntry? t [⟨t, miriNewAccessed .unique .none⟩] =
      some ⟨t, miriNewAccessed .unique .none⟩ := by
    simp only [miriFindTagEntry?, List.foldl, Nat.beq_refl, ite_true]
  have node : miriFindTopoNode? t [⟨t, none, []⟩] = some ⟨t, none, []⟩ := by
    simp only [miriFindTopoNode?, List.foldl, Nat.beq_refl, ite_true]
  dsimp only [miriPerformSegmentAccess]
  rw [node, entry]
  dsimp only
  rw [loc]
  dsimp only
  rw [events]
  simp only [miriUpsertTagEntry, List.foldl, Nat.beq_refl, ite_true]
  rfl

private theorem split_root (t n : Nat) (pos : 0 < n) :
    let seg : MiriSegment := ⟨0, n, [⟨t, miriNewAccessed .unique .none⟩]⟩
    miriSplitSegmentsAt 0 n [seg] = [seg] := by
  simp only [miriSplitSegmentsAt, List.foldl, miriSplitOneSegment,
    Nat.zero_add, nat_ble_false pos, Nat.ble_self_eq_true, Bool.false_or,
    ite_true, Bool.false_eq_true, ite_false, nat_blt_true pos,
    nat_blt_false (Nat.le_refl n), Nat.sub_zero]
  rfl

private theorem replace_root (a : MiriAllocTree) (trees : List MiriAllocTree)
    (free : miriFindAllocTree? a.allocId trees = none) :
    miriReplaceAllocTree a (trees ++ [a]) = trees ++ [a] := by
  let step := fun (acc : Option MiriAllocTree) (b : MiriAllocTree) =>
    if Nat.beq b.allocId a.allocId then some b else acc
  have skip (trees : List MiriAllocTree) (acc : Option MiriAllocTree)
      (h : trees.foldl step acc = none) :
      acc = none ∧ miriReplaceAllocTree a trees = trees := by
    induction trees generalizing acc with
    | nil => exact ⟨h, rfl⟩
    | cons b trees ih =>
      let ⟨old, tail⟩ := ih (step acc b) h
      unfold step at old
      unfold miriReplaceAllocTree at tail ⊢
      rw [List.map_cons, tail]
      cases eq : Nat.beq b.allocId a.allocId <;> rw [eq] at old
      · exact ⟨old, rfl⟩
      · cases old
  have rest := (skip trees none free).2
  unfold miriReplaceAllocTree at rest ⊢
  rw [List.map_append, rest, List.map_cons, Nat.beq_refl]
  rfl

private theorem write_root {st : MiriTbState} {id : Nat}
    (free : miriFindAllocTree? id st.allocTrees = none) (t n : Nat) :
    let tree := miriInitAllocTree st id t n
    miriPerformRangedAccess tree id t 0 n .write .visitChildrenOfAccessed =
      .ok tree := by
  have found : miriFindAllocTree? id
      (st.allocTrees ++ [CountRoots.rootTree id t n]) =
      some (CountRoots.rootTree id t n) := by
    unfold miriFindAllocTree?
    rw [SharedNodes.foldLast]
    simp only [CountRoots.rootTree, Nat.beq_refl, ite_true]
  have same := replace_root (CountRoots.rootTree id t n) st.allocTrees free
  simp only [miriInitAllocTree, miriUpsertAllocTree, free]
  change miriPerformRangedAccess
    ⟨st.frames, st.allocTrees ++ [CountRoots.rootTree id t n]⟩ id t 0 n
    .write .visitChildrenOfAccessed = _
  rw [miriPerformRangedAccess]
  dsimp only
  rw [found]
  dsimp only [CountRoots.rootTree] at same ⊢
  have node : miriFindTopoNode? t [⟨t, none, []⟩] = some ⟨t, none, []⟩ := by
    simp only [miriFindTopoNode?, List.foldl, Nat.beq_refl, ite_true]
  rw [node]
  cases n with
  | zero =>
    exact congrArg (fun xs =>
      MiriTbResult.ok (MiriTbState.mk st.frames xs)) same
  | succ k =>
    have pos := Nat.succ_pos k
    have nz : Nat.beq (k + 1) 0 ≠ true :=
      fun eq => Nat.ne_of_gt pos (Nat.eq_of_beq_eq_true eq)
    rw [ite_prop_false nz] at same ⊢
    dsimp only
    rw [split_root t (k + 1) pos]
    dsimp only [List.foldl]
    simp only [miriSegmentOverlaps, Nat.zero_add, nat_blt_true pos,
      Bool.true_and, Nat.beq_refl, ite_true, Bool.not_true, Bool.false_eq_true,
      ite_false, root_segment, List.nil_append]
    rw [same]

variable {m : MemoryState} {lay : LayoutData} {bytes : List AllocByte}
  {s : StateTb} {x : Heap} {id : Nat}

def allocation (id : Nat) (lay : LayoutData) (bytes : List AllocByte) :
    Allocation :=
  ⟨id, lay.alignLog2, .mut, bytes, true⟩

def memory (m : MemoryState) (lay : LayoutData) (bytes : List AllocByte) :
    MemoryState :=
  { m with
    nextAllocId := m.nextAllocId + 1
    allocations := m.allocations ++ [allocation m.nextAllocId lay bytes] }

def state (s : StateTb) (root : Nat) (lay : LayoutData)
    (bytes : List AllocByte) : StateTb :=
  { s with
    mem := memory s.mem lay bytes
    allocRootTags := (s.mem.nextAllocId, root) :: s.allocRootTags }

theorem root_tag (s : StateTb) (root : Nat) (lay : LayoutData)
    (bytes : List AllocByte) :
    tbLookupRootTag s.mem.nextAllocId (state s root lay bytes).allocRootTags =
      some root := by
  simp only [state, tbLookupRootTag, Nat.beq_refl, ite_true]

theorem root_away {j : Nat} (ne : s.mem.nextAllocId ≠ j)
    (root : Nat) (lay : LayoutData) (bytes : List AllocByte) :
    tbLookupRootTag j (state s root lay bytes).allocRootTags =
      tbLookupRootTag j s.allocRootTags := by
  rw [state, tbLookupRootTag, SharedBorrow.beq_false ne]
  rfl

private theorem absent {xs : List Allocation}
    (missing : findAllocation id xs = none) :
    ∀ a, a ∈ xs → a.allocId ≠ id := by
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons b xs ih =>
    rw [findAllocation] at missing
    cases eq : Nat.beq b.allocId id <;> rw [eq] at missing
    · intro a ha
      cases ha with
      | head => exact Nat.ne_of_beq_eq_false eq
      | tail _ mem => exact ih missing a mem
    · cases missing

theorem lookup (missing : findAllocation m.nextAllocId m.allocations = none)
    (lay : LayoutData) (bytes : List AllocByte) :
    findAllocation m.nextAllocId (memory m lay bytes).allocations =
      some (allocation m.nextAllocId lay bytes) :=
  findAllocation_append_single_fresh (x := allocation m.nextAllocId lay bytes)
    (absent missing)

theorem found (missing : findAllocation m.nextAllocId m.allocations = none)
    (len : bytes.length = lay.size) :
    Found (memory m lay bytes) m.nextAllocId lay.size := by
  refine ⟨allocation m.nextAllocId lay bytes, ?_, rfl, len⟩
  rw [CountRoots.miriFindAllocation_eq, lookup missing]

theorem aligned (id : Nat) (lay : LayoutData) (bytes : List AllocByte) :
    isAligned (allocation id lay bytes) 0 lay.alignLog2 = true := by
  simp only [isAligned, allocation, Nat.ble_self_eq_true, nat_zero_mod,
    Nat.beq_refl, Bool.and_true]

private theorem write_bytes
    (missing : findAllocation m.nextAllocId m.allocations = none)
    (len : bytes.length = lay.size) :
    writeBytes (allocateStack m lay).1 ⟨m.nextAllocId, 0⟩ lay.alignLog2 bytes =
      .ok (memory m lay bytes) := by
  let pad : List AllocByte := List.replicate lay.size .uninit
  have size : pad.length = bytes.length :=
    List.length_replicate.trans len.symm
  have bounds : isInBounds (allocation m.nextAllocId lay pad) 0
      bytes.length = true := by
    dsimp only [isInBounds, allocation]
    rw [Nat.zero_add, size, Nat.ble_self_eq_true]
  rw [writeBytes_ok_of_alloc (lookup missing lay pad) rfl rfl bounds
    (aligned _ _ _)]
  cases zero : Nat.beq bytes.length 0 with
  | true =>
    have empty := Nat.eq_of_beq_eq_true zero
    have a : pad = [] := List.eq_nil_of_length_eq_zero (size.trans empty)
    have b : bytes = [] := List.eq_nil_of_length_eq_zero empty
    change Except.ok (memory m lay pad) = _
    rw [a, b]
  | false =>
    have rest := List.drop_eq_nil_of_le (Nat.le_of_eq size)
    have put := replaceAllocation_append_fresh
      (u := allocation m.nextAllocId lay pad)
      (a' := allocation m.nextAllocId lay bytes) rfl _ (absent missing)
    dsimp only [allocateStack, MemoryState.reserveAllocId, allocation,
      pad] at put rest ⊢
    simp only [Nat.zero_add, List.take_zero, List.nil_append, rest,
      List.append_nil, put]
    rfl

theorem lookup_away {j : Nat} (ne : m.nextAllocId ≠ j)
    (lay : LayoutData) (bytes : List AllocByte) :
    findAllocation j (memory m lay bytes).allocations =
      findAllocation j m.allocations := by
  let a := allocation m.nextAllocId lay bytes
  have append (xs : List Allocation) :
      findAllocation j (xs ++ [a]) = findAllocation j xs := by
    induction xs with
    | nil =>
      rw [List.nil_append, findAllocation, findAllocation,
        SharedBorrow.beq_false (show a.allocId ≠ j from ne)]
      rfl
    | cons b xs ih =>
      rw [List.cons_append, findAllocation, findAllocation, ih]
  exact append _

private theorem clear_tags {tags : List MemPtrTag}
    (clean : ∀ u, u ∈ tags → u.allocId ≠ id) (n : Nat) :
    tbClearMemTagsRange id 0 n tags = tags := by
  unfold tbClearMemTagsRange
  induction tags with
  | nil => rfl
  | cons u tags ih =>
    rw [List.filter_cons_of_pos, ih (fun v hv => clean v (.tail _ hv))]
    rw [SharedBorrow.beq_false (clean u (.head _))]
    rfl

variable {ty : MirTy} {v : Val} {tv : TbTagVal} {tags : List MemPtrTag}

private theorem store (free : Fresh x s.mem.nextAllocId)
    (missing : findAllocation s.mem.nextAllocId s.mem.allocations = none)
    (clean : ∀ u, u ∈ s.memTags → u.allocId ≠ s.mem.nextAllocId)
    (layout : layoutOfTyV2 ty = some lay)
    (encoded : encodeValV2 profileV2TargetEndian ty v = .ok bytes)
    (len : bytes.length = lay.size)
    (recorded : tbRecordValTags s.mem.nextAllocId 0 ty v tv s.memTags = tags) :
    let y := spill x s.mem.nextAllocId lay.size
    let st := state s x.next lay bytes
    storeIndirectTb (y.apply {st with mem := (allocateStack s.mem lay).1})
        ty ⟨s.mem.nextAllocId, 0⟩ (some x.next) v tv =
      .ok (y.apply {st with memTags := tags}) := by
  have write : storeIndirectV2 (allocateStack s.mem lay).1 ty
      ⟨s.mem.nextAllocId, 0⟩ v = .ok (memory s.mem lay bytes) := by
    rw [storeIndirectV2, layout]
    dsimp only
    rw [encoded]
    exact write_bytes missing len
  dsimp only [storeIndirectTb, Heap.apply, spill, state]
  rw [layout]
  dsimp only [tbAccessMem]
  rw [write_root free x.next lay.size]
  dsimp only
  rw [write]
  dsimp only
  rw [clear_tags clean, recorded]

variable {tys : List MirTy} {xs ys : Slots} {ts us : Tags} {i : Nat}

/-- Spilling an initialized slot stores its bytes and any embedded pointer
tags in a fresh stack allocation. The local then points to that allocation. -/
theorem promote (valid : Valid s.mem x) (free : Fresh x s.mem.nextAllocId)
    (missing : findAllocation s.mem.nextAllocId s.mem.allocations = none)
    (clean : ∀ u, u ∈ s.memTags → u.allocId ≠ s.mem.nextAllocId)
    (typeAt : Trusted.MirSemantics.getElem? tys i = some ty)
    (valueAt : Trusted.MirSemantics.getElem? xs i = some (slot v))
    (layout : layoutOfTyV2 ty = some lay)
    (encoded : encodeValV2 profileV2TargetEndian ty v = .ok bytes)
    (len : bytes.length = lay.size)
    (recorded : tbRecordValTags s.mem.nextAllocId 0 ty v
      ((Trusted.MirSemantics.getElem? ts i).getD .none) s.memTags = tags)
    (saved : Trusted.MirSemantics.setElem? xs i
      (.indirect ⟨s.mem.nextAllocId, 0⟩) = some ys)
    (cleared : Trusted.MirSemantics.setElem? ts i .none = some us) :
    let id := s.mem.nextAllocId
    let y := spill x id lay.size
    let st := {state s x.next lay bytes with memTags := tags}
    promoteLocalToMemoryTb tys xs ts (x.apply s) i =
        .ok (ty, ⟨id, 0⟩, ys, us, y.apply st) ∧
      Valid st.mem y ∧ Found st.mem id lay.size ∧ (y.path id).active x.next ∧
      (∀ j, id ≠ j → y.path j = x.path j) ∧
      (∀ j, id ≠ j → Fresh x j → Fresh y j) := by
  refine ⟨?_, valid_spill (a := allocation s.mem.nextAllocId lay bytes)
    valid free missing rfl len rfl, found missing len, ?_,
    fun _ ne => set_away _ _ ne, fun _ ne => fresh_spill free ne⟩
  · have step := store free missing clean layout encoded len recorded
    rw [promoteLocalToMemoryTb, typeAt, valueAt]
    dsimp only [slot]
    rw [layout]
    dsimp only [allocateStack, MemoryState.reserveAllocId, spill, Heap.apply,
      state] at step ⊢
    rw [step]
    dsimp only
    rw [saved, cleared]
  · dsimp only [spill]
    rw [set_here]
    exact .inl rfl

private theorem pointee_size (layout : layoutOfTyV2 ty = some lay) :
    tbPointeeSize ty none none = some lay.size := by
  have sized : isUnsizedTy ty = false := by
    cases ty with
    | str | slice _ | dynTrait _ => cases layout
    | _ => rfl
  have plain (u : MirTy) : tbPointeeSize u none none =
      if isUnsizedTy u then none else (layoutOfTyV2 u).map (·.size) := by
    cases u <;> rfl
  rw [plain, sized, layout]
  rfl

variable {y : Heap} {n j : Nat}

theorem shared_path (branch : Fork (spill x id n) y id .shared none) :
    (y.path id).writer x.next ∧ (y.path id).active x.next ∧
      (y.path id).reader (x.next + 1) := by
  rw [branch.here]
  dsimp only [spill]
  rw [set_here]
  exact ⟨rfl, .inl rfl, .inr rfl⟩

theorem path_away (branch : Fork (spill x id n) y id .shared none)
    (ne : id ≠ j) : y.path j = x.path j :=
  (branch.away ne).trans (set_away _ _ ne)

theorem fresh_away (branch : Fork (spill x id n) y id .shared none)
    (free : Fresh x id) (ne : id ≠ j) (other : Fresh x j) : Fresh y j :=
  branch.fresh j (fresh_spill free ne other)

abbrev pointer (id : Nat) : PtrVal := ⟨some id, 0, .isize⟩

/-- Borrow the promoted slot through its fresh root. The new shared tag
is the next tag after the root, and the borrow installs no protector. -/
theorem refLocal (dst : Nat) (valid : Valid s.mem x)
    (free : Fresh x s.mem.nextAllocId)
    (missing : findAllocation s.mem.nextAllocId s.mem.allocations = none)
    (clean : ∀ u, u ∈ s.memTags → u.allocId ≠ s.mem.nextAllocId)
    (typeAt : Trusted.MirSemantics.getElem? tys i = some ty)
    (valueAt : Trusted.MirSemantics.getElem? xs i = some (slot v))
    (layout : layoutOfTyV2 ty = some lay)
    (encoded : encodeValV2 profileV2TargetEndian ty v = .ok bytes)
    (len : bytes.length = lay.size)
    (recorded : tbRecordValTags s.mem.nextAllocId 0 ty v
      ((Trusted.MirSemantics.getElem? ts i).getD .none) s.memTags = tags)
    (saved : Trusted.MirSemantics.setElem? xs i
      (.indirect ⟨s.mem.nextAllocId, 0⟩) = some ys)
    (cleared : Trusted.MirSemantics.setElem? ts i .none = some us)
    (check : refValidInMemTb (memory s.mem lay bytes) .shared ty
      (.ptr (pointer s.mem.nextAllocId)) {} none [] = .ok ()) :
    let id := s.mem.nextAllocId
    let st := {state s x.next lay bytes with memTags := tags}
    ∃ y, evalRvalueTb {} (some dst) tys xs ts (x.apply s) (.ref .shared ty)
        (.ref .shared ⟨i, []⟩) [] =
          .ok (.ptr (pointer id), tag (x.next + 1), ys, us, y.apply st) ∧
      Valid st.mem y ∧ Fork (spill x id lay.size) y id .shared none ∧
      (y.path id).reader (x.next + 1) := by
  let id := s.mem.nextAllocId
  let st := {state s x.next lay bytes with memTags := tags}
  let z := spill x id lay.size
  let ⟨step, ok, alloc, active, _, _⟩ := promote valid free missing clean typeAt
    valueAt layout encoded len recorded saved cleared
  let ⟨y, borrow, good, branch⟩ := WriterHeap.fork (s := st) (x := z)
    (ptr := pointer id) (t := x.next) (len := lay.size) (kind := .shared)
    (frame := none) (mode := .default_) WriterHeap.rules ok alloc
    (.inl ⟨rfl, active⟩) (fun h => nomatch h) rfl
    (Nat.le_of_eq (Nat.zero_add _)) false rfl rfl rfl
  refine ⟨y, ?_, good, branch, (shared_path branch).2.2⟩
  have root : tbLookupRootTag id (z.apply st).allocRootTags =
      some x.next := root_tag s x.next lay bytes
  have retag : tbReborrowVal (z.apply st) none .default_ false
      (.ref .shared ty) (.ptr (pointer id)) (tag x.next) {} none [] =
        .ok (y.apply st, tag (x.next + 1)) := by
    change (match tbPointeeSize ty none none with
      | none => Except.error FaultKind.unsupported
      | some size => tbReborrowOnePtr (z.apply st) none .default_ false
          .shared false (pointer id) (tag x.next) {} size) = _
    rw [pointee_size layout]
    exact borrow
  change evalRefRvalueTb {} dst tys xs ts (x.apply s) (.ref .shared ty)
    .shared ⟨i, []⟩ [] = _
  dsimp only [evalRefRvalueTb]
  rw [step]
  dsimp only [lookupLocalFacts, lookupPointeeSize]
  rw [mirTy_beq_refl]
  have safe : refValidInMemTb (z.apply st).mem .shared ty
      (.ptr ⟨some id, UInt64.ofNat 0, .isize⟩) {} none [] = .ok () := check
  rw [safe, root]
  change (match tbReborrowVal (z.apply st) none .default_ false
      (.ref .shared ty) (.ptr (pointer id)) (tag x.next) {} none [] with
    | .error k => Except.error k
    | .ok (b, tv) => .ok (Val.ptr (pointer id), tv, ys, us, b)) = _
  rw [retag]

end WriterSpill

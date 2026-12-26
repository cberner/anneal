-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirWp.TbReadCover
public import Anneal.MirWp.TbFraming

@[expose] public section

namespace Anneal.MirWp.ReadTree

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp.SharedBorrow

/-!
Shared reborrows, protected reads and protector release over the exact
Tree Borrows operations. The topology may have an arbitrary number of shared
descendants. The remaining allocations are unchanged by release.
-/

variable {r t c aid off size total : Nat} {tree : Tree} {st : MiriTbState}

private abbrev ExitAcc := List MiriSegment × Option MiriTbError

private def exitStep (tree : Tree) (prot : List Nat) (t : Nat)
    (acc : ExitAcc) (seg : MiriSegment) : ExitAcc :=
  match acc.2 with
  | some err => (acc.1 ++ [seg], some err)
  | none =>
    match miriFindTagEntry? t seg.entries with
    | none => (acc.1 ++ [seg], some (.missingTag t))
    | some e =>
      match miriAssociatedAccess e.loc.perm with
      | none => (acc.1 ++ [seg], none)
      | some kind =>
        if e.loc.accessed then
          match miriPerformSegmentAccess tree prot t kind .skipChildrenOfAccessed seg with
          | .ok seg' => (acc.1 ++ [seg'], none)
          | .err partialSeg err => (acc.1 ++ [partialSeg], some err)
        else (acc.1 ++ [seg], none)

private theorem exit_one {es : List MiriTagEntry}
    (top : Topology r tree) (tag : Known tree t) (child : t ≠ r)
    (prot : List Nat) (valid : Entries r tree es)
    (acc : List MiriSegment) (i n : Nat) :
    ∃ es', exitStep tree prot t (acc, none) ⟨i, n, es⟩ =
      (acc ++ [⟨i, n, es'⟩], none) ∧ Entries r tree es' := by
  let ⟨loc, find, ok⟩ := valid.present tag
  have shared : loc.perm = .frozen ∨ loc.perm = .cell := by
    cases ok with
    | inl freeze => exact freeze.1
    | inr root => exact False.elim (child root.1)
  dsimp only [exitStep]
  rw [find]
  dsimp only
  cases shared with
  | inr cell => rw [cell]; exact ⟨_,rfl,valid⟩
  | inl frozen =>
    rw [frozen]
    dsimp only [miriAssociatedAccess]
    cases loc.accessed with
    | false => exact ⟨_, rfl, valid⟩
    | true =>
      let ⟨_, ok, safe⟩ := segment_read top valid tag prot .skipChildrenOfAccessed i n
      rw [ifTrue (rfl : true = true), ok]
      exact ⟨_, rfl, safe⟩

private theorem exit_all {xs ys : List MiriSegment} {i : Nat}
    (top : Topology r tree) (tag : Known tree t) (child : t ≠ r)
    (prot : List Nat) (cover : Cover r tree i total xs) (prev : Cover r tree 0 i ys) :
    ∃ segs, xs.foldl (exitStep tree prot t) (ys, none) = (segs, none) ∧
      Cover r tree 0 total segs := by
  induction cover generalizing ys with
  | nil => exact ⟨_, rfl, prev⟩
  | @cons lo n _ _ _ pos valid _ ih =>
    let ⟨_, ok, safe⟩ := exit_one top tag child prot valid ys lo n
    rw [List.foldl, ok]
    exact ih (prev.append (.single pos safe))

theorem release (h : Live st aid r total tree) (tag : Known tree t) (child : t ≠ r) :
    ∃ s, miriReleaseOneProtector st aid t = .ok s ∧ Live s aid r total tree ∧
      s.frames = st.frames ∧ (∀ other, other ≠ aid →
        miriFindAllocTree? other s.allocTrees = miriFindAllocTree? other st.allocTrees) := by
  let ⟨top, xs, present, cover⟩ := h
  let ⟨node, find⟩ := tag.found
  let prot := miriProtectedTagsOnAlloc aid st.frames
  let ⟨ys, consumed, safe⟩ := exit_all top tag child prot cover (.nil _)
  let atree : MiriAllocTree := ⟨aid, tree, ys⟩
  let next : MiriTbState := { frames := st.frames, allocTrees := miriReplaceAllocTree atree st.allocTrees }
  refine ⟨next, ?_, ⟨top, ys, find_replace present atree rfl, safe⟩, rfl, ?_⟩
  · unfold miriReleaseOneProtector
    rw [present]
    dsimp only
    rw [find]
    dsimp only
    let finish := fun res : ExitAcc =>
      let s : MiriTbState := { st with allocTrees := miriReplaceAllocTree ⟨aid, tree, res.1⟩ st.allocTrees }
      match res.2 with
      | none => MiriTbResult.ok s
      | some err => .err s err
    change finish (xs.foldl (exitStep tree prot t) ([], none)) = .ok next
    rw [consumed]
  · intro other ne
    apply miriFindAllocTree?_miriReplaceAllocTree_ne
    cases eq : Nat.beq atree.allocId other with
    | true => exact False.elim (ne (Nat.eq_of_beq_eq_true eq).symm)
    | false => rfl

private theorem weakened (path : List Nat) (lim : MiriSifa)
    {es : List MiriTagEntry} (valid : Entries r tree es) (i n : Nat) :
    Entries r tree (miriWeakenSegmentAncestors path lim ⟨i, n, es⟩).entries := by
  let weaken := fun e : MiriTagEntry =>
    if miriNatListMem e.tag path then { e with loc := { e.loc with
      sifa := miriSifaEnsureNoStrongerThan e.loc.sifa lim } } else e
  change Entries r tree (es.map weaken)
  constructor
  · have keep (xs : List MiriTagEntry) : (xs.map weaken).map MiriTagEntry.tag =
        xs.map MiriTagEntry.tag := by
      induction xs with
      | nil => rfl
      | cons e rest ih =>
        rw [List.map_cons, List.map_cons, List.map_cons, ih]
        unfold weaken
        cases miriNatListMem e.tag path <;> rfl
    exact Eq.trans (keep es) valid.tags
  · refine valid.safe.map ?_
    intro e ok
    unfold weaken
    cases miriNatListMem e.tag path <;> exact ok

private def SharedPerm (perm : MiriPerm) : Prop := perm = .frozen ∨ perm = .cell

private def Ready (total : Nat) (span : MiriPreparedSpan) : Prop :=
  SharedPerm span.perm ∧ SharedPerm span.loc.perm ∧ span.absOff + span.size ≤ total

variable {spans : List MiriPreparedSpan} {outside : MiriLocState}

private theorem chosen (ready : Every (Ready total) spans) (out : SharedPerm outside.perm)
    (seg : MiriSegment) :
    SharedPerm (miriSelectChildLocForSeg seg outside spans).perm := by
  induction spans with
  | nil => exact out
  | cons sp rest ih =>
    rw [miriSelectChildLocForSeg]
    cases miriSegmentOverlaps sp.absOff sp.size seg with
    | true => exact (ready _ (.head _)).2.1
    | false => exact ih (fun _ h => ready _ (.tail _ h))

private def attachLoc (path : List Nat) (lim : MiriSifa) (spans : List MiriPreparedSpan)
    (outside : MiriLocState) (c : Nat) (seg : MiriSegment) : MiriSegment :=
  let w := miriWeakenSegmentAncestors path lim seg
  ⟨w.offset, w.size, w.entries ++ [⟨c, miriSelectChildLocForSeg seg outside spans⟩]⟩

private theorem grow {i j : Nat} {xs : List MiriSegment}
    (ready : Every (Ready total) spans) (out : SharedPerm outside.perm)
    (path : List Nat) (lim : MiriSifa) (child : c ≠ r) (cover : Cover r tree i j xs) :
    Cover r (miriInsertChildTopo tree t c) i j
      (xs.map (attachLoc path lim spans outside c)) := by
  induction cover with
  | nil => exact .nil _
  | @cons lo n es _ _ pos valid _ ih =>
    have weak := weakened path lim valid lo n
    refine Cover.cons pos ?_ ih
    constructor
    · rw [map_append, weak.tags, insert_domain]
      rfl
    · exact weak.safe.append (.cons (.inl ⟨chosen ready out _,child⟩) .nil)

private theorem split_all {xs : List MiriSegment}
    (cover : Cover r tree 0 total xs) (spans : List MiriPreparedSpan) :
    Cover r tree 0 total (miriSplitSegmentsAll spans xs) := by
  unfold miriSplitSegmentsAll
  refine fold_inv (inv := Cover r tree 0 total) cover ?_
  intro segs sp h
  exact (h.split sp.absOff sp.size).1

private theorem run_parent (h : Live st aid r total tree) (tag : Known tree t)
    (ready : Every (Ready total) spans) (shared : Bool) :
    ∃ s, miriRunInsideParentAccesses st aid t shared spans = .ok s ∧
      Live s aid r total tree ∧ s.frames = st.frames := by
  induction spans generalizing st with
  | nil => exact ⟨st, rfl, h, rfl⟩
  | cons sp rest ih =>
    let ⟨perm, _, bound⟩ := ready _ (.head _)
    have tail : Every (Ready total) rest := fun _ mem => ready _ (.tail _ mem)
    rw [miriRunInsideParentAccesses]
    cases Nat.beq sp.size 0 with
    | true => exact ih h tail
    | false =>
      cases perm with
      | inr cell =>
        let ⟨_,_,found,cover⟩ := h
        rw [cell]
        dsimp only [miriAssociatedAccess]
        rw [found]
        dsimp only
        rw [ifTrue (cover.covered bound)]
        exact ih h tail
      | inl frozen =>
        rw [frozen]
        let ⟨mid, first, live, frame⟩ := read h tag bound
        let ⟨last, more, good, frames⟩ := ih live tail
        refine ⟨last, ?_, good, frames.trans frame⟩
        dsimp only [miriAssociatedAccess, miriKindIsRead]
        rw [first]
        exact more

variable {fid : Option Nat} {m : MemoryState} {a : Allocation}

private theorem registered (h : Live st aid r total tree) (fid : Option Nat) (c : Nat) :
    Live (miriRegisterProtectorOpt st fid aid c) aid r total tree := by
  cases fid <;> exact h

private theorem prepare (h : Live st aid r a.bytes.length tree) (tag : Known tree t)
    (fresh : ¬Known tree c) (find : findAllocation aid m.allocations = some a)
    (live : a.live = true) (frame : miriCheckFrameOpt fid st.frames = .ok ())
    (ready : Every (Ready a.bytes.length) spans) (out : SharedPerm outside.perm) (size : Nat) :
    ∃ s, miriReborrowPrepared m st fid aid c t spans outside size = .ok s ∧
      Live s aid r a.bytes.length (miriInsertChildTopo tree t c) ∧
      s.frames = (miriRegisterProtectorOpt st fid aid c).frames := by
  let shared := match a.mutability with
    | .shared => true
    | .mut => false
  let ⟨s, run, middle, frames⟩ := run_parent (registered h fid c) tag ready shared
  let ⟨_, xs, current, before⟩ := middle
  let path := miriAncestorPath tree t
  let lim := if Nat.beq size 0 then outside.sifa else miriMinInsideOutsideSifa outside.sifa spans
  let ys := (miriSplitSegmentsAll spans xs).map (attachLoc path lim spans outside c)
  let atree : MiriAllocTree := ⟨aid, miriInsertChildTopo tree t c, ys⟩
  let next : MiriTbState := { frames := s.frames, allocTrees := miriReplaceAllocTree atree s.allocTrees }
  have after := grow (t := t) (c := c) ready out path lim
    (fun eq => fresh (eq.symm ▸ h.1.known)) (split_all before spans)
  refine ⟨next, ?_, ⟨h.1.child tag fresh, ys, find_replace current atree rfl, after⟩, frames⟩
  let ⟨_, _, present, _⟩ := h
  let ⟨_, known⟩ := tag.found
  have existsAlloc := allocation find
  have alive : miriIsAllocLiveIn aid m.allocations = true := by
    unfold miriIsAllocLiveIn
    rw [existsAlloc]
    exact live
  unfold miriReborrowPrepared
  rw [frame]
  dsimp only
  rw [alive, existsAlloc, present]
  dsimp only
  rw [missing fresh, known]
  dsimp only
  unfold shared at run
  cases hmut : a.mutability <;> rw [hmut] at run <;> dsimp only at run <;>
    dsimp only <;>
    rw [run] <;> dsimp only <;> rw [current] <;> rfl

private def requested (off size : Nat) : List MiriPreparedSpan :=
  if Nat.beq size 0 then [] else [⟨off, size, .frozen, ⟨.frozen, true, .read⟩⟩]

private def external : MiriLocState := ⟨.frozen, false, .read⟩

private theorem shared_retag (m : MemoryState) (st : MiriTbState) (fid : Option Nat)
    (aid c t off size : Nat) (mode : MiriRetagMode)
    (ok : mode = if fid.isSome then .fnEntry else .default_) (writes : Bool) :
    miriReborrowTagRanged m st fid aid c t .shared false mode writes { isFreeze := true } off size =
      match miriReborrowPrepared m st fid aid c t (requested off size) external size with
      | .ok s => .ok (s, c)
      | .err s err => .err (s, c) err := by
  subst mode
  cases fid <;> cases size <;> rfl

/-- Both unprotected shared retags and protected function-entry retags
preserve a complete tree. Zero-size retags register the child correctly even
though the inside spans are empty and there is no parent read. -/
theorem reborrow (h : Live st aid r a.bytes.length tree) (tag : Known tree t)
    (fresh : ¬Known tree c) (bound : off + size ≤ a.bytes.length)
    (find : findAllocation aid m.allocations = some a) (live : a.live = true)
    (frame : miriCheckFrameOpt fid st.frames = .ok ()) (mode : MiriRetagMode)
    (ok : mode = if fid.isSome then .fnEntry else .default_) (writes : Bool) :
    ∃ s, miriReborrowTagRanged m st fid aid c t .shared false mode writes { isFreeze := true } off size =
      .ok (s, c) ∧ Live s aid r a.bytes.length (miriInsertChildTopo tree t c) ∧
      s.frames = (miriRegisterProtectorOpt st fid aid c).frames := by
  have ready : Every (Ready a.bytes.length) (requested off size) := by
    unfold requested
    cases Nat.beq size 0 with
    | true => exact .nil
    | false => exact .cons ⟨.inl rfl,.inl rfl,bound⟩ .nil
  let ⟨s, result, safe, frames⟩ := prepare (outside := external)
    h tag fresh find live frame ready (.inl rfl) size
  refine ⟨s, ?_, safe, frames⟩
  rw [shared_retag _ _ _ _ _ _ _ _ _ ok, result]

/-- A reference-counted byte buffer starts with two interior-mutable
words, then has a frozen payload including any tail padding. -/
def bufferFacts (n : Nat) : MiriTypeFacts :=
  { isFreeze := false
    freezeSpans := [{offset := 0,size := 16,frozen := false}] ++
      (if Nat.beq (16 + n) 16 then [] else [{offset := 16,size := 16 + n - 16,frozen := true}]) }

private def interior : MiriLocState := ⟨.cell,false,.write⟩

private def bufferSpans (off n : Nat) : List MiriPreparedSpan :=
  [⟨off,16,.cell,interior⟩] ++ requested (off + 16) n

private theorem longer (n : Nat) : Nat.beq (16 + n.succ) 16 = false := by
  cases eq : Nat.beq (16 + n.succ) 16 with
  | false => rfl
  | true => exact False.elim (Nat.ne_of_gt (Nat.lt_add_of_pos_right
      (Nat.succ_pos n)) (Nat.eq_of_beq_eq_true eq))

private theorem normalize_buffer (n : Nat) :
    miriNormalizeFreezeSpans (16 + n) (bufferFacts n) = some (bufferFacts n).freezeSpans := by
  cases n with
  | zero => rfl
  | succ n =>
    have ne := longer n
    dsimp only [bufferFacts]
    rw [ne,Nat.add_sub_cancel_left]
    let spans : List MiriFreezeSpan := [⟨0,16,false⟩,⟨16,n.succ,true⟩]
    change (if true && Nat.beq (16 + n.succ) (16 + n.succ) then some spans else none) =
      some spans
    rw [nat_beq_refl]
    rfl

private theorem buffer_retag (m : MemoryState) (st : MiriTbState)
    (aid c t off n : Nat) (writes : Bool) :
    miriReborrowTagRanged m st none aid c t .shared false .default_ writes
      (bufferFacts n) off (16 + n) =
      match miriReborrowPrepared m st none aid c t (bufferSpans off n) interior (16 + n) with
      | .ok s => .ok (s,c)
      | .err s err => .err (s,c) err := by
  unfold miriReborrowTagRanged
  rw [normalize_buffer]
  cases n with
  | zero => rfl
  | succ n =>
    have ne := longer n
    unfold bufferFacts
    rw [ne,Nat.add_sub_cancel_left]
    rfl

/-- Borrowing the backing allocation validates a contiguous header
without reading its counters and performs a parent read for the payload. -/
theorem reborrow_buffer {n : Nat} (h : Live st aid r a.bytes.length tree) (tag : Known tree t)
    (fresh : ¬Known tree c) (bound : off + (16 + n) ≤ a.bytes.length)
    (find : findAllocation aid m.allocations = some a) (live : a.live = true) (writes : Bool) :
    ∃ s, miriReborrowTagRanged m st none aid c t .shared false .default_ writes
      (bufferFacts n) off (16 + n) = .ok (s,c) ∧
      Live s aid r a.bytes.length (miriInsertChildTopo tree t c) ∧ s.frames = st.frames := by
  have ready : Every (Ready a.bytes.length) (bufferSpans off n) := by
    rw [← Nat.add_assoc] at bound
    refine .cons ⟨.inr rfl,.inr rfl,Nat.le_trans (Nat.le_add_right _ _) bound⟩ ?_
    unfold requested
    cases Nat.beq n 0 with
    | true => exact .nil
    | false => exact .cons ⟨.inl rfl,.inl rfl,bound⟩ .nil
  let ⟨s,result,safe,frames⟩ := prepare (outside := interior) (fid := none)
    h tag fresh find live rfl ready (.inr rfl) (16 + n)
  refine ⟨s,?_,safe,frames⟩
  rw [buffer_retag,result]

end Anneal.MirWp.ReadTree

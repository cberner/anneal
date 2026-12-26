-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterSpillValues
import EditState
import EditWrite
import WriterRetire
import Init.Data.List.Lemmas

namespace EditSpill
open WriterSpill
open Trusted.MirAst Trusted.MirSemantics WriterHeap WriterRoots
open EditContext (Data)
open EditInput (Sources)
open EditState (Running Saved lastId)
open Spec (Bytes Entry)

variable {d : Data} {e : Sources} {page : Bytes} {locals : List Allocation}
  {s : StateTb} {x y : Heap} {lay : LayoutData} {bytes : List AllocByte}

private theorem last_ge_two (e : Sources) : 2 ≤ lastId e := by
  cases e <;> simp only [lastId] <;> decide

/-- Every stored tag belongs to an earlier allocation. -/
theorem clean (h : Running d e page s x locals) :
    ∀ u, u ∈ s.memTags → u.allocId ≠ s.mem.nextAllocId := by
  exact fun u mem => Nat.ne_of_lt (h.tags.below u mem).2

/-- Extend the list of stack temporaries without changing any prior
allocation or any of the protected receiver and argument tags. -/
theorem running (h : Running d e page s x locals)
    (ok : Valid (memory s.mem lay bytes) y)
    (branch : Fork (spill x s.mem.nextAllocId lay.size) y
      s.mem.nextAllocId .shared none) :
    Running d e page (state s x.next lay bytes) y
      (locals ++ [allocation s.mem.nextAllocId lay bytes]) := by
  have prior (j : Nat) (le : j ≤ lastId e) : y.path j = x.path j :=
    path_away branch (Nat.ne_of_gt (Nat.lt_of_le_of_lt le h.next))
  have saved : Saved e y := by
    have frames : y.tree.frames = x.tree.frames := branch.stack
    refine ⟨frames.trans h.frames, ?_, ?_, ?_⟩
    · rw [prior 2 (last_ge_two e)]
      exact h.builder
    · rw [prior 1 (Nat.le_trans (by decide) (last_ge_two e))]
      exact h.pageRoot
    · intro i lo hi
      rw [prior i hi]
      exact h.shared i lo hi
  refine ⟨⟨h.caller, ?_⟩, saved, h.stored, h.length,
    ⟨h.tags.page, fun u mem => ⟨(h.tags.below u mem).1,
      Nat.lt_succ_of_lt (h.tags.below u mem).2⟩⟩,
    Nat.lt_succ_of_lt h.next, ?_, ?_, ok⟩
  · let ⟨dead, old, allocs⟩ := h.allocs
    refine ⟨dead, old, ?_⟩
    dsimp only [state, memory]
    rw [allocs, List.append_assoc, List.append_assoc]
  · intro j gt
    exact (lookup_away (m := s.mem) (Nat.ne_of_lt gt) lay bytes).trans
      (h.free j (Nat.le_of_lt gt))
  · intro j gt
    exact fresh_away branch (h.fresh _ (Nat.le_refl _))
      (Nat.ne_of_lt gt) (h.fresh j (Nat.le_of_lt gt))

end EditSpill

namespace EditState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditInput LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open EditContext
open WriterEntry (byte slice)
open SharedEntry (seed)
open WriterRetire (deadMem)

variable {d : Data} {e : Sources} {page : Bytes} {s st : StateTb} {x y : Heap}
  {t u : Nat} {locals : List Allocation} {a : Allocation}

-- An immediate slot becomes indirect when Rust takes its address.
-- Retiring that slot uses the allocation root even if the expression
-- has also created shared references.
structure Held (x : Heap) (s : StateTb) (a : Allocation) (t : Nat) : Prop where
  lookup : findAllocation a.allocId s.mem.allocations = some a
  root : tbLookupRootTag a.allocId s.allocRootTags = some t
  writer : (x.path a.allocId).writer t

theorem Held.extend (h : Held x s a t) (g : Preserves x y) : Held y s a t :=
  ⟨h.lookup, h.root, g.writer _ _ h.writer⟩

theorem Held.update (h : Held x s a t) (ne : a.allocId ≠ 1)
    (g : Preserves (x.trim 1 u) (y.trim 1 u)) (page : Bytes) :
    Held y (EditState.update s page) a t := by
  have keep := g.writer a.allocId t
  rw [trim_away _ (Ne.symm ne), trim_away _ (Ne.symm ne)] at keep
  exact ⟨(WriterBytes.findOther ne _ _).trans h.lookup, h.root, keep h.writer⟩

def retired (a : Allocation) := {a with live := false}

noncomputable abbrev dispose (s : StateTb) (a : Allocation) :=
  {s with
    mem := deadMem s.mem a
    memTags := tbClearAllocTags a.allocId s.memTags}

private theorem pastRetired (live : a.live = true) (past : List Allocation)
    (dead : ∀ b, b ∈ past → b.live = false)
    (hit : findAllocation a.allocId (past ++ locals) = some a) :
    replaceAllocation (retired a) (past ++ locals) =
      past ++ replaceAllocation (retired a) locals := by
  induction past with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, findAllocation] at hit
    cases same : Nat.beq b.allocId a.allocId with
    | true =>
      rw [same] at hit
      cases hit
      have impossible := dead a (.head _)
      exact False.elim (Bool.noConfusion (live.symm.trans impossible))
    | false =>
      rw [same] at hit
      rw [List.cons_append, replaceAllocation, List.cons_append]
      rw [show Nat.beq b.allocId (retired a).allocId = false from same]
      exact congrArg (List.cons b) (ih (fun c h => dead c (.tail _ h)) hit)

theorem Image.disposeSlot (h : Image d e page s locals)
    (held : Held x s a t) (live : a.live = true) (outside : lastId e < a.allocId) :
    Image d e page (dispose s a)
      (replaceAllocation (retired a) locals) := by
  let ⟨past, dead, allocs⟩ := h.allocs
  refine ⟨h.caller, past, dead, ?_⟩
  have skip :
      findAllocation a.allocId s.mem.allocations =
        findAllocation a.allocId (past ++ locals) ∧
      (dispose s a).mem.allocations =
        (EditInput.caller page d.bs e).allocations ++
          replaceAllocation (retired a) (past ++ locals) := by
    have two : 2 < a.allocId := Nat.lt_of_le_of_lt
      (by cases e <;> simp only [lastId] <;> decide) outside
    have skip2 := SharedBorrow.beq_false (Nat.ne_of_lt two)
    have skip1 := SharedBorrow.beq_false
      (Nat.ne_of_lt (Nat.lt_trans (show 1 < 2 by decide) two))
    dsimp only [dispose, deadMem]
    rw [allocs]
    cases e with
    | none =>
      simp only [EditInput.caller, memory, extra, List.cons_append, List.nil_append,
        replaceAllocation, findAllocation, skip1, skip2]
      exact ⟨rfl, rfl⟩
    | one entry =>
      have skip3 : Nat.beq 3 a.allocId = false :=
        SharedBorrow.beq_false (Nat.ne_of_lt outside)
      simp only [EditInput.caller, memory, extra, List.cons_append, List.nil_append,
        replaceAllocation, findAllocation, skip1, skip2, skip3]
      exact ⟨rfl, rfl⟩
    | two k v =>
      have skip3 : Nat.beq 3 a.allocId = false :=
        SharedBorrow.beq_false (Nat.ne_of_lt (Nat.lt_trans (by decide : 3 < 4) outside))
      have skip4 := SharedBorrow.beq_false (Nat.ne_of_lt outside)
      simp only [EditInput.caller, memory, extra, inputs, List.cons_append,
        List.nil_append, replaceAllocation, findAllocation, skip1, skip2,
        skip3, skip4]
      exact ⟨rfl, rfl⟩
  rw [skip.2, pastRetired live past dead (skip.1.symm.trans held.lookup)]

theorem Running.collect (h : Running d e page s x locals)
    (gone : ∀ b, b ∈ locals → b.live = false) : Running d e page s x := by
  let ⟨past, dead, allocs⟩ := h.allocs
  have image : Image d e page s [] := by
    refine ⟨h.caller, past ++ locals, ?_, ?_⟩
    · intro b mem
      exact (List.mem_append.mp mem).elim (dead b) (gone b)
    · rw [List.append_nil]
      exact allocs
  exact ⟨image, h.toSaved, h.stored, h.length, h.tags, h.next, h.free,
    h.fresh, h.valid⟩

private theorem preserveTag {id : Nat} (gt : 2 < id) (tags : List MemPtrTag) :
    tbLookupMemTag 2 32 (tags.filter (fun m => !Nat.beq m.allocId id)) =
      tbLookupMemTag 2 32 tags := by
  induction tags with
  | nil => rfl
  | cons p tags ih =>
    rw [List.filter_cons]
    cases eq : Nat.beq p.allocId id with
    | true =>
      have same := Nat.eq_of_beq_eq_true eq
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, ih,
        tbLookupMemTag, same, SharedBorrow.beq_false (Nat.ne_of_gt gt)]
      rfl
    | false =>
      simp only [Bool.not_false, ite_true, tbLookupMemTag, ih]

theorem Running.disposeSlot (h : Running d e page s x locals)
    (held : Held x s a t) (live : a.live = true) (outside : lastId e < a.allocId)
    (ok : Valid (deadMem s.mem a) y) (keep : Preserves (x.trim a.allocId t) y) :
    Running d e page (dispose s a) y (replaceAllocation (retired a) locals) := by
  have first : 2 < a.allocId := Nat.lt_of_le_of_lt
    (by cases e <;> simp only [lastId] <;> decide) outside
  have saved : Saved e (x.trim a.allocId t) := by
    refine ⟨h.frames, ?_, ?_, ?_⟩
    · rw [trim_away _ (Nat.ne_of_gt first)]
      exact h.builder
    · rw [trim_away _ (Nat.ne_of_gt (Nat.lt_trans (by decide) first))]
      exact h.pageRoot
    · intro i lo hi
      rw [trim_away _ (Nat.ne_of_gt (Nat.lt_of_le_of_lt hi outside))]
      exact h.shared i lo hi
  refine ⟨h.toImage.disposeSlot held live outside, saved.extend keep,
    h.stored, h.length, ?_, h.next, ?_, fun i hi => keep.fresh i (h.fresh i hi),
    ok⟩
  · dsimp only [dispose, tbClearAllocTags]
    refine ⟨?_, ?_⟩
    · rw [preserveTag first, h.tags.page]
    · intro u mem
      exact h.tags.below u (List.mem_filter.mp mem).1
  · intro j hj
    have ne : a.allocId ≠ j := by
      intro eq
      have free := h.free j hj
      rw [← eq, held.lookup] at free
      cases free
    exact (WriterRetire.lookup_away held.lookup ne).trans (h.free j hj)

theorem Held.keepOther {b : Allocation} {v : Nat} (h : Held x s a t)
    (other : Held x s b v) (ne : b.allocId ≠ a.allocId)
    (g : Preserves (x.trim b.allocId v) y) : Held y (dispose s b) a t := by
  refine ⟨(WriterRetire.lookup_away other.lookup ne).trans h.lookup, h.root,
    g.writer _ _ ?_⟩
  rw [trim_away _ ne]
  exact h.writer

theorem Running.dead {p : Program} {mi : TbProgramMeta}
    {post : TerminalOut → Prop} {f : FrameTb} {rest : List FrameTb}
    {b : Body} {bb : BasicBlock} {i : Nat} {xs : Slots} {ts : TbTrace.Tags}
    (h : Running d e page s x locals) (held : Held x s a t)
    (live : a.live = true) (mutable : a.mutability = .mut)
    (outside : lastId e < a.allocId)
    (same : x.apply st = st) (mem : st.mem = s.mem)
    (roots : st.allocRootTags = s.allocRootTags) (head : st.frames = f :: rest)
    (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.storageDead i))
    (nonzero : Nat.beq i 0 = false)
    (slot : Trusted.MirSemantics.getElem? f.frame.locals i =
      some (.indirect ⟨a.allocId, 0⟩))
    (slots : Trusted.MirSemantics.setElem? f.frame.locals i .dead = some xs)
    (tags : Trusted.MirSemantics.setElem? f.localTags i .none = some ts)
    (next : ∀ y,
      Running d e page (dispose s a) y (replaceAllocation (retired a) locals) →
      Preserves (x.trim a.allocId t) y →
      Runs p mi post (advance f rest (y.apply (dispose st a)) xs ts)) :
    Runs p mi post st := by
  refine WriterRetire.storageDead same head body block stmt nonzero slot
    slots tags (mem.symm ▸ h.valid) (mem.symm ▸ held.lookup) live mutable
    held.writer (h.unlocked (.inr outside)) (roots.symm ▸ held.root) ?_
  intro y valid keep _ _ _
  rw [mem] at valid
  exact next y (h.disposeSlot held live outside valid keep) keep

-- A page write can spill its little-endian array, pass it to
-- copy_from_slice and retire the sole temporary before continuing.
theorem Running.collected (h : Running d e page s x
    (replaceAllocation (retired a) [a])) : Running d e page s x := by
  apply h.collect
  intro b hb
  rw [replaceAllocation, show Nat.beq a.allocId (retired a).allocId = true
    from Nat.beq_refl _] at hb
  rw [List.mem_singleton.mp hb]
  rfl

end EditState

namespace EditState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditInput LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open EditContext
open WriterEntry (byte slice)
open SharedEntry (seed)
open WriterRoots (spill)
open WriterSpill (allocation state pointer)
open LeafRecord (wordBytes)

variable {d : Data} {e : Sources} {page : Bytes} {locals : List Allocation}
  {s st : StateTb} {x y : Heap} {t n : Nat} {lay : LayoutData}
  {bytes : List AllocByte} {a : Allocation}

/-- Evidence supplied by taking the address of a local. -/
structure Promoted (d : Data) (e : Sources) (page : Bytes) (s : StateTb)
    (x : Heap) (locals : List Allocation) (lay : LayoutData)
    (bytes : List AllocByte) (y : Heap) : Prop where
  before : Running d e page s x locals
  valid : Valid (WriterSpill.memory s.mem lay bytes) y
  forked : Fork (spill x s.mem.nextAllocId lay.size) y
    s.mem.nextAllocId .shared none

theorem Promoted.running (p : Promoted d e page s x locals lay bytes y) :
    Running d e page (state s x.next lay bytes) y
      (locals ++ [allocation s.mem.nextAllocId lay bytes]) :=
  EditSpill.running p.before p.valid p.forked

theorem Promoted.held (p : Promoted d e page s x locals lay bytes y) :
    Held y (state s x.next lay bytes)
      (allocation s.mem.nextAllocId lay bytes) x.next :=
  ⟨WriterSpill.lookup (p.before.free _ (Nat.le_refl _)) lay bytes,
    WriterSpill.root_tag _ _ _ _, (WriterSpill.shared_path p.forked).1⟩

theorem Promoted.reader (p : Promoted d e page s x locals lay bytes y) :
    (y.path s.mem.nextAllocId).reader (x.next + 1) :=
  (WriterSpill.shared_path p.forked).2.2

theorem Promoted.other (p : Promoted d e page s x locals lay bytes y)
    (h : Held x s a t) (ne : s.mem.nextAllocId ≠ a.allocId) :
    Held y (state s x.next lay bytes) a t := by
  refine ⟨(WriterSpill.lookup_away (m := s.mem) ne lay bytes).trans h.lookup,
    (WriterSpill.root_away (s := s) ne _ _ _).trans h.root, ?_⟩
  rw [WriterSpill.path_away p.forked ne]
  exact h.writer

theorem Promoted.path (p : Promoted d e page s x locals lay bytes y) :
    y.path 1 = x.path 1 :=
  WriterSpill.path_away p.forked (Nat.ne_of_gt (Nat.lt_of_le_of_lt
    (by cases e <;> simp only [lastId] <;> decide) p.before.next))

theorem Promoted.owner (p : Promoted d e page s x locals lay bytes y)
    (h : Owner x t) : Owner y t := by
  refine ⟨⟨?_, fun u lock => ?_⟩, h.above⟩
  · rw [p.path]
    exact h.exclusive.1
  · rw [p.path]
    rw [show y.tree.frames = x.tree.frames from p.forked.stack] at lock
    exact h.exclusive.2 u lock

inductive Temporary : MirTy → Val → LayoutData → List AllocByte → Prop
  | word {n : Nat} (fit : n < 2 ^ 64) :
    Temporary usize (Spec.word n) ⟨8, 3⟩ (wordBytes n)
  | array {data : Bytes} {n : Nat} (len : data.length = n) :
    Temporary (.array byte n) (arrayVal data) ⟨n, 0⟩ (storage data)

variable {p : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {f : FrameTb} {rest : List FrameTb} {b : Body} {bb : BasicBlock} {i dst : Nat}
  {xs ys : Slots} {ts us : TbTrace.Tags} {ty : MirTy} {v : Val}

theorem Running.hold (h : Running d e page s x locals)
    (temp : Temporary ty v lay bytes)
    (same : x.apply st = st) (mem : st.mem = s.mem) (tags : st.memTags = s.memTags)
    (head : st.frames = f :: rest) (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (stmt : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      some (.assign ⟨dst, []⟩ (.ref .shared ⟨i, []⟩)))
    (dest : placeStaticTyV2 b.locals ⟨dst, []⟩ = some (.ref .shared ty))
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (typeAt : Trusted.MirSemantics.getElem? b.locals i = some ty)
    (valueAt : Trusted.MirSemantics.getElem? f.frame.locals i = some (slot v))
    (saved : Trusted.MirSemantics.setElem? f.frame.locals i
      (.indirect ⟨s.mem.nextAllocId, 0⟩) = some xs)
    (cleared : Trusted.MirSemantics.setElem? f.localTags i .none = some ts)
    (ok : checkValV2 (.ptr (pointer s.mem.nextAllocId)) (.ref .shared ty) = true)
    (putAt : put dst xs ts (.ptr (pointer s.mem.nextAllocId))
      (tag (x.next + 1)) = some (ys, us))
    (safe : checkAssignCopyHazardV2 b.locals f.frame.locals st.mem
      (.local dst) (.ref .shared ty) (.ref .shared ⟨i, []⟩) = .ok ())
    (next : ∀ y, Promoted d e page s x locals lay bytes y →
      Runs p mi post (advance f rest (y.apply (state st x.next lay bytes)) ys us)) :
    Runs p mi post st := by
  have step : ∃ y, evalRvalueTb {} (some dst) b.locals f.frame.locals
      f.localTags (x.apply st) (.ref .shared ty) (.ref .shared ⟨i, []⟩) [] =
        .ok (.ptr (pointer st.mem.nextAllocId), tag (x.next + 1), xs, ts,
          y.apply (state st x.next lay bytes)) ∧
      Valid (WriterSpill.memory st.mem lay bytes) y ∧
      Fork (spill x st.mem.nextAllocId lay.size) y st.mem.nextAllocId
        .shared none ∧ (y.path st.mem.nextAllocId).reader (x.next + 1) := by
    have clean : ∀ u, u ∈ st.memTags → u.allocId ≠ st.mem.nextAllocId := by
      rw [tags, mem]
      exact EditSpill.clean h
    have fresh := h.fresh _ (Nat.le_refl _)
    have missing := h.free _ (Nat.le_refl _)
    rw [← mem] at saved fresh missing
    have valid : Valid st.mem x := mem.symm ▸ h.valid
    cases temp with
    | word fit =>
      exact WriterSpill.refWord dst valid fresh missing clean typeAt
        valueAt fit saved cleared
    | array len =>
      exact WriterSpill.refArray dst valid fresh missing clean typeAt
        valueAt len saved cleared
  let ⟨y, rhs, valid, forked, _⟩ := step
  rw [same, mem, ← tm, ← vt] at rhs
  rw [mem] at valid forked
  exact TbTrace.assign head body block stmt dest rhs ok putAt safe
    (next y ⟨h, valid, forked⟩)

end EditState

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriterSpillValues
import RawState
import RawDispose

namespace RawSpill
open WriterSpill
open Trusted.MirAst Trusted.MirSemantics WriterHeap WriterRoots
open RawContext (Data)
open RawState (Running Saved lastId)
open Spec (Bytes Entry)

variable {d : Data} {e : Option Bytes} {page : Bytes} {locals : List Allocation}
  {s : StateTb} {x y : Heap} {lay : LayoutData} {bytes : List AllocByte}

private theorem last_ge_two (e : Option Bytes) : 2 ≤ lastId e := by
  cases e <;> simp only [lastId] <;> decide

/-- Only the builder's embedded page pointer has a stored tag. -/
theorem clean (h : Running d e page s x locals) :
    ∀ u, u ∈ s.memTags → u.allocId ≠ s.mem.nextAllocId := by
  rw [h.tags]
  intro u mem
  rw [List.mem_singleton.mp mem]
  exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (last_ge_two e) h.next)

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
    · intro a eq
      rw [prior 3 (by rw [eq, lastId] <;> decide)]
      exact h.key a eq
  refine ⟨⟨h.caller, ?_⟩, saved, h.stored, h.length, h.tags,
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

end RawSpill

namespace RawState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawInput LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open RawContext
open WriterEntry (byte slice)
open SharedEntry (seed)
open WriterRoots (spill)
open WriterSpill (allocation state pointer)
open LeafRecord (wordBytes)

variable {d : Data} {e : Option Bytes} {page : Bytes} {locals : List Allocation}
  {s st : StateTb} {x y : Heap} {t n : Nat} {lay : LayoutData}
  {bytes : List AllocByte} {a : Allocation}

/-- Evidence supplied by taking the address of a local. -/
structure Promoted (d : Data) (e : Option Bytes) (page : Bytes) (s : StateTb)
    (x : Heap) (locals : List Allocation) (lay : LayoutData)
    (bytes : List AllocByte) (y : Heap) : Prop where
  before : Running d e page s x locals
  valid : Valid (WriterSpill.memory s.mem lay bytes) y
  forked : Fork (spill x s.mem.nextAllocId lay.size) y
    s.mem.nextAllocId .shared none

theorem Promoted.running (p : Promoted d e page s x locals lay bytes y) :
    Running d e page (state s x.next lay bytes) y
      (locals ++ [allocation s.mem.nextAllocId lay bytes]) :=
  RawSpill.running p.before p.valid p.forked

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
      exact RawSpill.clean h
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

end RawState

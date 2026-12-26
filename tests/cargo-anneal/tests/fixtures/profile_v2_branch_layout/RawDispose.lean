-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawWrite
import WriterRetire
import Init.Data.List.Lemmas

namespace RawState
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawInput LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open RawContext
open WriterEntry (byte slice)
open SharedEntry (seed)
open WriterRetire (deadMem)

variable {d : Data} {e : Option Bytes} {page : Bytes} {s st : StateTb}
  {x y : Heap} {t u : Nat} {locals : List Allocation} {a : Allocation}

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
    Held y (RawState.update s page) a t := by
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

theorem Image.disposeSlot (h : Image d e page d.bs s locals)
    (held : Held x s a t) (live : a.live = true) (outside : lastId e < a.allocId) :
    Image d e page d.bs (dispose s a)
      (replaceAllocation (retired a) locals) := by
  let ⟨past, dead, allocs⟩ := h.allocs
  refine ⟨h.caller, past, dead, ?_⟩
  have skip :
      findAllocation a.allocId s.mem.allocations =
        findAllocation a.allocId (past ++ locals) ∧
      (dispose s a).mem.allocations =
        (RawInput.caller page d.bs e).allocations ++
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
      simp only [RawInput.caller, memory, extra, List.cons_append, List.nil_append,
        replaceAllocation, findAllocation, skip1, skip2]
      exact ⟨rfl, rfl⟩
    | some entry =>
      have skip3 : Nat.beq 3 a.allocId = false :=
        SharedBorrow.beq_false (Nat.ne_of_lt outside)
      simp only [RawInput.caller, memory, extra, List.cons_append, List.nil_append,
        replaceAllocation, findAllocation, skip1, skip2, skip3]
      exact ⟨rfl, rfl⟩
  rw [skip.2, pastRetired live past dead (skip.1.symm.trans held.lookup)]

theorem Running.collect (h : Running d e page s x locals)
    (gone : ∀ b, b ∈ locals → b.live = false) : Running d e page s x := by
  let ⟨past, dead, allocs⟩ := h.allocs
  have image : Image d e page d.bs s [] := by
    refine ⟨h.caller, past ++ locals, ?_, ?_⟩
    · intro b mem
      exact (List.mem_append.mp mem).elim (dead b) (gone b)
    · rw [List.append_nil]
      exact allocs
  exact ⟨image, h.toSaved, h.stored, h.length, h.tags, h.next, h.free,
    h.fresh, h.valid⟩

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
    · intro b eq
      subst e
      rw [trim_away _ (Nat.ne_of_gt outside)]
      exact h.key b rfl
  refine ⟨h.toImage.disposeSlot held live outside, saved.extend keep,
    h.stored, h.length, ?_, h.next, ?_, fun i hi => keep.fresh i (h.fresh i hi),
    ok⟩
  · dsimp only [dispose, tbClearAllocTags]
    rw [h.tags, List.filter_cons, SharedBorrow.beq_false (Nat.ne_of_lt first)]
    rfl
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

end RawState

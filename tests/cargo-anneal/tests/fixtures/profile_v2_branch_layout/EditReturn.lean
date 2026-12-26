-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditState

namespace EditReturn
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditContext EditState WriterHeap
open EditInput (Sources)
open SharedFrame (Stack)

variable {d : Data} {e : Sources} {page : Bytes} {s : StateTb} {x : Heap}

def post (out : CallerMemory) (o : TerminalOut) :=
  o = .returned ⟨.unit, out⟩

-- Only the page bytes may differ. The caller keeps its allocation order,
-- including empty source slices, and all stack spills are dead.
private theorem extract (image : Image d e page s []) (ls : Slots) :
    extractReturnMemoryV2 s.callerMem s.mem ls =
      EditInput.caller page d.bs e := by
  let ⟨_, dead, allocs⟩ := image.allocs
  rw [List.append_nil] at allocs
  refine (extractReturnMemoryV2_of_sub_or_dead ls ?_).trans ?_
  · rw [allocs, image.caller]
    intro a mem
    cases List.mem_append.mp mem with
    | inl own =>
      have callerId := mem_allocIdsOf own
      exact .inl callerId
    | inr old => exact .inr (dead a old)
  · rw [image.caller]
    cases e <;>
      dsimp only [extractCallerMemory, extractCallerAllocations,
        EditInput.caller, EditInput.extra, LeafInput.memory,
        LeafInput.inputs] <;>
      rw [allocs] <;> rfl

private theorem lockCases (e : Sources) :
    ∀ p ∈ locks e, (p.1 = 2 ∧ p.2 = receiverTag e) ∨
      (2 < p.1 ∧ p.1 ≤ lastId e ∧ p.2 = lastId e + (p.1 - 1)) := by
  cases e <;>
    simp only [locks, List.forall_mem_cons, receiverTag, lastId] <;> decide

private theorem exclusive (h : Running d e page s x) :
    Exclusive x 2 (receiverTag e) := by
  let ⟨_, shape⟩ := h.valid.shape h.ready.recordAlloc
  have writer : (x.path 2).writer (receiverTag e) := h.builder ▸ shape.tip
  refine ⟨writer, ?_⟩
  intro t lock
  rw [h.frames] at lock
  let ⟨f, mem, pair⟩ := lock
  rw [List.mem_singleton.mp mem] at pair
  cases lockCases e (2, t) pair with
  | inl recv =>
    rw [show t = receiverTag e from recv.2]
    exact ⟨writer, Nat.le_refl _⟩
  | inr src => exact False.elim (Nat.lt_irrefl 2 src.1)

-- Releasing the receiver protector can write, so discard its readers.
-- The other protectors are shared and cannot be writers on their paths.
private theorem release (h : Running d e page s x) :
    ∃ tree, miriExitCallFrame s.mem x.tree 1 = .ok tree := by
  let y := x.trim 2 (receiverTag e)
  have ok : Valid s.mem y := cut rules h.valid h.ready.recordAlloc (exclusive h)
  have access : ∀ i t, (i, t) ∈ locks e → (y.path i).writer t →
      ∀ u, ¬ (y.path i).reader u := by
    intro i t mem writer
    cases lockCases e (i, t) mem with
    | inl recv =>
      unfold y
      rw [show i = 2 from recv.1, trim_at]
      exact fun _ bad => bad
    | inr src =>
      let ⟨lo, hi, tagEq⟩ := src
      have lock : Protects x.tree.frames i t := by
        rw [h.frames]
        exact ⟨_, .head _, mem⟩
      let ⟨⟨_, found⟩, _⟩ := h.valid.locks i t lock
      let ⟨_, shape⟩ := h.valid.shape found
      unfold y at writer
      rw [trim_away _ (Nat.ne_of_lt lo),
        show t = lastId e + (i - 1) from tagEq] at writer
      exact False.elim (shape.separate _ writer (h.shared i lo hi))
  let ⟨tree, exit, _⟩ :=
    WriterExit.exit rules ok h.frames (fun _ f => nomatch f) access
  exact ⟨tree, exit⟩

/-- Execute the entry frame's unit return after retiring all stack spills.
The caller receives the edited page, original receiver and source slices. -/
theorem finish {p : Program} {mi : TbProgramMeta}
    {fn pc stmt : Nat} {b : Body} {bb : BasicBlock}
    {ls : Slots} {ts : TbTrace.Tags}
    (h : Running d e page s x)
    (body : Trusted.MirSemantics.getElem? p.bodies fn = some b)
    (retTy : Trusted.MirSemantics.getElem? b.locals 0 = some .unit)
    (tm : lookupBodyTbMeta fn b.tbMeta mi.bodyMeta = {})
    (vt : b.vtables = [])
    (block : Trusted.MirSemantics.getElem? b.basicBlocks pc = some bb)
    (atEnd : stmt = bb.statements.length)
    (term : bb.terminator = .return_) (ordinary : bb.cleanup = false)
    (value : Trusted.MirSemantics.getElem? ls 0 = some (slot .unit))
    (tags : Trusted.MirSemantics.getElem? ts 0 = some .none)
    (clean : ∀ z, tbRetireSlots z ls = .ok z) :
    Runs (entryProgForBody p fn) mi (post (EditInput.caller page d.bs e))
      (atFrame s {id := 1} x fn pc stmt ls ts) := by
  let ⟨tree, exit⟩ := release h
  let f := Stack.frame {id := 1} fn pc stmt ls ts
  let st := {s with frames := [f]}
  let out := {x.apply st with tbState := tree}
  have close : tbExitFrameAndClean (x.apply st) 1 ls = .ok out := by
    dsimp only [tbExitFrameAndClean, Heap.apply, st]
    rw [exit]
    exact clean out
  have last := SharedFinish.lastStep (p := entryProgForBody p fn) (mi := mi)
    (st := x.apply st) (f := f) (b := b) (out := out) (tv' := .none)
    rfl body block atEnd term ordinary retTy value tags close tm vt
    (extract h.toImage ls) rfl rfl rfl rfl rfl rfl
  exact .done last rfl

end EditReturn

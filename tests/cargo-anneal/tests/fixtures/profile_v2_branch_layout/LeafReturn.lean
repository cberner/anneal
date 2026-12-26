-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafStart

namespace LeafReturn
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart

variable {d : Data} {e : Option Entry} {page : Bytes} {bs : List AllocByte}
  {s : StateTb} {x : Heap}

private theorem discard {retired : List Allocation}
    (dead : ∀ a, a ∈ retired → a.live = false) (caller frame : List Nat) :
    calleeLiveAllocations caller frame retired = [] := by
  induction retired with
  | nil => rfl
  | cons a rest ih =>
    rw [calleeLiveAllocations, dead a (.head _)]
    exact ih fun b hb => dead b (.tail _ hb)

-- Callee stack spills must all be dead. No extra live heap buffer can
-- escape, even when a caller-visible slot is empty.
theorem extract (image : Image d e page bs s []) (ls : Slots) :
    extractReturnMemoryV2 s.callerMem s.mem ls = cm e page bs := by
  let ⟨dead, retired, allocs⟩ := image.allocs
  rw [List.append_nil] at allocs
  have caller : extractCallerMemory s.callerMem s.mem = cm e page bs := by
    rw [image.caller]
    cases e with
    | none =>
      dsimp only [extractCallerMemory, extractCallerAllocations, cm, memory,
        args]
      rw [image.receiver, image.backing]
      rfl
    | some a =>
      dsimp only [extractCallerMemory, extractCallerAllocations, cm, memory,
        args, inputs]
      rw [image.receiver, image.backing, image.keyAlloc, image.valueAlloc]
      rfl
  have rest : calleeLiveAllocations (allocIdsOf s.callerMem.allocations)
      (frameLocalAllocIds ls) s.mem.allocations = [] := by
    rw [allocs, image.caller]
    cases e <;> exact discard retired _ _
  unfold extractReturnMemoryV2
  rw [caller, rest, List.append_nil]

private theorem release (image : Image d e page bs s []) (saved : Saved e x)
    (valid : Valid s.mem x) (len : bs.length = 72) :
    ∃ tree, miriExitCallFrame s.mem x.tree 1 = .ok tree := by
  have found : Found s.mem 2 72 :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans image.receiver, rfl, len⟩
  let y := x.trim 2 (receiverTag e)
  have ok : Valid s.mem y := cut rules valid found (saved.exclusive valid found)
  have clean : ∀ t, ¬ (y.path 2).reader t := by
    unfold y
    rw [trim_at]
    exact fun _ bad => bad
  have access : ∀ i t, (i, t) ∈ locks e → (y.path i).writer t →
      ∀ u, ¬ (y.path i).reader u := by
    intro i t mem writer
    cases e with
    | none =>
      cases List.mem_singleton.mp mem
      exact clean
    | some a =>
      change (i, t) ∈ [(2, 5), (3, 6), (4, 7)] at mem
      cases mem with
      | head => exact clean
      | tail _ rest =>
        cases rest with
        | head =>
          let ⟨_, shape⟩ := valid.shape (show Found s.mem 3 a.1.length from
            ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans image.keyAlloc,
              rfl, List.length_map _⟩)
          unfold y at writer
          rw [trim_away _ (show 2 ≠ 3 by decide)] at writer
          exact False.elim (shape.separate _ writer (saved.key a rfl))
        | tail _ final =>
          cases List.mem_singleton.mp final
          let ⟨_, shape⟩ := valid.shape (show Found s.mem 4 a.2.length from
            ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans image.valueAlloc,
              rfl, List.length_map _⟩)
          unfold y at writer
          rw [trim_away _ (show 2 ≠ 4 by decide)] at writer
          exact False.elim (shape.separate _ writer (saved.value a rfl))
  let ⟨tree, exit, _⟩ :=
    WriterExit.exit rules ok saved.frames (fun _ f => nomatch f) access
  exact ⟨tree, exit⟩

theorem finish {fn pc stmt : Nat} {b : Body} {bb : BasicBlock}
    {ls : Slots} {ts : TbTrace.Tags}
    (image : Image d e page bs s []) (saved : Saved e x)
    (valid : Valid s.mem x) (len : bs.length = 72)
    (body : Trusted.MirSemantics.getElem? program.bodies fn = some b)
    (retTy : Trusted.MirSemantics.getElem? b.locals 0 = some .unit)
    (tm : lookupBodyTbMeta fn b.tbMeta tbProgramMeta.bodyMeta = {})
    (vt : b.vtables = [])
    (block : Trusted.MirSemantics.getElem? b.basicBlocks pc = some bb)
    (atEnd : stmt = bb.statements.length)
    (term : bb.terminator = .return_) (ordinary : bb.cleanup = false)
    (value : Trusted.MirSemantics.getElem? ls 0 = some (slot .unit))
    (tags : Trusted.MirSemantics.getElem? ts 0 = some .none)
    (clean : ∀ z, tbRetireSlots z ls = .ok z) :
    Runs (api fn) tbProgramMeta (post (cm e page bs))
      (atFrame s {id := 1} x fn pc stmt ls ts) := by
  let ⟨tree, exit⟩ := release image saved valid len
  let f := Stack.frame {id := 1} fn pc stmt ls ts
  let st := {s with frames := [f]}
  let out := {x.apply st with tbState := tree}
  have close : tbExitFrameAndClean (x.apply st) f.frameId ls = .ok out := by
    rw [show f.frameId = 1 from rfl]
    dsimp only [tbExitFrameAndClean, Heap.apply, st]
    rw [exit]
    dsimp only
    rw [clean]
    rfl
  have last := SharedFinish.lastStep (p := api fn) (mi := tbProgramMeta)
    (st := x.apply st) (f := f) (b := b) (out := out) (tv' := .none)
    rfl body block atEnd term ordinary retTy value tags close tm vt
    (extract image ls) rfl rfl rfl rfl rfl rfl
  exact .done last rfl

end LeafReturn

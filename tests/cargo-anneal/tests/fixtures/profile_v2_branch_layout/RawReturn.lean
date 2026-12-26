-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawState

namespace RawExit
open Trusted.MirAst Trusted.MirSemantics Spec RawContext RawState WriterHeap
open SharedHeap (Found)

-- Releasing the receiver can write through its protector. Trim its readers
-- while preserving the shared key and the paths needed to retire spills.
theorem release {d : Data} {e : Option Bytes} {page : Bytes}
    {bs : List AllocByte} {s : StateTb} {x : Heap} {locals : List Allocation}
    (image : Image d e page bs s locals) (saved : Saved e x)
    (valid : Valid s.mem x) (len : bs.length = d.kind.size) :
    ∃ tree : MiriTbState, miriExitCallFrame s.mem x.tree 1 = .ok tree ∧
      tree.frames = [] ∧ Valid s.mem {x.trim 2 (receiverTag e) with tree} := by
  have found : Found s.mem 2 d.kind.size :=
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
      change (i, t) ∈ [(2, 4), (3, 5)] at mem
      cases mem with
      | head => exact clean
      | tail _ rest =>
        cases List.mem_singleton.mp rest
        have key : Found s.mem 3 a.length :=
          ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans image.keyAlloc,
            rfl, List.length_map _⟩
        let ⟨_, shape⟩ := valid.shape key
        unfold y at writer
        rw [trim_away _ (show 2 ≠ 3 by decide)] at writer
        exact False.elim (shape.separate _ writer (saved.key a rfl))
  let ⟨tree, exit, popped, after, _⟩ :=
    WriterExit.exit rules ok saved.frames (fun _ f => nomatch f) access
  exact ⟨tree, exit, popped, after⟩

end RawExit

namespace RawReturn
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawContext RawState WriterHeap
open SharedHeap (Found)
open SharedFrame (Stack)

variable {d : Data} {e : Option Bytes} {page : Bytes} {bs : List AllocByte}
  {s : StateTb} {x : Heap}

def post (out : CallerMemory) (o : TerminalOut) :=
  o = .returned ⟨.unit, out⟩

private theorem discardRetired {retired : List Allocation}
    (dead : ∀ a, a ∈ retired → a.live = false) (caller frame : List Nat) :
    calleeLiveAllocations caller frame retired = [] := by
  induction retired with
  | nil => rfl
  | cons a rest ih =>
    rw [calleeLiveAllocations, dead a (.head _)]
    exact ih fun b hb => dead b (.tail _ hb)

-- The entry image fixes the allocation order. The page and receiver
-- come from the final heap, and retired temporaries contribute no bytes.
theorem extract (image : Image d e page bs s []) (ls : Slots) :
    extractReturnMemoryV2 s.callerMem s.mem ls = RawInput.caller page bs e := by
  let ⟨_, dead, allocs⟩ := image.allocs
  rw [List.append_nil] at allocs
  have projected : extractCallerMemory s.callerMem s.mem =
      RawInput.caller page bs e := by
    rw [image.caller]
    dsimp only [extractCallerMemory, extractCallerAllocations, RawInput.caller,
      LeafInput.memory]
    rw [image.receiver, image.backing]
    cases e with
    | none => rfl
    | some a =>
      dsimp only [RawInput.extra, extractCallerAllocations]
      rw [image.keyAlloc]
      rfl
  have rest : calleeLiveAllocations (allocIdsOf s.callerMem.allocations)
      (frameLocalAllocIds ls) s.mem.allocations = [] := by
    rw [allocs, image.caller]
    cases e <;> exact discardRetired dead _ _
  unfold extractReturnMemoryV2
  rw [projected, rest, List.append_nil]

theorem finish {fn pc stmt : Nat} {b : Body} {bb : BasicBlock}
    {ls : Slots} {ts : TbTrace.Tags}
    (image : Image d e page bs s []) (saved : Saved e x)
    (valid : Valid s.mem x) (len : bs.length = d.kind.size)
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
    Runs (api fn) tbProgramMeta (post (RawInput.caller page bs e))
      (atFrame s {id := 1} x fn pc stmt ls ts) := by
  let ⟨tree, exit, _⟩ := RawExit.release image saved valid len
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

end RawReturn

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.MirSymExec.V2.Program.Borrow
public import Anneal.MirSymExec.V2.SoundnessOperand

public section

/-!
# Reading back a shared stack slot

Discharge the ordinary `*reference` path for a local promoted to the stack.
The copy checks both the reference slot and the load from the resulting
memory, even though the executor already has a proposed value.
-/

namespace Anneal.MirSymExec.V2.ProgramExec

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

open Anneal.MirSymExec.V2

theorem readable_int {sv : ScalarVal} {w : IntWidth} {s : Bool}
    (h : checkValV2 (.scalar sv) (.int w s) = true) :
    Readable (.int w s) (.scalar sv) (intLayout w) := by
  refine ⟨⟨rfl, by cases w <;> rfl, ?_⟩, rfl, rfl, rfl, rfl, ?_⟩
  · let ⟨bs, he, hl, hd⟩ := decodeValV2_encodeValV2_int h
    exact ⟨bs, he, by rw [hl]; cases w <;> rfl, hd⟩
  · intro m id
    rfl

theorem readable_bool (v : Bool) :
    Readable .bool (.bool v) ⟨1, 0⟩ := by
  refine ⟨⟨rfl, rfl, decodeValV2_encodeValV2_bool v⟩, rfl, rfl, rfl, rfl, ?_⟩
  intro m id
  rfl

theorem read_copy {b : Body} {ls : List LocalSlot} {m : MemoryState}
    {ty : MirTy} {v : Val} {l : LayoutData} {id : LocalId}
    (hf : Fresh m) (h : Readable ty v l)
    (heq : MirTy.beq ty ty = true)
    (ht : Trusted.MirSemantics.getElem? b.locals id = some (.ref .shared ty))
    (hs : Trusted.MirSemantics.getElem? ls id =
      some (.immediate (some (.ptr (pointer m))))) :
    evalRvalueV2 b.locals ls (spill m ty v l) ty
      (.use (.copy ⟨id, [.deref]⟩)) b.vtables =
      .ok (v, ls, spill m ty v l) := by
  have hsimple := h.2.1
  have hu : isUnsizedTy ty = false := by cases ty <;> cases hsimple <;> rfl
  have hn : isRefTy ty = false := by cases ty <;> cases hsimple <;> rfl
  have hr : readMemPtrV2 (spill m ty v l) ty (pointer m) = .ok v := by
    rw [readMemPtrV2_eval_some_nonRef hu h.1.1 hn
      (show (pointer m).allocId = some m.nextAllocId from rfl)]
    change (match loadIndirectV2 (spill m ty v l) ty (address m) with
      | .error k => Except.error k
      | .ok none => .error .undefined
      | .ok (some val) => .ok val) = _
    rw [load_fresh hf h.1]
  have hp := readMemPtrV2_to_readPlaceV2_deref (isRef := true)
    (reqMut := .shared) ht hs hr
  dsimp only [evalRvalueV2, evalOperandToSlotV2]
  rw [hp]
  dsimp only
  rw [heq]
  rfl

end Anneal.MirSymExec.V2.ProgramExec

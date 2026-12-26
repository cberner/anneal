-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawContext
import WriterFrame

namespace RawPure
open Trusted.MirAst Trusted.MirSemantics TbTrace RawContext RawMir
open SharedHeap hiding Valid
open SharedFrame (Stack)
open SharedUse (usize)
open WriterHeap

variable {root fn pc stmt dst target : Nat} {s : StateTb} {c : Stack} {x : Heap}
  {postcond : TerminalOut → Prop} {b : Body} {bb : BasicBlock} {ls ls' : Slots}
  {ts ts' : TbTrace.Tags} {old : Option Val}

-- These calls consume a frame ID but register no protectors. Each constant
-- assignment leaves the callee's heap unchanged at the return terminator.
private theorem run {idx : Nat} {callee : Body} {ty : MirTy} {v : Val}
    (valid : Valid s.mem x)
    (body : Trusted.MirSemantics.getElem? program.bodies fn = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks pc = some bb)
    (last : stmt = bb.statements.length)
    (term : bb.terminator = .call idx [] ⟨dst, []⟩ (some target) .unreachable)
    (dest : Trusted.MirSemantics.getElem? b.locals dst = some ty)
    (live : Trusted.MirSemantics.getElem? ls dst = some (.immediate old))
    (saved : put dst ls ts v .none = some (ls', ts'))
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs (api root) tbProgramMeta postcond
        (atFrame s c y fn target 0 ls' ts'))
    (lookup : Trusted.MirSemantics.getElem? program.bodies idx = some callee)
    (admitted : bodyCallAdmittedTb callee = true)
    (raw : bodyHasRawPtrLocalTb callee = false)
    (heap : callee.locals.any tyHasHeapHandleTb = false)
    (vt : callee.vtables = [])
    (ret : Trusted.MirSemantics.getElem? callee.locals 0 = some ty)
    (same : MirTy.beq ty ty = true)
    (metadata : callee.tbMeta = {})
    (params : (callee.locals.drop 1).take callee.argumentCount = [])
    (plain : SharedReturn.Plain ty v)
    (execute : ∀ stack,
      SharedReturn.AtReturn (api root) tbProgramMeta postcond s stack
        (loans (beginHeap x)) idx callee v .none →
      Runs (api root) tbProgramMeta postcond
        (first s stack (beginHeap x) idx callee [] [])) :
    Runs (api root) tbProgramMeta postcond
      (atFrame s c x fn pc stmt ls ts) := by
  let caller := c.frame fn pc stmt ls ts
  let y := beginHeap x
  let ⟨start, good⟩ := beginFrame valid
  have direct : localIsIndirectV2 ls dst = false := by
    rw [localIsIndirectV2, live]
  refine .step (SharedCall.dispatch (x := loans x) (y := loans y)
    (f := caller) (rest := c.rest) (actuals := []) (before := [])
    (after := []) (xs := ls) (ts := ts) (callerBody := b)
    rfl rfl body block last term rfl direct dest lookup admitted raw heap
    rfl vt ret same rfl live metadata params rfl rfl rfl rfl rfl start rfl) ?_
  refine execute ⟨x.frame, some ⟨dst, []⟩, some target, caller :: c.rest⟩ ?_
  refine SharedReturn.transfer (x := loans x) (w := loans y)
    (caller := caller) (callerBody := b)
    rfl lookup ret metadata plain.typed (plain.valid _) (plain.spans _)
    (plain.owned _) body block last term rfl dest ?_
  let ⟨tree, exit, frames, ok, fresh⟩ :=
    WriterExit.exit (x := y) (tags := []) rules good rfl valid.frames
      (fun _ _ hp => nomatch hp)
  let z := {y with tree}
  have kept : Preserves x z :=
    ⟨frames, Nat.le_succ _, fun _ => rfl, fun _ _ w => w,
      fun _ _ r => r, fresh⟩
  exact ⟨loans z, exit, rfl, rfl, fun st _ =>
    ⟨loans z, .none, ls', ts', plain.reborrow _ _, saved, next z ok kept⟩⟩

/-- Execute `PageNumber::serialized_size` at the caller's terminator.

After the last `StorageLive` in block 9 of `write_first_page`, use
`refine RawPure.size (c := {id := 1}) valid rfl rfl rfl rfl rfl rfl rfl ?_`.
The continuation starts at block 10 with `Spec.word 8` in local 36. -/
theorem size (valid : Valid s.mem x)
    (body : Trusted.MirSemantics.getElem? program.bodies fn = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks pc = some bb)
    (last : stmt = bb.statements.length)
    (term : bb.terminator = .call 5 [] ⟨dst, []⟩ (some target) .unreachable)
    (dest : Trusted.MirSemantics.getElem? b.locals dst = some usize)
    (live : Trusted.MirSemantics.getElem? ls dst = some (.immediate old))
    (saved : put dst ls ts (Spec.word 8) .none = some (ls', ts'))
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs (api root) tbProgramMeta postcond
        (atFrame s c y fn target 0 ls' ts')) :
    Runs (api root) tbProgramMeta postcond
      (atFrame s c x fn pc stmt ls ts) := by
  refine run (callee := body_5) valid body block last term dest live saved next
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (SharedReturn.Plain.word (by decide)) ?_
  intro stack resume
  refine steps 1 rfl ?_
  exact resume 0 1 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

/-- Execute the captured `panicking` call in the branch builder's drop path. -/
theorem panicking (valid : Valid s.mem x)
    (body : Trusted.MirSemantics.getElem? program.bodies fn = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks pc = some bb)
    (last : stmt = bb.statements.length)
    (term : bb.terminator = .call 9 [] ⟨dst, []⟩ (some target) .unreachable)
    (dest : Trusted.MirSemantics.getElem? b.locals dst = some .bool)
    (live : Trusted.MirSemantics.getElem? ls dst = some (.immediate old))
    (saved : put dst ls ts (.bool false) .none = some (ls', ts'))
    (next : ∀ y, Valid s.mem y → Preserves x y →
      Runs (api root) tbProgramMeta postcond
        (atFrame s c y fn target 0 ls' ts')) :
    Runs (api root) tbProgramMeta postcond
      (atFrame s c x fn pc stmt ls ts) := by
  refine run (callee := body_9) valid body block last term dest live saved next
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ => rfl⟩ ?_
  intro stack resume
  refine steps 1 rfl ?_
  exact resume 0 1 _ _ _ rfl rfl rfl rfl rfl rfl (fun _ => rfl)

end RawPure

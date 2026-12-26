-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedFrame
import Spec
import Anneal.MirWp.V2StepShield

namespace SharedReturn
open SharedHeap Trusted.MirAst Trusted.MirSemantics TbTrace Anneal.MirWp

-- Both kinds of return check the value after releasing the protector.
-- An aggregate can carry a structured tag even when no field is a
-- reference. Reborrowing preserves that tag and the entire machine state.
structure Plain (ty : MirTy) (v : Val) : Prop where
  typed : checkValV2 v ty = true
  valid : ∀ m, entryRefsValidTb {} m 0 [ty] [v] [] = true
  spans : ∀ m,
    spansPairwiseDisjoint (tbEntryValueSpans {} m 0 [ty] [v] []) = true
  owned : ∀ m, tbReturnOwnedTreeOk [] m ty v = true
  reborrow : ∀ st tv, tbReborrowVal st none .default_ false ty v tv {} none
    [] [] = .ok (st, tv)
  rodata : ∀ cm m, hasEscapingRodataPtr cm m ty v = false
  stay : ∀ cm, refsStayInCallerMem cm ty v = true

namespace Plain
open SharedUse

theorem word {n : Nat} (small : n < 18446744073709551616) :
    Plain usize (Spec.word n) :=
  ⟨checkValV2_int_iff.mpr ⟨_, rfl, truncateBits_ofNat_of_lt .isize small⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ => rfl⟩

theorem someWord {n : Nat} (small : n < 18446744073709551616) :
    Plain opt (.optionVal (some (Spec.word n))) :=
  ⟨(word small).typed, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem noneWord : Plain opt (.optionVal none) := by
  exact ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

end Plain

variable {prog : Program} {mi : TbProgramMeta} {post : TerminalOut → Prop}
  {s : StateTb} {x y : Loans} {id size calleeIdx dst target : Nat}
  {callee callerBody : Body} {caller : FrameTb} {rest : List FrameTb}
  {callerBb : BasicBlock} {args : List Operand} {aa : UnwindAction} {ty : MirTy}
  {v : Val} {tv : TbTagVal} {ys : Slots} {us : TbTrace.Tags}

-- Once a callee reaches return, transferring the result needs no
-- assumptions on the paths in its borrow trees. Both read-only and
-- mutable callers supply the transition that releases the protector.
def AtReturn (prog : Program) (mi : TbProgramMeta) (post : TerminalOut → Prop)
    (s : StateTb) (c : SharedFrame.Stack) (y : Loans) (fn : Nat) (b : Body)
    (v : Val) (tv : TbTagVal) : Prop :=
  ∀ block stmt ls ts bb,
    Trusted.MirSemantics.getElem? b.basicBlocks block = some bb →
    stmt = bb.statements.length → bb.terminator = .return_ →
    bb.cleanup = false →
    Trusted.MirSemantics.getElem? ls 0 = some (slot v) →
    Trusted.MirSemantics.getElem? ts 0 = some tv →
    (∀ z, tbRetireSlots z ls = .ok z) →
    Runs prog mi post (SharedFrame.atFrame s c y fn block stmt ls ts)

-- A return may release several protectors and then reborrow pointers
-- embedded in the result. The continuation gets the tags after reborrowing.
theorem transfer {w : Loans}
    (vt : prog.vtables = [])
    (body : Trusted.MirSemantics.getElem? prog.bodies calleeIdx = some callee)
    (retTy : Trusted.MirSemantics.getElem? callee.locals 0 = some ty)
    (metadata : lookupBodyTbMeta calleeIdx callee.tbMeta mi.bodyMeta = {})
    (typed : checkValV2 v ty = true)
    (refs : entryRefsValidTb {} s.mem 0 [ty] [v] [] = true)
    (spans : spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 0 [ty] [v] []) =
      true)
    (owned : tbReturnOwnedTreeOk [] s.mem ty v = true)
    (parent : activeFrameBody prog caller.frame = some callerBody)
    (block : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.frame.blockIdx = some callerBb)
    (last : caller.frame.stmtIdx = callerBb.statements.length)
    (term : callerBb.terminator = .call calleeIdx args ⟨dst, []⟩
      (some target) aa)
    (pending : caller.pending = none)
    (dest : Trusted.MirSemantics.getElem? callerBody.locals dst = some ty)
    (next :
      ∃ z : Loans, miriExitCallFrame s.mem w.tree x.frame = .ok z.tree ∧
        z.frame = w.frame ∧ z.next = w.next ∧
        ∀ st : StateTb, st.mem = s.mem →
          ∃ u : Loans, ∃ tag' ys us,
            tbReborrowVal (z.apply st) none .default_ false ty v tv {} none
                [] [] = .ok (u.apply st, tag') ∧
            put dst caller.frame.locals caller.localTags v tag' =
              some (ys, us) ∧
            Runs prog mi post (jump caller rest (u.apply s) target ys us)) :
    AtReturn prog mi post s
      ⟨x.frame, some ⟨dst, []⟩, some target, caller :: rest⟩
      w calleeIdx callee v tv := by
  intro pc stmt ls ts bb atBlock atEnd ret clean val tag retire
  let ⟨z, exit, frame, fresh, cont⟩ := next
  let c : SharedFrame.Stack :=
    ⟨x.frame, some ⟨dst, []⟩, some target, caller :: rest⟩
  let f := c.frame calleeIdx pc stmt ls ts
  let st := SharedFrame.atFrame s c w calleeIdx pc stmt ls ts
  let out := SharedFrame.atFrame s c z calleeIdx pc stmt ls ts
  have pop : tbExitFrameAndClean st x.frame ls = .ok out := by
    dsimp only [tbExitFrameAndClean, st, out, SharedFrame.atFrame, Loans.apply]
    rw [exit]
    dsimp only
    rw [retire, frame, fresh]
  let ⟨u, tag', locals, tags, step', saved, proceed⟩ := cont st rfl
  have transfer : tbReborrowVal out none .default_ false ty v tv {} none
      [] [] = .ok (u.apply st, tag') := step'
  have mem : out.mem = s.mem := rfl
  refine .step ?_ proceed
  have step : evalReturnToCallerTb mi prog callee bb f caller rest st =
      .step (jump caller rest (u.apply s) target locals tags) := by
    simp only [evalReturnToCallerTb, clean, ite_bool_false (b := false) rfl,
      retTy, tbReadRetLocal, f, c, SharedFrame.Stack.frame, FrameTb.mk,
      val, slot, tag, Option.getD, pop, metadata, vt, mem, refs, spans,
      owned, Bool.not_true, Bool.or_self, lookupLocalFacts,
      lookupPointeeSize, transfer, parent, block, dest, last,
      Nat.beq_refl, List.isEmpty, pending, term, writePlaceTb,
      resolvePlaceDestTb, put_sound typed saved, jump]
    rfl
  have head : st.frames = f :: caller :: rest := rfl
  have calleeBody : activeFrameBody prog f.frame = some callee := body
  have calleeBlock : Trusted.MirSemantics.getElem? callee.basicBlocks
      f.frame.blockIdx = some bb := atBlock
  have lastStmt : f.frame.stmtIdx = bb.statements.length := atEnd
  change evalStepTbWith prog mi 0 st = _
  simp only [evalStepTbWith, evalStepTbWithState, head, calleeBody, calleeBlock,
    lastStmt, getElem?_length_none, Nat.beq_refl, ite_prop_true True.intro,
    ret, step]

theorem deliver
    (vt : prog.vtables = [])
    (body : Trusted.MirSemantics.getElem? prog.bodies calleeIdx = some callee)
    (retTy : Trusted.MirSemantics.getElem? callee.locals 0 = some ty)
    (metadata : lookupBodyTbMeta calleeIdx callee.tbMeta mi.bodyMeta = {})
    (typed : checkValV2 v ty = true)
    (refs : entryRefsValidTb {} s.mem 0 [ty] [v] [] = true)
    (spans : spansPairwiseDisjoint (tbEntryValueSpans {} s.mem 0 [ty] [v] []) =
      true)
    (owned : tbReturnOwnedTreeOk [] s.mem ty v = true)
    (parent : activeFrameBody prog caller.frame = some callerBody)
    (block : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.frame.blockIdx = some callerBb)
    (last : caller.frame.stmtIdx = callerBb.statements.length)
    (term : callerBb.terminator = .call calleeIdx args ⟨dst, []⟩
      (some target) aa)
    (pending : caller.pending = none)
    (dest : Trusted.MirSemantics.getElem? callerBody.locals dst = some ty)
    (next : ∀ w, Valid s.mem w → Extends y w →
      ∃ z : Loans, miriExitCallFrame s.mem w.tree x.frame = .ok z.tree ∧
        z.frame = w.frame ∧ z.next = w.next ∧
        ∀ st : StateTb, st.mem = s.mem →
          ∃ u : Loans, ∃ tag' ys us,
            tbReborrowVal (z.apply st) none .default_ false ty v tv {} none
                [] [] = .ok (u.apply st, tag') ∧
            put dst caller.frame.locals caller.localTags v tag' =
              some (ys, us) ∧
            Runs prog mi post (jump caller rest (u.apply s) target ys us)) :
    SharedFrame.Resume prog mi post s
      ⟨x.frame, some ⟨dst, []⟩, some target, caller :: rest⟩
      y calleeIdx callee v tv := by
  intro w hw grows
  exact transfer (x := x) vt body retTy metadata typed refs spans owned parent
    block last term pending dest (next w hw grows)

/-- An ordinary call resumes with the callee's result in an immediate
slot. The continuation can use every tag known before the call. -/
theorem resume (rules : Rules) (valid : Valid s.mem x)
    (active : Active x y id) (found : Found s.mem id size)
    (vt : prog.vtables = [])
    (body : Trusted.MirSemantics.getElem? prog.bodies calleeIdx = some callee)
    (retTy : Trusted.MirSemantics.getElem? callee.locals 0 = some ty)
    (metadata : lookupBodyTbMeta calleeIdx callee.tbMeta mi.bodyMeta = {})
    (plain : Plain ty v)
    (parent : activeFrameBody prog caller.frame = some callerBody)
    (block : Trusted.MirSemantics.getElem? callerBody.basicBlocks
      caller.frame.blockIdx = some callerBb)
    (last : caller.frame.stmtIdx = callerBb.statements.length)
    (term : callerBb.terminator = .call calleeIdx args ⟨dst, []⟩
      (some target) aa)
    (pending : caller.pending = none)
    (dest : Trusted.MirSemantics.getElem? callerBody.locals dst = some ty)
    (saved : put dst caller.frame.locals caller.localTags v tv = some (ys, us))
    (next : ∀ z, Valid s.mem z → Extends x z →
      Runs prog mi post (jump caller rest (z.apply s) target ys us)) :
    SharedFrame.Resume prog mi post s
      ⟨x.frame, some ⟨dst, []⟩, some target, caller :: rest⟩
      y calleeIdx callee v tv := by
  refine deliver (x := x) vt body retTy metadata plain.typed (plain.valid _)
    (plain.spans _) (plain.owned _) parent block last term pending dest ?_
  intro w hw grows
  let ⟨z, exit, frame, fresh, ok, keep, _⟩ :=
    rules.exitCall s.mem x w valid hw id size found (active.extend grows)
  exact ⟨z, exit, frame, fresh, fun st _ =>
    ⟨z, tv, ys, us, plain.reborrow _ _, saved, next z ok keep⟩⟩

end SharedReturn

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedReturn
import SharedRules
import Anneal.MirWp.V2ReturnMem

namespace SharedFinish
open Trusted.MirAst Trusted.MirSemantics TbTrace SharedHeap SharedFrame
open Anneal.MirWp

open SharedReturn

variable {p : Program} {mi : TbProgramMeta} {s : StateTb} {b : Body}
  {ty : MirTy} {v : Val} {tv : TbTagVal}

private theorem lastStep {p : Program} {mi : TbProgramMeta}
    {f : FrameTb} {b : Body} {bb : BasicBlock} {st out : StateTb}
    {v : Val} {ty : MirTy} {tv tv' : TbTagVal}
    (head : st.frames = [f]) (body : activeFrameBody p f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (atEnd : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .return_) (ordinary : bb.cleanup = false)
    (retTy : Trusted.MirSemantics.getElem? b.locals 0 = some ty)
    (val : Trusted.MirSemantics.getElem? f.frame.locals 0 = some (slot v))
    (tags : Trusted.MirSemantics.getElem? f.localTags 0 = some tv)
    (close : tbExitFrameAndClean st f.frameId f.frame.locals = .ok s)
    (tm : facts mi f b = {}) (vt : b.vtables = [])
    (cm : validCallerMemory s.callerMem = true)
    (same : s.mem = entryMemoryWithCaller s.callerMem)
    (rodata : hasEscapingRodataPtr s.callerMem s.mem ty v = false)
    (stay : refsStayInCallerMem s.callerMem ty v = true)
    (refs : entryRefsValidTb {} s.mem 0 [ty] [v] [] = true)
    (spans : spansPairwiseDisjoint
      (tbEntryValueSpans {} s.mem 0 [ty] [v] []) = true)
    (owned : tbReturnOwnedTreeOk [] s.mem ty v = true)
    (borrow : tbReborrowVal s none .default_ false ty v tv {} none [] [] =
      .ok (out, tv')) :
    evalStepTbWith p mi 0 st = .done (.returned ⟨v, s.callerMem⟩) := by
  have read : tbReadRetLocal st ty f = .ok (v, tv, st) := by
    rw [tbReadRetLocal, val, tags]
    rfl
  have ret : extractReturnMemoryV2 s.callerMem s.mem f.frame.locals =
      s.callerMem := by
    rw [same, extractReturnMemoryV2_entry_eq _ cm]
  unfold facts at tm
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, atEnd,
    getElem?_length_none, Nat.beq_refl, ite_prop_true True.intro, term,
    evalTerminatorTb, ordinary, retTy, read, close, tm, vt, rodata, stay,
    refs, spans, owned, lookupLocalFacts, lookupPointeeSize, borrow, ret]
  rfl

-- Retire the root frame before validating and reborrowing the result.
-- The receiver protector is gone, but each returned reference can still
-- use its source tag.
theorem deliver {x y : Loans} {id size fn : Nat}
    (prior : Valid s.mem x) (found : Found s.mem id size)
    (active : Active x y id)
    (body : Trusted.MirSemantics.getElem? p.bodies fn = some b)
    (retTy : Trusted.MirSemantics.getElem? b.locals 0 = some ty)
    (tm : lookupBodyTbMeta fn b.tbMeta mi.bodyMeta = {})
    (vt : b.vtables = []) (cm : validCallerMemory s.callerMem = true)
    (same : s.mem = entryMemoryWithCaller s.callerMem)
    (rodata : hasEscapingRodataPtr s.callerMem s.mem ty v = false)
    (stay : refsStayInCallerMem s.callerMem ty v = true)
    (refs : entryRefsValidTb {} s.mem 0 [ty] [v] [] = true)
    (spans : spansPairwiseDisjoint
      (tbEntryValueSpans {} s.mem 0 [ty] [v] []) = true)
    (owned : tbReturnOwnedTreeOk [] s.mem ty v = true)
    (borrow : ∀ w, Valid s.mem w → Includes y w →
      ∀ st : StateTb, st.mem = s.mem → ∃ out tag',
        tbReborrowVal (w.apply st) none .default_ false ty v tv {} none [] [] =
          .ok (out, tag')) :
    Resume p mi (fun o => o = .returned ⟨v, s.callerMem⟩)
      s {id := x.frame} y fn b v tv := by
  intro z ok grows block stmt ls ts bb pos atEnd term ordinary value tags clean
  let ⟨w, exit, frame, fresh, valid, _, keep⟩ :=
    SharedRules.shared.exitCall _ _ _ prior ok id size found (active.extend grows)
  let f := Stack.frame {id := x.frame} fn block stmt ls ts
  let st := {s with frames := [f]}
  have close : tbExitFrameAndClean (z.apply st) x.frame ls =
      .ok (w.apply st) := by
    dsimp only [tbExitFrameAndClean, Loans.apply, st]
    rw [exit]
    dsimp only
    rw [clean, frame, fresh]
  let ⟨_, _, step⟩ := borrow w valid
    (fun i t h => keep i t (grows.keep i t h)) st rfl
  have last := lastStep (p := p) (mi := mi) (st := z.apply st)
    (f := f) (b := b) rfl body pos atEnd term ordinary retTy value tags
    close tm vt cm same rodata stay refs spans owned step
  exact .done last rfl

theorem top {x y : Loans} {id size fn : Nat}
    (prior : Valid s.mem x) (found : Found s.mem id size)
    (active : Active x y id)
    (body : Trusted.MirSemantics.getElem? p.bodies fn = some b)
    (retTy : Trusted.MirSemantics.getElem? b.locals 0 = some ty)
    (tm : lookupBodyTbMeta fn b.tbMeta mi.bodyMeta = {})
    (vt : b.vtables = []) (cm : validCallerMemory s.callerMem = true)
    (same : s.mem = entryMemoryWithCaller s.callerMem)
    (plain : Plain ty v) :
    Resume p mi (fun o => o = .returned ⟨v, s.callerMem⟩)
      s {id := x.frame} y fn b v tv := by
  exact deliver prior found active body retTy tm vt cm same
    (plain.rodata _ _) (plain.stay _) (plain.valid _)
    (plain.spans _) (plain.owned _)
    (fun _ _ _ _ _ => ⟨_, _, plain.reborrow _ _⟩)

end SharedFinish

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedMethod
import SharedRoots
import SharedFinish

namespace SharedEntry
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec
open SharedHeap SharedFrame SharedUse SharedRoots CountRoots TbTrace

noncomputable def seed (cm : CallerMemory) (tys : List MirTy)
    (vals : List Val) : StateTb :=
  let reg := regs cm
  let stored := tbSeedEntryMemTags reg.allocRootTags (entryMemoryWithCaller cm)
    tys vals [] []
  { reg with memTags := stored }

-- The entry guard reads only captured body properties. State those
-- once per body so no later proof needs to unfold the whole program.
def Supported (b : Body) :=
  (b.isExternal || b.basicBlocks.isEmpty ||
    !Nat.blt b.argumentCount b.locals.length ||
    !storageAnnotationsInBounds b ||
    !discriminantTypesValidV2 b ||
    !castTypesValid b ||
    !assertConditionTypesValid b ||
    (b.locals.any isTxnLocal &&
      !transactionLocalsWith isServiceBufferTb b.argumentCount b.locals) ||
    !b.locals.all isSupportedTbLocalTy ||
    bodyMixesHeapHandleAndRawPtrTb b) = false

variable {p : Program} {mi : TbProgramMeta} {fn : Nat} {b : Body}
  {cm : CallerMemory} {tys : List MirTy} {vals : List Val}
  {ts us : TbTrace.Tags}

theorem enter {tree : MiriTbState} {y : Loans}
    (valid : ValidEntryArgsTb b ⟨vals, cm⟩)
    (body : Trusted.MirSemantics.getElem? p.bodies fn = some b)
    (width : p.pointerWidthBits = 64) (version : p.mirProfileVersion = 3)
    (args : (b.locals.drop 1).take b.argumentCount = tys)
    (tm : b.tbMeta = {}) (vt : b.vtables = []) (support : Supported b)
    (empty : p.vtables = [])
    (ctl : lookupBodyTbMeta fn {} mi.bodyMeta = {})
    (mem : entryMemoryForArgsV2 cm tys vals = entryMemoryWithCaller cm)
    (owned : ownedTreeOkWithVTablesV2 [] (entryMemoryWithCaller cm)
      tys vals = true)
    (spans : spansPairwiseDisjoint (tbEntryValueSpans {}
      (entryMemoryWithCaller cm) 1 tys vals []) = true)
    (stamp : vals.map (tbStampValFromRoots (regs cm).allocRootTags) = ts)
    (start : miriBeginFrame (initial cm).tree 1 = .ok tree)
    (retag : tbRetagParamsLoop {}
        {seed cm tys vals with nextFrameId := 2, tbState := tree}
        (some 1) 1 tys vals ts [] = .ok (y.apply (seed cm tys vals), us)) :
    initStateTbWith (entryProgForBody p fn) mi ⟨vals, cm⟩ =
      .ok (first (seed cm tys vals) {id := 1} y fn b vals us) := by
  dsimp only [ValidEntryArgsTb, ValidEntryArgsTbWith] at valid
  rw [args, vt, tm, mem] at valid
  unfold Supported at support
  dsimp only [initStateTbWith, entryProgForBody]
  rw [width, version, body, valid.1]
  dsimp only
  rw [support, args, tm, vt, valid.2.1, mem]
  rw [empty, show vtablesHaveHeapHandleTb [] = false from rfl, Bool.and_false]
  rw [ctl, valid.2.2.1, owned, spans]
  rw [show (!true) = false from rfl, Bool.and_false]
  change (match miriBeginFrame (initial cm).tree 1 with
    | .err _ _ => Except.error FaultKind.undefined
    | .ok u =>
      match tbRetagParamsLoop {}
          {seed cm tys vals with nextFrameId := 2, tbState := u}
          (some 1) 1 tys vals
          (vals.map (tbStampValFromRoots
            (regs cm).allocRootTags)) [] with
      | .error k => .error k
      | .ok (z, ts) =>
        .ok { z with frames := [Stack.frame {id := 1} fn 0 0
          (initLocalsLoop b vals 0 b.locals)
          (tbInitCallLocalTags b.argumentCount ts 0 b.locals)] }) = _
  rw [start, stamp]
  dsimp only
  rw [retag]
  rfl

end SharedEntry

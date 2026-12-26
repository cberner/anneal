-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderSpec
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

open SharedCall SharedMethod

-- The receiver is rooted at the first registered allocation. Opening an
-- indexed call adds the same protector as a call with just the receiver.
theorem run {obj : MirTy} {id size : Nat} {index : Option Nat} {v : Val}
    {name : String} {q : Query}
    (shape : q = ⟨actual id index, cm⟩)
    (valid : ValidEntryArgsTb b q)
    (body : Trusted.MirSemantics.getElem? p.bodies fn = some b)
    (identity : b.identity = name)
    (static : BodyStaticAdmittedTb p b = true)
    (width : p.pointerWidthBits = 64) (version : p.mirProfileVersion = 3)
    (args : (b.locals.drop 1).take b.argumentCount = params obj index)
    (tm : b.tbMeta = {}) (vt : b.vtables = []) (support : Supported b)
    (empty : p.vtables = [])
    (ctl : lookupBodyTbMeta fn {} mi.bodyMeta = {})
    (mem : entryMemoryForArgsV2 cm (params obj index) (actual id index) =
      entryMemoryWithCaller cm)
    (owned : ownedTreeOkWithVTablesV2 [] (entryMemoryWithCaller cm)
      (params obj index) (actual id index) = true)
    (spans : spansPairwiseDisjoint (tbEntryValueSpans {}
      (entryMemoryWithCaller cm) 1 (params obj index) (actual id index) []) = true)
    (stamp : (actual id index).map
      (tbStampValFromRoots (regs cm).allocRootTags) = argTags 1 index)
    (root : tbLookupRootTag id (regs cm).allocRootTags = some 1)
    (found : Found (entryMemoryWithCaller cm) id size)
    (layout : tbPointeeSize obj none none = some size)
    (exec : ∀ x, Valid (entryMemoryWithCaller cm) (initial cm) →
      Valid (entryMemoryWithCaller cm) x → Active (initial cm) x id →
      Runs (entryProgForBody p fn) mi (fun o => o = .returned ⟨v, cm⟩)
        (first (seed cm (params obj index) (actual id index))
          {id := 1} x fn b (actual id index)
          (argTags (initial cm).next index))) :
    Reader.Checked p mi fn name q v := by
  subst q
  refine ⟨⟨b, body, identity, static, valid⟩, ?_⟩
  let s := seed cm (params obj index) (actual id index)
  have memory : s.mem = entryMemoryWithCaller cm := (regs_preserves cm).2.1
  have prior : Valid s.mem (initial cm) := memory.symm ▸ SharedRoots.valid cm
  have known : (initial cm).known id 1 := ⟨_, found, root⟩
  let ⟨tree, y, ok, active, start, retag⟩ :=
    SharedCall.retag (s := s) obj index SharedRules.shared prior
      (memory.symm ▸ found) known layout
  have raw : argTypes (typedArgs id obj index) = params obj index := by
    cases index <;> rfl
  have values : argValues (typedArgs id obj index) = actual id index := by
    cases index <;> rfl
  rw [raw, values] at retag
  have init := enter valid body width version args tm vt support empty ctl
    mem owned spans stamp start (y := y) retag
  exact TbTrace.outcome init (exec y (SharedRoots.valid _) (memory ▸ ok) active)

end SharedEntry

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import ReadRoots

@[expose] public section

namespace Search.Caller
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Captured

/-- Common entry checks and frame creation. Different method signatures
select different root tag lists, but all three begin in the same way. -/
noncomputable def launch (id : Nat) (body : Body) (cm : CallerMemory)
    (types : List MirTy) (vs : List Val) (tags : List MemPtrTag) : Except FaultKind StateTb :=
  let m := entryMemoryWithCaller cm
  if !validCallerMemory cm then .error .unsupported
  else if !checkArgsMatchV2 vs types then .error .unsupported
  else if !entryRefsValidTb {} m 1 types vs [] || !ownedTreeOkWithVTablesV2 [] m types vs then
    .error .undefined
  else if !spansPairwiseDisjoint (tbEntryValueSpans {} m 1 types vs []) then
    .error .undefined
  else match miriBeginFrame (SharedBorrow.rooted cm).tbState 1 with
    | .err _ _ => .error .undefined
    | .ok tb =>
      let st := { start cm tags with tbState := tb }
      match tbRetagParamsLoop {} st (some 1) 1 types vs
          (vs.map (tbStampValFromRoots st.allocRootTags)) [] with
      | .error f => .error f
      | .ok (s,ts) => .ok (Caller.atInput id body vs s ts)


theorem launch_ok {id : Nat} {body : Body} {cm : CallerMemory}
    {types : List MirTy} {vs : List Val} {tags : List MemPtrTag}
    {s : StateTb} {ts : List TbTagVal}
    (valid : validCallerMemory cm = true)
    (matching : checkArgsMatchV2 vs types = true)
    (refs : entryRefsValidTb {} (entryMemoryWithCaller cm) 1 types vs [] = true)
    (owned : ownedTreeOkWithVTablesV2 [] (entryMemoryWithCaller cm) types vs = true)
    (disjoint : spansPairwiseDisjoint (tbEntryValueSpans {} (entryMemoryWithCaller cm)
        1 types vs []) = true)
    (retag : let st := start cm tags
      tbRetagParamsLoop {} st (some 1) 1 types vs
        (vs.map (tbStampValFromRoots st.allocRootTags)) [] = .ok (s,ts)) :
    launch id body cm types vs tags = .ok (atInput id body vs s ts) := by
  have begin := SharedBorrow.beginFrame (st := (SharedBorrow.rooted cm).tbState)
    (SharedBorrow.rooted_preserves cm).2.2
  unfold launch
  dsimp only
  rw [valid,matching,refs,owned,disjoint,begin]
  let st := start cm tags
  change (match tbRetagParamsLoop {} st (some 1) 1 types vs
      (vs.map (tbStampValFromRoots st.allocRootTags)) [] with
    | .error f => Except.error f
    | .ok (u,ts) => .ok (atInput id body vs u ts)) = _
  rw [retag]

end Search.Caller

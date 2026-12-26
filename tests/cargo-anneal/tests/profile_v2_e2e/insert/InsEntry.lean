-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsTag

@[expose] public section

namespace Insert.Entry

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (address)
open Search.Caller (atInput)

variable {cm : CallerMemory} {d : Input} {pg inner : Nat} {off len : UInt64} {raw : Bytes}

private noncomputable def startCall (cm : CallerMemory) (d : Input) : Except FaultKind StateTb :=
  let m := entryMemoryWithCaller cm
  let vs := d.args
  let types := Input.types
  if !validCallerMemory cm then .error .unsupported
  else if !checkArgsMatchV2 vs types then .error .unsupported
  else if !entryRefsValidTb {} m 1 types vs [] || !ownedTreeOkWithVTablesV2 [] m types vs then
    .error .undefined
  else if !spansPairwiseDisjoint (tbEntryValueSpans {} m 1 types vs []) then
    .error .undefined
  else match miriBeginFrame (SharedBorrow.rooted cm).tbState 1 with
    | .err _ _ => .error .undefined
    | .ok tb =>
      let st := { opened cm d with tbState := tb }
      match tbRetagParamsLoop {} st (some 1) 1 types vs
          (vs.map (tbStampValFromRoots st.allocRootTags)) [] with
      | .error f => .error f
      | .ok (s,ts) => .ok (atInput 2 body_2 vs s ts)

theorem enter (valid : ValidEntryArgsTb body_2 (d.query cm))
    (image : Image (entryMemoryWithCaller cm) d pg inner off len raw) :
    ∃ s pt kt vt, let f : Inspect := ⟨d,pt,kt,vt⟩
      initStateTbWith prog tbProgramMeta (d.query cm) = .ok (f.initial s) ∧
      Started cm f (address inner off) len raw s := by
  let ⟨_,key,val⟩ := args valid
  let ⟨caller,matchArgs,refs,disjoint,owned⟩ := valid
  let m := entryMemoryWithCaller cm
  let vs := d.args
  let types := Input.types
  have safe : spansPairwiseDisjoint (tbEntryValueSpans {} m 1 types vs []) = true :=
    disjoint rfl
  have heap : ownedTreeOkWithVTablesV2 [] m types vs = true := by
    change ownedTreeOkV2 m types vs = true at owned
    unfold vs Input.args Input.wk Input.wv at owned ⊢
    cases hw : d.fmt.keyWidth <;> cases hv : d.fmt.valueWidth <;>
      (rw [hw,hv] at owned; exact owned)
  let ⟨s,pt,kt,vt,tags,ready⟩ := retag image key val
  refine ⟨s,pt,kt,vt,?_,ready⟩
  have begin := SharedBorrow.beginFrame (st := (SharedBorrow.rooted cm).tbState)
    (SharedBorrow.rooted_preserves cm).2.2
  change startCall cm d = _
  unfold startCall
  dsimp only
  change validCallerMemory cm = true at caller
  change checkArgsMatchV2 vs types = true at matchArgs
  change entryRefsValidTb {} m 1 types vs [] = true at refs
  rw [caller,matchArgs,refs,heap,safe,begin]
  change (match tbRetagParamsLoop {} (opened cm d) (some 1) 1 types vs
      (vs.map (tbStampValFromRoots (opened cm d).allocRootTags)) [] with
    | .error f => Except.error f
    | .ok (u,ts) => .ok (atInput 2 body_2 vs u ts)) = _
  rw [tags]
  rfl

end Insert.Entry

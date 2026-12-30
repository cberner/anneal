-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FirstInsertStart

namespace FirstInsert.Tagged
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update Update.Machine

-- Give the same answers as the sequential page contract. Check
-- permission on each opaque handle and read the reserve through its
-- root tag when the allocator grants or recovers the page. The loan
-- retags the slice on return. These examples do not model the lock
-- implementation or the allocator's bookkeeping.
private noncomputable def perform (fixed : Bool) (s : StateTb) (id : Nat)
    (xs : List (MirTy × Val)) (ts : List TbTagVal) :
    Option (StateTb × Val) := do
  if id == 15 then
    let [(_, .ptr lock), (.ref .mut (.vec elem), .ptr q)] := xs | none
    let ⟨some 7, 16, .isize⟩ := lock | none
    let ⟨some 9, 64, .isize⟩ := q | none
    let [_, shared, unique] := ts | none
    -- As in EmptyEdit.resumeTb, require permission for the lock
    -- reference. An empty queue only reads its length.
    let .ok _ := tbAccessMem s lock.allocId (tbExtractPtrTag? shared) 16 32 .read | none
    let .ok (u, v, _) := tbReadVector s elem q unique vecLenOffsetV2 | none
    if v.len.toNat == 0 then some (u, .unit) else none
  else
    let .ok t := (match id, argValues xs, ts with
      | 56, [.ptr p], [_, tag] | 57, [.ptr p], [_, tag] | 64, [.ptr p], [_, tag] =>
        tbAccessMem s p.allocId (tbExtractPtrTag? tag) p.offsetBytes.toNat 48 .read
      | 59, _, _ | 17, _, _ =>
        tbAccessMem s (some 14) (tbLookupRootTag 14 s.allocRootTags) 0 64 .read
      | _, _, _ => .error .unsupported) | none
    let v ← answer fixed t.mem id xs
    some (t, v)

-- Check the captured call and loan its arguments to the service
-- frame. Only the external body receives an answer here. Return
-- through the interpreter to release the frame's protectors, reborrow
-- the result and write it to the original destination.
noncomputable def service (entry : Nat)
    (answer : StateTb → Nat → List (MirTy × Val) → List TbTagVal →
      Option (StateTb × Val))
    (s : StateTb) : Option (Nat × StateTb) := do
  let f :: fs := s.frames | none
  let p := (borrows entry).program
  let b ← activeFrameBody p f.frame
  let bb ← b.basicBlocks[f.frame.blockIdx]?
  let .call id ops dst (some pc) .unreachable := bb.terminator | none
  let callee ← p.bodies[id]?
  let result ← callee.locals.head?
  let expected ← b.locals[dst.localId]?
  let slot ← f.frame.locals[dst.localId]?
  let live := match slot with | .dead => false | _ => true
  if !callee.isExternal || !MirTy.beq result expected || !live ||
      f.pending.isSome || !dst.projection.isEmpty ||
      f.frame.stmtIdx != bb.statements.length then none
  else
    let .ok (args, tags, locals, lt, t) :=
      evalArgOperandsTb b.locals f.frame.locals f.localTags s ops | none
    let g := { f with frame := { f.frame with locals := locals }, localTags := lt }
    let .step u := enterCalleeTb WriteMir.tbProgramMeta p g fs t id callee args
      tags dst (some pc) | none
    let h :: c :: rest := u.frames | none
    let (w, value) ← answer u id args h.localTags
    if !checkArgsMatchV2 [value] [result] then none
    else
      let tv := tbStampValFromRoots w.allocRootTags value
      let .ok (l, ts, z) := writePlaceTb callee.locals h.frame.locals h.localTags w
        ⟨0, []⟩ result value tv | none
      let a := { h with frame := { h.frame with locals := l }, localTags := ts }
      let .step y := evalReturnToCallerTb WriteMir.tbProgramMeta p callee bb a c rest z
        | none
      some (id, y)

noncomputable def resume (fixed : Bool) :=
  service (insertId fixed) (perform fixed)

end FirstInsert.Tagged

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FinishReadSpec

namespace Update.Machine.Memory.Finish
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow PlanDelete

variable {σ : Type}

def quiet : Logs := ([], [])

-- Decode the header, column widths, page number and releases from
-- the arguments at the finisher call site. Widths are the codec
-- parameters. The header value is computed from its three operands.
-- Check each builder before the move and wait for its returned page.
noncomputable def called (x : Insertion.View) (pc raw : Nat) :
    List (MirTy × Val) → Option Logs
  | xs => do
    let emit := event x.fixed raw
    match pc, xs with
    | 2, [(_, p), (_, .scalar ⟨.i128, false, sum⟩), (_, .scalar ⟨.i64, false, n⟩)]
    | 6, [(_, p), (_, .scalar ⟨.i128, false, sum⟩), (_, .scalar ⟨.i64, false, n⟩)]
    | 30, [(_, p), (_, .scalar ⟨.i128, false, sum⟩), (_, .scalar ⟨.i64, false, n⟩)]
    | 57, [(_, p), (_, .scalar ⟨.i128, false, sum⟩), (_, .scalar ⟨.i64, false, n⟩)] =>
      let q ← Removal.number p
      emit 44 [num q, .word sum.toNat, .word n.toNat]
        (header q sum.toNat n.toNat) (some Site.newRoot)
    | 8, [] | 15, [] | 36, [] =>
      emit (Direct.Path.fixed (!x.fixed)) [] (width x.c.keyWidth) (some Site.keyWidth)
    | 9, [] | 16, [] =>
      emit (Direct.Path.fixed (!x.fixed)) [] (width x.c.valueWidth) (some Site.valueWidth)
    | 19, [(_, b)] | 50, [(_, b)] =>
      let leaf := Nat.beq pc 19
      let callee := if leaf then 162 else 159
      if Nat.beq (Descent.native x.fixed callee) raw && builder x leaf b then some quiet
      else none
    | 28, [v] | 69, [v] =>
      let page ← x.lease (← Insertion.deref x.cm v)
      let .fields [_, n, _] := page | none
      emit (if x.fixed then 5 else 10) [page] n (some Site.builtNumber)
    | 31, [(_, v)] | 58, [(_, v)] => emit 15 [← x.lease v] unit none
    | 37, _ | 42, _ | 49, _ => branchCall x pc raw xs
    | _, _ => leafCall x pc raw xs

def sameHandle : List AllocByte → List AllocByte → Bool
  | [], [] => true
  | .init b a :: xs, .init c d :: ys => b == c && a == d && sameHandle xs ys
  | .uninit :: xs, .uninit :: ys => sameHandle xs ys
  | _, _ => false

-- Inspect both slots at the actual return. A builder must return a
-- successful mutable lease for the same page its caller receives.
-- Only these two edges enter the corresponding resume blocks.
noncomputable def produced (e : Engine σ) (fixed : Bool) (a : Pages)
    (f g : FrameState) (s t : σ) (leaf : Bool) : Option Logs := do
  let target := if leaf then 20 else 52
  let dst := if leaf then 41 else 121
  let callee := if leaf then 162 else 159
  let .some ⟨i, []⟩ := f.retDst? | none
  let b ← activeFrameBody e.program f
  let bb ← b.basicBlocks[f.blockIdx]?
  let .return_ := bb.terminator | none
  if f.sysrootOp?.isNone && g.sysrootOp?.isNone &&
      Nat.beq f.stmtIdx bb.statements.length &&
      f.retTarget? == some target && Nat.beq i dst &&
      Nat.beq (e.depth s) (e.depth t + 1) then
    let m := e.memory s
    let n := e.memory t
    let .adtVal 0 (.tuple [.bytes h]) ← localValue e.program f m 0 | none
    let .adtVal 0 (.tuple [.bytes h']) ← localValue e.program g n dst | none
    let (p, bs) ← a.writable ⟨m.allocations⟩ h
    let (q, after) ← a.writable ⟨n.allocations⟩ h'
    if Nat.beq h.length 48 && sameHandle h h' &&
        Nat.beq p.region q.region && Nat.beq p.index q.index &&
        Nat.beq p.order q.order && bs == after then
      event fixed f.defId callee [if leaf then leafBuilder else branchBuilder]
        (success (writable p)) (some (if leaf then Site.buildLeaf else Site.buildBranch))
    else none
  else none

-- Check the transfer into the body, or the direct continuation of
-- an external service. Dispatching an unrelated child is not a call
-- to the expected callback, even if the caller operands agree.
def follows (e : Engine σ) (s t : σ) (f g : FrameState) (raw dst next : Nat) :=
  Nat.beq g.stmtIdx 0 && g.sysrootOp?.isNone &&
    (e.program.bodies[raw]?).any fun body =>
      if body.isExternal then
        Nat.beq (e.depth t) (e.depth s) && Nat.beq g.defId f.defId &&
          Nat.beq g.blockIdx next
      else
        Nat.beq (e.depth t) (e.depth s + 1) && Nat.beq g.defId raw &&
          Nat.beq g.blockIdx 0 && g.retTarget? == some next &&
          g.retDst?.any fun d => Nat.beq d.localId dst && d.projection.isEmpty

noncomputable def record (e : Engine σ) (id : Nat) (c : Config) (fixed : Bool)
    (a : Pages) (input : Query) (edge : σ × σ) : Option Logs := do
  let (s, t) := edge
  let f ← e.active s
  let g ← e.active t
  let atFinish := Descent.native fixed 165
  if Nat.beq g.defId atFinish && Nat.beq g.stmtIdx 0 &&
      (Nat.beq g.blockIdx 20 || Nat.beq g.blockIdx 52) then
    produced e fixed a f g s t (Nat.beq g.blockIdx 20)
  else if Nat.beq f.defId atFinish && f.sysrootOp?.isNone then
    let b ← activeFrameBody e.program f
    let bb ← b.basicBlocks[f.blockIdx]?
    if Nat.beq f.stmtIdx bb.statements.length then
      match bb.terminator with
      | .call raw ops ⟨dst, []⟩ (some next) .unreachable =>
        if follows e s t f g raw dst next then
          let m := e.memory s
          let r ← receiver e.program id input
          let args ← e.operands s ops
          called ⟨e.program, id, fixed, c, input, r, a, ⟨m.allocations⟩, []⟩
            f.blockIdx raw args
        else none
      | .call .. => none
      | _ => some quiet
    else some quiet
  else some quiet

end Update.Machine.Memory.Finish

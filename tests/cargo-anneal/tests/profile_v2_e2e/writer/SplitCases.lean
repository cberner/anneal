-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import SequentialMir
import Captured
import Trusted.Framework.Instances
import RedbKernel
import BuildServices

namespace SplitRun
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework BuildServices

theorem sequential :
    SequentialMir.program.bodies.all (MirBodyAdmittedV2 SequentialMir.program) = true :=
  by decide +kernel

theorem borrowed :
    Captured.program.bodies.all (MirBodyAdmittedTb Captured.program) = true :=
  by decide +kernel

-- Two pairs and three separators are the smallest nontrivial splits.
-- All keys and values below are eight-byte little-endian integers.
private def size (leaf : Bool) : Nat := if leaf then 20 else 64
private def key (n : Nat) : Val := .slicePtr ⟨some 5, UInt64.ofNat (8 * n), .isize⟩ 8
private noncomputable def query (b : Body) (leaf : Bool) : Query :=
  let width := Val.optionVal (some (usizeScalarVal 8))
  let n := usizeScalarVal 16
  let args := if leaf then [Val.vec (ptr 4) 2 2, width, width, n, n] else
    [Val.vec (ptr 7) 4 4, Val.vec (ptr 4) 3 3, usizeScalarVal 24, width]
  let data := if leaf then
      item b 0 (.tuple [key 0, key 1]) ++ item b 0 (.tuple [key 1, key 2])
    else [0, 1, 2].flatMap (fun i => item b 1 (.adtVal 0 (.tuple [key i])))
  let children := if leaf then [] else [
    Allocation.mk 7 4 .mut ([1, 2, 3, 4].flatMap (fun i => item b 0 (child i))) true]
  { args := [.tuple (args ++ [.ptr (ptr 2), .ptr (ptr 3)])]
    callerMem := ⟨[
      ⟨2, 3, .shared, blank 24, true⟩,
      ⟨3, 3, .mut, blank 48, true⟩,
      ⟨4, 3, .mut, data, true⟩,
      ⟨5, 0, .shared, [1, 3, 5].flatMap (fun n => AllocByte.init n none :: blank 7), true⟩,
      ⟨6, 0, .mut, blank (size leaf), true⟩,
      ⟨8, 0, .mut, blank (size leaf), true⟩] ++ children⟩ }

private def word (x : Nat) (n : Nat := 8) :=
  AllocByte.init (UInt8.ofNat x) none :: blank (n - 1)

private def page (leaf right : Bool) : List AllocByte :=
  if leaf then
    let k := if right then 3 else 1
    [1, 0, 1, 0].map (fun x => .init x none) ++ word k ++ word (k + 2)
  else
    let c := if right then 3 else 1
    [2, 0, 1].map (fun x => AllocByte.init x none) ++ blank 5 ++
      word (c + 8) 16 ++ word (c + 9) 16 ++ word c ++ word (c + 1) ++
      word (if right then 5 else 1)

-- Check the service order as well as both final page images. The
-- counter advances on a successful service call only. Each page has
-- exactly one allocation followed by one memory_mut using its token.
private noncomputable def response (leaf : Bool) (b : Body) (m : MemoryState)
    (issued : Nat) : Nat → List Val → Option Val
  | 4, [.ptr ⟨some 2, 0, .isize⟩, .scalar ⟨.isize, false, n⟩,
        .ptr ⟨some 3, 0, .isize⟩] =>
    if !Nat.beq n.toNat (size leaf) || !image m 8 (blank (size leaf)) then none
    else if Nat.beq issued 0 && image m 6 (blank (size leaf)) then
      some (.adtVal 0 (.tuple [token 6]))
    else if Nat.beq issued 2 && image m 6 (page leaf false) then
      some (.adtVal 0 (.tuple [token 8]))
    else none
  | 9, [.ptr p] =>
    match b.locals with
    | [_, .ref .mut (.opaqueHandle l)] =>
      match loadRefPointeeV2 m (.opaqueHandle l) p with
      | .ok (.bytes (.init id none :: rest)) =>
        if ((Nat.beq issued 1 && Nat.beq id.toNat 6) ||
            (Nat.beq issued 3 && Nat.beq id.toNat 8)) && sameBytes rest (blank 47) then
          some (.slicePtr (ptr id.toNat) (UInt64.ofNat (size leaf)))
        else none
      | _ => none
    | _ => none
  | _, _ => none

private noncomputable def call (leaf : Bool) :=
  let p := entryProgForBody SequentialMir.program (if leaf then 1 else 0)
  let b := if leaf then SequentialMir.body_1 else SequentialMir.body_0
  match initStateV2 p (query b leaf) with
  | .ok s => run (response leaf) 4 p 3000 s 0
  | .error k => StepResult.fault k

private noncomputable def finalMem (leaf : Bool) : CallerMemory :=
  let b := if leaf then SequentialMir.body_1 else SequentialMir.body_0
  ⟨(query b leaf).callerMem.allocations.map fun a =>
    match a.allocId with
    | 4 | 7 => { a with live := false }
    | 6 | 8 => { a with bytes := page leaf (Nat.beq a.allocId 8) }
    | _ => a⟩

private def result (i : Nat) :=
  Val.adtVal 0 (.tuple [.tuple [token 6, .adtVal 0 (.tuple [key i]), token 8]])

-- A header alone cannot earn the next lease. Even a complete image
-- cannot earn it twice or before memory_mut on the first handle.
private noncomputable def second (issued : Nat) (bytes : List AllocByte) :=
  let m : MemoryState :=
    { nextAllocId := 9
      allocations := [⟨6, 0, .mut, bytes, true⟩, ⟨8, 0, .mut, blank 20, true⟩] }
  response true SequentialMir.body_4 m issued 4
    [.ptr (ptr 2), usizeScalarVal 20, .ptr (ptr 3)]

example : second 2 ((page true false).take 4 ++ blank 16) = none ∧
    second 2 (page true false) = some (.adtVal 0 (.tuple [token 8])) ∧
    second 3 (page true false) = none ∧ second 1 (page true false) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

-- Tree Borrows checks body admission and the entry arguments. The
-- complete executions below use the sequential service responses.
example : ValidEntryArgsTb Captured.body_1 (query Captured.body_1 true) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

example : ValidEntryArgsTb Captured.body_0 (query Captured.body_0 false) := by
  unfold ValidEntryArgsTb ValidEntryArgsTbWith
  decide +kernel

-- The separator remains present as the left leaf's maximum.
example : call true = .done (.returned ⟨result 0, finalMem true⟩) :=
  by redb_kernel_refl

-- The middle branch key is promoted and absent from both outputs.
example : call false = .done (.returned ⟨result 1, finalMem false⟩) :=
  by redb_kernel_refl

end SplitRun

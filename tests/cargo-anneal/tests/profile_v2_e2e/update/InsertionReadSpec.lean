-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReceiverSpec

namespace Update.Machine.Memory.Insertion
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow

-- Compare the issued writes with the observed handle. Use the current
-- memory except when reading the original key and value.
structure View where
  p : Program
  id : Nat
  fixed : Bool
  c : Config
  input : Query
  r : Receiver
  pages : Pages
  cm : CallerMemory
  writes : List PageLog.Request

def widthOf : Val → Option (Option Nat)
  | .optionVal none => some none
  | .optionVal (some w) => (Removal.index w).map some
  | _ => none

def column (v : Val) := (widthOf v).map Data.column

noncomputable def deref (cm : CallerMemory) : MirTy × Val → Option Val
  | (.ref _ ty, v) => load cm ty v
  | _ => none

noncomputable def View.tracker (x : View) : Val → Bool
  | .ptr ⟨some a, 16, .isize⟩ =>
    (x.r.payload x.p x.id x.cm 5).any fun t => Nat.beq t.2 a
  | _ => false

noncomputable def View.lease (x : View) : Val → Option Data
  | .bytes h => do
    if Nat.beq h.length 48 then
      some (writable (← x.pages.writable x.cm h).1)
    else none
  | _ => none

noncomputable def View.fresh (x : View) (v : Val) : Bool :=
  (inputBytes x.fixed x.input).any fun row => exclusive x.pages x.cm x.c x.writes row v

noncomputable def pair (cm : CallerMemory) : Val → Option (Bytes × Bytes)
  | .tuple [k, v] => do
    let .bytes a ← byteOperand cm k | none
    let .bytes b ← byteOperand cm v | none
    some (a, b)
  | _ => none

-- Read the queue using its captured element type. For the empty
-- table path the only two states are empty and one borrowed pair.
noncomputable def View.leafBuilderAt (x : View) (full : Bool) (v : Val) :
    Option Data := do
  let .tuple [qs, kw, vw, keys, values, a, t] := v | none
  let b ← x.p.bodies[Call.putWorker x.fixed]?
  let .struct_ _ (.vec ty :: _) ← b.locals[80]? | none
  let rows ← Removal.elements x.cm ty (pair x.cm) qs
  let (k, w) ← inputBytes x.fixed x.input
  let n := full.toNat
  if x.r.atField 0 a && x.tracker t &&
      widthOf kw == some x.c.keyWidth && widthOf vw == some x.c.valueWidth &&
      Removal.index keys == some (n * k.length) &&
      Removal.index values == some (n * w.length) &&
      rows == (if full then [(k, w)] else []) then some leafBuilder
  else none

noncomputable def borrowedKey (cm : CallerMemory) : Val → Option Bytes
  | .adtVal 0 (.tuple [v]) => do
    let .bytes k ← byteOperand cm v | none
    some k
  | _ => none

-- After a root split the parent receives two children and one
-- borrowed separator. Check both queues at each push and at build.
noncomputable def View.branchBuilderAt (x : View) (nc nk : Nat) (v : Val) :
    Option Data := do
  let .tuple [ps, ks, n, kw, a, t] := v | none
  let b ← x.p.bodies[Call.putWorker x.fixed]?
  let .struct_ _ (.vec pt :: .vec kt :: _) ← b.locals[45]? | none
  let children ← Removal.elements x.cm pt Removal.child ps
  let keys ← Removal.elements x.cm kt (borrowedKey x.cm) ks
  if x.r.atField 0 a && x.tracker t &&
      widthOf kw == some x.c.keyWidth && children.length == nc &&
      keys.length == nk && Removal.index n == some keys.flatten.length then
    some branchBuilder
  else none

noncomputable def leaf (cm : CallerMemory) : Val → Option Data
  | .tuple [.slicePtr p n, k, v, count] => do
    let bs ← buffer cm p n.toNat
    some (.fields [.page bs, ← column k, ← column v, .word (← Removal.index count)])
  | _ => none

def built : Val → Option Data
  | .tuple [v, .scalar ⟨.i128, false, s⟩, .scalar ⟨.i64, false, n⟩] => do
    some (header (← Removal.number v) s.toNat n.toNat)
  | _ => none

noncomputable def split (cm : CallerMemory) : Val → Option Data
  | .adtVal 0 (.tuple []) => some absent
  | .adtVal 1 (.tuple [.tuple [k, v, .scalar ⟨.i128, false, sum⟩]]) => do
    some (present (.fields [← Removal.key cm k, num (← Removal.number v), .word sum.toNat]))
  | _ => none

-- Read the original InsertionResult before every recursive pop,
-- its destination and the Continue payload after Try::branch.
noncomputable def View.reply (x : View) : Val → Option Data
  | .adtVal 0 (.tuple [.tuple [v, .scalar ⟨.i128, false, sum⟩, more, g, old]]) => do
    if x.fresh g then
      let decodeOld := fun w => (loan x.pages x.cm w).map Loan.data
      let .tagged 0 [prior] ← answer decodeOld (.adtVal 0 (.tuple [old])) | none
      some (success (.fields [num (← Removal.number v), .word sum.toNat,
        ← split x.cm more, guard 0, prior]))
    else none
  | _ => none

end Update.Machine.Memory.Insertion

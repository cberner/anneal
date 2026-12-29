-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnReadSpec
import WriteCodeSpec

namespace Update.Descent

-- The M2 numbering is shared by both encodings. Use the captured
-- per-instantiation slots to recognize actual worker frames.
def native (fixed : Bool) (id : Nat) :=
  ((if fixed then wordSlots else byteSlots)[id]?).getD 227

end Update.Descent

namespace Update.Machine.Memory.Removal
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow

def number : Val → Option Page
  | .tuple [.scalar ⟨.i32, false, r⟩, .scalar ⟨.i32, false, i⟩,
      .scalar ⟨.i8, false, o⟩] =>
    some ⟨r.toNat, i.toNat, o.toNat⟩
  | _ => none

noncomputable def pinned (a : Pages) (cm : CallerMemory) : Val → Option Data
  | .bytes h => do
    if Nat.beq h.length 32 then
      let (p, bs) ← a.pinned cm h
      some (immutable p bs)
    else none
  | _ => none

-- Read the complete live vector, using the element stride of the
-- captured type. In particular, a PartialBranch contains two vectors
-- whose entries are themselves page/checksum pairs and byte vectors.
noncomputable def elements {α : Type} (cm : CallerMemory) (ty : MirTy)
    (read : Val → Option α) : Val → Option (List α)
  | v@(.vec p _ n) => do
    let m := entryMemoryWithCaller cm
    let lay ← layoutOfTyV2 ty
    match ownedValidInMem m true (.vec ty) v with
    | .error _ => none
    | .ok () =>
      (List.range n.toNat).mapM fun i =>
        match readBufElemV2 m ty lay p i with
        | .ok x => read x
        | .error _ => none
  | _ => none

def index : Val → Option Nat
  | .scalar ⟨.isize, false, i⟩ => some i.toNat
  | _ => none

noncomputable def selection (cm : CallerMemory) : Val → Option Data
  | .adtVal 0 (.tuple [i]) => (index i).map one
  | .adtVal 1 (.tuple [v]) => (elements cm (.int .isize false) index v).map many
  | _ => none

def child : Val → Option Data
  | .tuple [p, .scalar ⟨.i128, false, sum⟩] => do
    some (.fields [num (← number p), .word sum.toNat])
  | _ => none

noncomputable def key (cm : CallerMemory) : Val → Option Data
  | v@(.vec p _ n) =>
    match ownedValidInMem (entryMemoryWithCaller cm) true (.vec (.int .i8 false)) v with
    | .ok () => (buffer cm p n.toNat).map Data.bytes
    | .error _ => none
  | _ => none

-- The worker stores DeletionResult in local 7. Obtain the element
-- type of its PartialBranch variant from this program. The checksum
-- can precede the page number in memory.
def pairType (p : Program) (fixed : Bool) : Option MirTy := do
  let b ← p.bodies[Call.cutWorker fixed]?
  let .adtEnum _ [_, _, _, .struct_ _ [.vec t, .vec (.vec (.int .i8 false))], _]
      ← b.locals[7]? | none
  some t

noncomputable def result (p : Program) (fixed : Bool) (a : Pages)
    (cm : CallerMemory) : Val → Option Data
  | .adtVal 0 (.tuple [x]) => (number x).map subtree
  | .adtVal 1 (.tuple []) => some gone
  | .adtVal 2 (.tuple [.bytes h, del]) => do
    if Nat.beq h.length 16 then
      some (pendingLeaf (← a.shared cm h) (← selection cm del))
    else none
  | .adtVal 3 (.tuple [ps, ks]) => do
    let xs ← elements cm (← pairType p fixed) child ps
    let ys ← elements cm (.vec (.int .i8 false)) (key cm) ks
    some (pendingBranch xs ys)
  | .adtVal 4 (.tuple [x, .scalar ⟨.i128, false, sum⟩]) => do
    some (collapse (← number x) sum.toNat)
  | _ => none

-- delete_leaf_at_position is always called with want_key false
-- on this path. The other helpers return Option<AccessGuard<V>>.
noncomputable def reply (p : Program) (fixed : Bool) (a : Pages)
    (cm : CallerMemory) (atPosition : Bool) : Val → Option Data
  | .adtVal 0 (.tuple [.tuple [r, .adtVal 0 (.tuple []), g]]) => do
    if atPosition then
      some (success (.fields [← result p fixed a cm r, absent, (← loan a cm g).data]))
    else none
  | .adtVal 0 (.tuple [.tuple [r, .adtVal 0 (.tuple [])]]) => do
    if atPosition then none else
      some (success (.fields [← result p fixed a cm r, absent]))
  | .adtVal 0 (.tuple [.tuple [r, .adtVal 1 (.tuple [g])]]) => do
    if atPosition then none else
      some (success (.fields [← result p fixed a cm r, present (← loan a cm g).data]))
  | _ => none

-- Try::branch leaves the same success payload in Continue.
noncomputable def worker (p : Program) (fixed : Bool) (a : Pages)
    (cm : CallerMemory) (i : Nat) (v : Val) : Option Data :=
  match i, v with
  | 15, .adtVal 0 (.tuple [h]) | 14, .adtVal 0 (.tuple [h]) =>
    (pinned a cm h).map success
  | 11, _ | 10, _ => reply p fixed a cm false v
  | 32, .bool b => some (boolean b)
  | 38, .adtVal 0 (.tuple [.unit]) | 37, .adtVal 0 (.tuple [.unit]) =>
    some (success unit)
  | _, _ => none

end Update.Machine.Memory.Removal

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveReadSpec

namespace Update.Machine.Memory.Finish
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow PlanDelete
open Insertion (deref column widthOf)

-- M2 uses distinct labels for the controller and page protocols.
-- Keep both views of one call together. An event of the wrong
-- instance or a missed operand fails the whole observation.
abbrev Logs := List Event × List Event

def event (fixed : Bool) (raw id : Nat) (args : List Data) (v : Data)
    (page : Option Nat) : Option Logs :=
  if Nat.beq (Descent.native fixed id) raw then
    some ([.call id args v], match page with
      | none => []
      | some i => [.call i args v])
  else none

noncomputable def snapshot (x : Insertion.View) : Val → Option Data
  | .bytes h =>
    if Nat.beq h.length 16 then (x.pages.shared x.cm h).map Data.bytes
    else none
  | _ => none

-- A builder has a vector of pairs for a leaf, two vectors for a
-- branch. Check each length against its capacity and verify the
-- two borrowed service payloads in the current receiver.
noncomputable def builder (x : Insertion.View) (leaf : Bool) : Val → Bool
  | .tuple [.vec _ cap len, k, v, _, _, a, t] =>
    leaf && Nat.ble len.toNat cap.toNat && widthOf k == some x.c.keyWidth &&
      widthOf v == some x.c.valueWidth && x.r.atField 0 a && x.tracker t
  | .tuple [.vec _ pc pn, .vec _ kc kn, _, k, a, t] =>
    !leaf && Nat.ble pn.toNat pc.toNat && Nat.ble kn.toNat kc.toNat &&
      widthOf k == some x.c.keyWidth && x.r.atField 0 a && x.tracker t
  | _ => false

-- Count reads and selectors are repeated after the build. Read
-- the corresponding references anew instead of reusing the first
-- observation. The snapshot dereference and drop appear in the
-- controller protocol alone.
noncomputable def leafCall (x : Insertion.View) (pc raw : Nat) :
    List (MirTy × Val) → Option Logs
  | xs => do
    let emit := event x.fixed raw
    match pc, xs with
    | 4, [v] =>
      let h ← snapshot x (← deref x.cm v)
      emit 18 [h] h none
    | 10, [(_, .slicePtr p n), (_, k), (_, v)] =>
      let bytes ← buffer x.cm p n.toNat
      let kw ← column k
      let vw ← column v
      let view := Data.fields [.page bytes, kw, vw, .word (LeafEdit.count bytes)]
      emit 49 [.bytes bytes, kw, vw] view (some Site.newLeafView)
    | 12, [v] | 68, [v] =>
      let rd ← Insertion.leaf x.cm (← deref x.cm v)
      let .fields [_, _, _, .word n] := rd | none
      emit 50 [rd] (.word n) (some Site.pairCount)
    | 13, [v] | 25, [v] =>
      let sel ← Removal.selection x.cm (← deref x.cm v)
      let n ← match sel with
        | .tagged 0 [_] => some 1
        | .tagged 1 [.vector ids] => some ids.length
        | _ => none
      emit 115 [sel] (.word n) (some Site.removedCount)
    | 17, [(_, a), (_, t), (_, n), (_, k), (_, v)] =>
      if x.r.atField 0 a && x.tracker t then
        emit 69 [allocator x.c, tracking, .word (← Removal.index n), ← column k, ← column v]
          leafBuilder (some Site.newLeaf)
      else none
    | 18, [b, v, sel] =>
      if builder x true (← deref x.cm b) then
        let rd ← Insertion.leaf x.cm (← deref x.cm v)
        let del ← Removal.selection x.cm (← deref x.cm sel)
        emit 124 [leafBuilder, rd, del] unit (some Site.exceptDeleted)
      else none
    | 33, [(_, h)] | 64, [(_, h)] => emit 20 [← snapshot x h] unit none
    | _, _ => none

noncomputable def branchCall (x : Insertion.View) (pc raw : Nat) :
    List (MirTy × Val) → Option Logs
  | xs => do
    let emit := event x.fixed raw
    match pc, xs with
    | 37, [(_, a), (_, t), (_, n), (_, k)] =>
      if x.r.atField 0 a && x.tracker t then
        emit 38 [allocator x.c, tracking, .word (← Removal.index n), ← column k]
          branchBuilder (some Site.newBranch)
      else none
    | 42, [b, (_, p), (_, .scalar ⟨.i128, false, s⟩)] =>
      if builder x false (← deref x.cm b) then
        emit 39 [branchBuilder, num (← Removal.number p), .word s.toNat] unit
          (some Site.pushChild)
      else none
    | 49, [b, k] =>
      if builder x false (← deref x.cm b) then
        emit 34 [branchBuilder, ← Removal.key x.cm (← deref x.cm k)] unit
          (some Site.pushBorrowed)
      else none
    | _, _ => none

end Update.Machine.Memory.Finish

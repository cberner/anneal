-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OldGuardSpec
import PublicSpec
import FlowSpec

namespace Update.Guard
open Spec Dispatch TreeFlow PageLog Trusted.MirAst

-- Bind remove's complete recursive call graph to the Tree Borrows
-- capture used for the single-removal byte proof.
def eraseSlots := [136, 227, 42, 80, 123, 81, 79, 82, 127, 126, 227, 227,
  227, 227, 83, 227, 227, 227, 227]

def sameRemove (i : Nat) :=
  let move := fun j => eraseSlots[j]?.getD 227
  WriteMir.program.bodies[move i]? =
    EraseMir.program.bodies[i]?.map (Dispatch.renumber move)

def DropCode :=
  let p := WriteMir.program.bodies
  let name := fun (t : String) =>
    stringAppend "rust-path-v1::<tree_store::btree_base::AccessGuard<'_, "
      (stringAppend t "> as core::ops::drop::Drop>::drop")
  p[135]? = some WriteMir.body_135 ∧ p[139]? = some WriteMir.body_139 ∧
  WriteMir.body_135.identity = name "&[u8]" ∧
  WriteMir.body_139.identity = name "u64" ∧
  p[136]? = some WriteMir.body_136 ∧ WriteMir.body_136.identity = RemoveTail.name ∧
  sameRemove 0 ∧ sameRemove 2 ∧ sameRemove 3 ∧ sameRemove 4 ∧
  sameRemove 5 ∧ sameRemove 6 ∧ sameRemove 7 ∧ sameRemove 8 ∧
  sameRemove 9 ∧ sameRemove 14

inductive Kind where
  | copy
  | retained
  | shared
  | pending

-- A source includes the byte span, position and drop action. The
-- physical representation returned by the constructor is used as
-- both the receiver of value and the receiver of drop.
def payload (c : Config) (p : Page) (image : Bytes) (i : Nat)
    (v : Bytes) (kind : Kind) :=
  let lo := LeafEdit.valueAt c image i
  let size := LeafEdit.valueAt c image (i + 1) - lo
  match kind with
  | .copy => oldGuard (.tagged 2 [.page v]) 0 v.length absent
  | .retained => oldGuard (.tagged 0 [Point.immutable p image]) lo size absent
  | .shared => oldGuard (.tagged 3 [.page image]) lo size absent
  | .pending => oldGuard (.tagged 1 [writable p]) lo size
      (.tagged 1 [.word i, .column c.keyWidth])

-- An independent client has only the returned object and its live
-- store. It can recover bytes without knowing the key, the search
-- path, the chosen constructor, or the callback answers.
def backing (s : Store) : Data → Option Bytes
  | .tagged 0 [.fields [.page bs, _]] => some bs
  | .tagged 1 [.fields [.token 7, .fields [.word r, .word i, .word o], _]] =>
    s ⟨r, i, o⟩
  | .tagged 2 [.page bs] | .tagged 3 [.page bs] => some bs
  | _ => none

def extract (lo size : Nat) (bs : Bytes) :=
  if lo + size ≤ bs.length then some ((bs.drop lo).take size) else none

def value (s : Store) : Data → Option Bytes
  | .fields [src, .word lo, .word size, _, _] =>
    (backing s src).bind (extract lo size)
  | _ => none

def Reads (fixed : Bool) (g : Data) (v : Bytes) :=
  ∃ backing raw events,
    Trace GetMir.body_19 [backing] events (.page raw) ∧
    Trace (Point.valueBody fixed) [g]
      [.call 19 [backing] (.page raw),
       .call (if fixed then 21 else 20) [.bytes v] (Point.asValue fixed v)]
      (Point.asValue fixed v) ∧
    Trace (if fixed then GetMir.body_21 else GetMir.body_20)
      [.bytes v] [] (Point.asValue fixed v)

def destructor (fixed : Bool) :=
  if fixed then WriteMir.body_139 else WriteMir.body_135

def Quiet (fixed : Bool) (g : Data) :=
  Point.Route (destructor fixed) Point.straight [g] [] unit

def erase (fixed : Bool) (c : Config) (p : Page) (image : Bytes) (i : Nat) :=
  let args := [Data.page image, width c.keyWidth, width c.valueWidth]
  [Event.call 64 [writable p] (.page image),
    .call (if fixed then 45 else 41) [] (width c.valueWidth),
    .call 109 args (.fields args), .call 136 [.fields args, .word i] unit]

def Drops (fixed : Bool) (c : Config) (g : Data) (j : RemovePath.Job) (i : Nat) :=
  let p := j.a.p
  if j.delayed then
    Point.Route (destructor fixed) Point.straight [g]
      (erase fixed c p j.a.page i) unit ∧
    j.pending = [⟨p, .erase j.xs [i] true⟩]
  else Quiet fixed g ∧ j.pending = []

end Update.Guard

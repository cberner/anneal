-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPeekSpec
import GuardExitSpec

namespace MutCursor
open Spec
open Scan (Data ok present)

-- Translate the fields that actually crossed the public boundary.
-- Resolve page handles against the pinned image before the guard
-- release. The decoder has no row, index or expected length to use
-- in place of the fields returned by the cursor.
def decodeGuard (s : Store) : Data → Option Dispatch.Data
  | .fields [.tag 0 [.page p], .bits lo, .bits n, .tag 0 [], .fields []] =>
    (s p).map fun bs =>
      Update.oldGuard (.tagged 0 [Point.immutable p bs]) lo n Point.absent
  | .fields [.tag 1 [.page p], .bits lo, .bits n,
      .tag 1 [.bits i, .width w], .fields []] =>
    some (Update.oldGuard (.tagged 1 [TreeFlow.writable p]) lo n
      (.tagged 1 [.word i, .column w]))
  | .fields [.tag 2 [.vector bs], .bits lo, .bits n, .tag 0 [], .fields []] =>
    some (Update.oldGuard (.tagged 2 [.page bs]) lo n Point.absent)
  | .fields [.tag 3 [.page p], .bits lo, .bits n, .tag 0 [], .fields []] =>
    (s p).map fun bs =>
      Update.oldGuard (.tagged 3 [.page bs]) lo n Point.absent
  | _ => none

def decodePair (s : Store) : Data → Option (Dispatch.Data × Dispatch.Data)
  | .tag 0 [.tag 1 [.fields [key, value]]] => do
    return (← decodeGuard s key, ← decodeGuard s value)
  | _ => none

def ReadsGuard (fixed : Bool) (s : Store) (g : Dispatch.Data) (bs : Bytes) :=
  Update.Guard.value s g = some bs ∧ Update.Guard.Reads fixed g bs

def ReturnedGuards (a : Profile) (i : Image) (out : Data) (e : Entry)
    (release : Dispatch.Data → Prop) :=
  ∃ k v, decodePair i.db out = some (k, v) ∧
    ReadsGuard a.fixed i.db k e.1 ∧ ReadsGuard a.fixed i.db v e.2 ∧
    Update.Guard.Quiet a.fixed k ∧ release v

-- Compare the copy primitive to the specialized constructor in the
-- writer capture. All returned keys have a passive destructor. Only
-- the value returned by a delayed pop can perform a pending edit.
structure GuardLaw : Prop where
  copy : ∀ (fixed : Bool) s bs, ∃ g, decodeGuard s (owned bs) = some g ∧
    Dispatch.Trace (if fixed then WriteMir.body_169 else WriteMir.body_158)
      [.page bs] [] g
  read : ∀ a i e out, Gives a i (some e) out →
    ReturnedGuards a i (ok out) e (Update.Guard.Quiet a.fixed)
  remove : ∀ a i (p : Plan) n e, p.job.a.c = a.cfg → p.job.a.ids = [n] →
    OldPair a i p n e → ReturnedGuards a i (ok (present (p.guards n e))) e
      (fun v => Update.Guard.Drops a.fixed a.cfg v p.job n)

end MutCursor

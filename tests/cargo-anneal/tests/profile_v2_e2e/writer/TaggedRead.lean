-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReadQueries
import TaggedSteps

namespace ReadAfterEdit.Borrowed
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine

-- At each shared handle read, use the fresh service-frame tag.
-- The three destructor calls consume their arguments by value.
-- Reading a page requires access to the cached allocation before
-- returning its slice through the ordinary tagged return path.
private noncomputable def perform (fault : Bool) (s : StateTb) (id : Nat)
    (xs : List (MirTy × Val)) (ts : List TbTagVal) :
    Option (StateTb × Val) := do
  let t ← match id, xs, ts with
    | 13, _, _ | 14, _, _ | 226, _, _ => some s
    | _, (.ref .shared (.opaqueHandle l), .ptr p) :: _, _ :: tag :: _ => do
      let aid ← p.allocId
      let .ok t := tbAccessMem s (some aid) (tbExtractPtrTag? tag)
        p.offsetBytes.toNat l.size .read | none
      some t
    | _, _, _ => none
  let u ← if id == 40 || (id == 12 && !fault) then do
      let .ok u := tbAccessMem t (some 14)
        (tbLookupRootTag 14 t.allocRootTags) 0 64 .read | none
      some u
    else some t
  let v ← answer fault u.mem id xs
  some (u, v)

noncomputable def replyTb (id : Nat) (fault : Bool) :=
  FirstInsert.Tagged.service id (perform fault)

def Tagged (id : Nat) (fault : Bool) :=
  ObservedWith (borrows id) (replyTb id fault)

-- Each public method starts with fresh borrow trees over the full
-- caller memory returned by the tagged insertion.
noncomputable def input (fixed : Bool) : Query :=
  request (FirstInsert.firstReturn fixed).callerMem (if fixed then 10 else 11)

noncomputable def result (fixed : Bool) :=
  guardAt (FirstInsert.valueStart fixed) (FirstInsert.value fixed).length

noncomputable def machine (fixed : Bool) := borrows (getId fixed)
noncomputable def handler (fixed : Bool) := replyTb (getId fixed) false
noncomputable def start (fixed : Bool) :=
  ((machine fixed).boot (input fixed)).toOption

noncomputable def cut (fixed : Bool) (n : Nat) (ids : List Nat) :=
  EmptyEdit.first (machine fixed) (handler fixed) n ids

abbrev Through (fixed : Bool) :=
  EmptyEdit.Through (machine fixed) (handler fixed) (input fixed)

theorem began {fixed : Bool} {n : Nat} {ids : List Nat} {x : StateTb}
    (part : (start fixed).bind (cut fixed n ids) = some x) :
    Through fixed n ids x :=
  EmptyEdit.began part

-- Mask only the backing page's root tag at the load. The same
-- address, bytes and handle must no longer grant a page loan.
private noncomputable def masked (s : StateTb) (id : Nat)
    (xs : List (MirTy × Val)) (ts : List TbTagVal) :=
  let tags := s.allocRootTags.filter (fun p => p.1 != 14)
  perform false (if id == 12 then { s with allocRootTags := tags } else s) id xs ts

example :
    EmptyEdit.record (borrows 9) (FirstInsert.Tagged.service 9 masked)
      (table (FirstInsert.firstReturn true).callerMem) live = none := by
  redb_kernel_refl

end ReadAfterEdit.Borrowed

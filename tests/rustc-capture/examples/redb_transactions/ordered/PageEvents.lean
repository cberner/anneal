-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedTrees
import GrantFrames
import MarkFrames

namespace MVCC.PageEvents
open Reclaim PublicMap TableBytes
open MemoryOps (State)
open PageTracking (update)

-- The backend version is just the prefix of page service calls.
-- Record the full image, including unused bytes, or a retirement.
-- A retirement removes a page from the private cache immediately.
-- The bitmap may not receive it until a much later transaction.
structure Delivery where
  target : Spec.Page
  image : Option Spec.Bytes

abbrev Version := List Delivery

def applyOne (s : Spec.Store) (e : Delivery) :=
  PageLog.put s e.target e.image

def readAt (start : Spec.Store) (v : Version) := v.foldl applyOne start

def backend (start : Spec.Store) : Direct.Backend Version where
  read := readAt start
  live := fun v p => Direct.mark (readAt start v p)
  publish := fun v p out u => u = v ++ [⟨p, out⟩]

def Consistent (s : Store) (cache : Spec.Store) :=
  ∀ p bs, cache p = some bs → p.valid ∧ store s p = some bs

-- Link each delivery to the typed records of its allocator calls.
-- The store and ledger deltas follow from the operations.
-- A fresh build (including a copy) is absent from this version.
-- In-place operations and retirements require a live image. Recheck
-- after every delivery, including retirement followed by reuse.
inductive Apply (f : File) (cache : Spec.Store) (h : Work) (x : State) :
    Delivery → Work → State → Prop where
  | issue {b pool t low} (p : Spec.Page) (bs : Spec.Bytes) (valid : p.valid)
      (fresh : cache p = none)
      (hit : GrantFrames.Grant (.policy low) h x (number p) b pool t)
      (size : Pages.Shape f.size (number p) (decode bs)) :
      Apply f cache h x ⟨p, some bs⟩ (h.issue (api f).config (number p) (decode bs) pool)
        (x.issued (number p) b pool t)
  | write (p : Spec.Page) (bs : Spec.Bytes) (site : Gates.Site) (fit : Bool)
      (valid : p.valid) (live : cache p ≠ none)
      (edit : PageCalls.Edit x (number p) site fit)
      (size : Pages.capacity f.size (number p) = (decode bs).length) :
      Apply f cache h x ⟨p, some bs⟩ (h.write (number p) (decode bs)) x
  | release {b pool t} (p : Spec.Page) (valid : p.valid) (live : cache p ≠ none)
      (removed : PageCalls.Removed x (number p) true)
      (calls : MarkFrames.Release x true (number p) b pool t) :
      Apply f cache h x ⟨p, none⟩ (h.free (number p)) (x.freed (number p) b pool t)
  | defer (p : Spec.Page) (valid : p.valid) (live : cache p ≠ none)
      (openTable : x.user ≠ .closed)
      (removed : PageCalls.Removed x (number p) false) :
      Apply f cache h x ⟨p, none⟩ h (x.queue (number p) .data)

inductive Run (f : File) (start : Spec.Store) (h : Work) (x : State) : Version → Work → State → Prop where
  | nil : Run f start h x [] h x
  | step {v i y j z e} (first : Run f start h x v i y) (op : Apply f (readAt start v) i y e j z) :
      Run f start h x (v ++ [e]) j z

def Granted (f : File) (h : Work) (x : State) (p : Spec.Page) (bs : Spec.Bytes)
    (j : Work) (y : State) :=
  ∃ b pool t, (∃ low, GrantFrames.Grant (.policy low) h x (number p) b pool t) ∧
    BitmapPool.Issue (x.arena h) x.bitmap (number p) b pool ∧
    update true true (number p) x.user = some t ∧
    j = h.issue (api f).config (number p) (decode bs) pool ∧
    y = x.issued (number p) b pool t

def Law :=
  ∀ f start, (backend start).Contract f.format ∧
    (∀ h x p bs j y, start p = none → Apply f start h x ⟨p, some bs⟩ j y →
      Granted f h x p bs j y) ∧
    ∀ h x v j y, Consistent h.disk.arena.store start → Run f start h x v j y →
      MemoryOps.Run (api f).config h x j y ∧
      Consistent j.disk.arena.store ((backend start).read v) ∧
      ∀ level tree, Update.Valid f.format ((backend start).read v) level tree →
        Same j.disk.arena.store ((backend start).read v) tree

end MVCC.PageEvents

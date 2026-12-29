-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardWorkerSpec

namespace Update.Machine.Payment
open Spec Dispatch TreeFlow PageLog

variable {σ τ : Type}

-- The page service records one version per publication in the private
-- transaction image. A retirement has no bytes. Neither the service
-- nor this record names an operation in the model.
structure History (τ : Type) where
  state : Nat → τ
  writes : List (Page × Option Bytes)

def History.Valid (h : History τ) (db : Direct.Backend τ) :=
  ∀ i p out, h.writes[i]? = some (p, out) →
    db.publish (h.state i) p out (h.state (i + 1))

def samePage (p r : Page) :=
  Nat.beq p.region r.region && Nat.beq p.index r.index && Nat.beq p.order r.order

-- Recompute the complete target image from the preceding private
-- version, even when this page has been written before.
noncomputable def check (c : Config) (read : Nat → Store) :
    Nat → List Request → List (Page × Option Bytes) → Bool
  | _, [], [] => true
  | i, r :: rs, (p, out) :: rest =>
    samePage p r.target &&
      decide (effect c (read i) r.target r.op = some out) &&
      check c read (i + 1) rs rest
  | _, _, _ => false

noncomputable def History.accepts (h : History τ) (db : Direct.Backend τ)
    (c : Config) (q : Schedule) :=
  check c (fun i => db.read (h.state i)) 0 q.requests h.writes

-- The count is an observation on a state of the running machine.
-- A transition can publish a batch of pages, including no pages.
def pending (q : Schedule) (i : Nat) := q.requests.drop i

def batch (q : Schedule) (i j : Nat) := (pending q i).take (j - i)

def charges (q : Schedule) (pos : σ → Nat) (p : σ × σ) :=
  batch q (pos p.1) (pos p.2)

def ordered (pos : σ → Nat) (p : σ × σ) := decide (pos p.1 ≤ pos p.2)

-- Only the descent can publish the subtree. Only the appropriate
-- builder or finisher can publish the root. An empty batch does not
-- constrain the starting index.
def window (q : Schedule) (start count i j : Nat) :=
  Nat.beq j (i + count) && (Nat.beq count 0 || Nat.beq i start) &&
    decide (j ≤ q.requests.length)

def timed (q : Schedule) (op : Direct.Transfer) (i j : Nat) :=
  match op with
  | .call id _ _ _ =>
    if Nat.beq id Site.descendInsert || Nat.beq id Site.descendDelete then
      window q 0 q.subtree.length i j
    else if Nat.beq id Site.buildLeaf || Nat.beq id Site.buildBranch then
      window q q.subtree.length q.root.length i j
    else window q 0 0 i j
  | .finish .. => window q q.subtree.length q.root.length i j
  | _ => window q 0 0 i j

def covers (q : Schedule) (pos : σ → Nat) (op : Direct.Transfer)
    (x z y : σ) (path : List (σ × σ)) :=
  Nat.beq (pos z) (pos x) && path.all (ordered pos) &&
    timed q op (pos z) (pos y)

-- Decode only observations of physical storage. No agreement on
-- the higher-level call or its edited map is part of the premise.
def Tracks (a : Adapter σ τ) (q : Schedule) (h : History τ) (pos : σ → Nat) :=
  (∀ x, a.state x = h.state (pos x)) ∧ a.published = charges q pos

def Law :=
  ∀ (σ τ : Type) (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    c q (h : History τ) pos, h.Valid db → h.accepts db c q →
    Tracks a q h pos → ∀ op x z y path,
    Segment e a.service (e.depth z) z y path →
    covers q pos op x z y path = true →
    Settled a db c q op x z path (pending q (pos x)) (pending q (pos y))

end Update.Machine.Payment

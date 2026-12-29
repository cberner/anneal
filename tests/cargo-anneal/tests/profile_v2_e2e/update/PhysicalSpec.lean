-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import BlocksRuleSpec
import PaymentSpec

namespace Update.Descent.Physical
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog Machine

open Machine.Payment Blocks

variable {σ τ : Type}

-- Use the service's version counter after each returning transition.
-- The trailing interval records any later writes in the same descent.
def windows (fixed : Bool) (e : Engine σ) (a : Layout σ) (pos : σ → Nat)
    (last : Nat) : Nat → List (σ × σ) → List (Nat × Nat)
  | i, [] => [(i, last)]
  | i, edge :: path =>
    if (capture fixed e a edge).isSome then
      (i, pos edge.2) :: windows fixed e a pos last (pos edge.2) path
    else windows fixed e a pos last i path

-- Read the complete bytes of each publication in this version
-- interval. Check against the preceding image, including intermediate
-- writes to the same page. A retirement must have no bytes.
def Matches (db : Direct.Backend τ) (c : Config) (h : History τ)
    (i j : Nat) (rs : List Request) :=
  i ≤ j ∧ j ≤ h.writes.length ∧
    check c (fun n => db.read (h.state n)) i rs
      ((h.writes.drop i).take (j - i)) = true

-- Apply the local checks only at the observed reply of the child.
-- The storage contract concerns the primitive operations of one
-- frame. There is no schedule or proposed list of bills here.
def Reads (db : Direct.Backend τ) (c : Config) (h : History τ) :
    List Rule → List Sample → List (Nat × Nat) → Prop
  | [], [], [] => True
  | rule :: rs, x :: xs, (i, j) :: rest =>
    Reads db c h rs xs rest ∧
      ∀ p charge, rule (read xs) p charge →
        Local p x ∧ ∃ ops, x.slot.bind charge = some ops ∧ Matches db c h i j ops
  | _, _, _ => False

def Seen (fixed : Bool) (c : Config) (k : Bytes) (d : Subcall)
    (db : Direct.Backend τ) (h : History τ) (pos : σ → Nat)
    (e : Engine σ) (a : Layout σ) (z y : σ) (path : List (σ × σ)) (dst : Nat) :=
  let xs := samples fixed e a path
  xs.map Sample.id = d.frames.map (native fixed) ∧
    a.reg y dst = read xs ∧
    pos z = 0 ∧ path.all (ordered pos) = true ∧
    ∃ times, (windows fixed e a pos (pos y) 0 path).reverse =
      (pos y, pos y) :: times ∧ Reads db c h (rules fixed c k d) xs times

def report (a : Adapter σ τ) (q : Schedule) (h : History τ) (pos : σ → Nat) :=
  { a with state := fun x => h.state (pos x), published := charges q pos }

-- Each primitive operation pays for its own page version. Recover
-- every return group and every transition, leaving subsequent root
-- publications in the history for the worker.
def Law (fixed : Bool) (c : Config) (k : Bytes) (q : Schedule) (d : Subcall) :=
  ∀ (σ τ : Type) (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (h : History τ) pos z y path dst id args out,
    Event.call id args out ∈ q.events → recursive id = true →
    Segment e a.service (e.depth z) z y path → h.Valid db →
    Seen fixed c k d db h pos e a.abi z y path dst →
      pos y = q.subtree.length ∧ Matches db c h 0 (pos y) q.subtree ∧
      Pays (report a q h pos) db c path ∧
      Charges.Observed fixed c k e (report a q h pos) d path dst y

end Update.Descent.Physical

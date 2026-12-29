-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Cutoff
import QueueIndex
import Callbacks

namespace MVCC.SweepPlan
open Reclaim Isolation Isolation.Driver Isolation.Driver.Loops

-- Schedule one iteration. Keep the actual callback arguments before
-- filtering, including an empty vector on a missing pagination key.
-- A scan failure consumes a prefix of these jobs. The suffix denotes
-- potential calls on the input rows and has no allocator effects.
def within (w : Window) (m : Durability) (hi : Nat) (k : Key) :=
  match m with
  | .immediate => true
  | .deferred => decide (Cutoff.lower w hi ≤ k.id)

def schedule (w : Window) (m : Durability) (f : Family)
    (table : List Row) (hi : Nat) (last : Option Nat) (r : Row) :=
  if r.key.id < hi ∧ within w m hi r.key then
    (pushId m f ((Cutoff.keys w.work).contains r.key.id)
      (decide (last ≠ some r.key.id))).bind fun answer =>
        match answer with
        | .skip => some Step.skip
        | .accept push =>
          (fetch m f table r.key).map fun hit =>
            Step.visit push (if hit then r.pages else [])
  else some Step.skip

def plan (w : Window) (m : Durability) (f : Family)
    (table : List Row) (hi : Nat) (last : Option Nat) :
    List Row → Option Batch
  | [] => some ⟨[], []⟩
  | r :: rs =>
    (schedule w m f table hi last r).bind fun action =>
      match action with
      | .skip => plan w m f table hi last rs
      | .visit push ps =>
        (plan w m f table hi (some r.key.id) rs).map fun out =>
          ⟨ps :: out.chunks, if push then r.key.id :: out.ids else out.ids⟩

def both (w : Window) (clock : Nat) (m : Durability) (data system : List Row) :=
  (Cutoff.query w ((Pass.normal m).phase clock)).bind fun hi =>
    (plan w m .data data hi none data).bind fun d =>
      (plan w m .system system hi none system).map fun s => (d, s)

abbrev Jobs := List (Family × List Nat)

def tag (f : Family) (b : Batch) : Jobs := b.chunks.map (fun ps => (f, ps))

def jobs (d s : Batch) : Jobs := tag .data d ++ tag .system s

def prefixJobs (m : Durability) (d s : Batch) (n : Nat) : Jobs :=
  match m with
  | .immediate => (jobs d s).take n
  | .deferred => tag .data d ++ (tag .system s).take n

structure Output where
  released : List Nat
  kept : List (List Nat)
  state : Unpersisted.State

def perform (m : Durability) (s : Unpersisted.State) : Jobs → Option Output
  | [] => some ⟨[], [], s⟩
  | (f, ps) :: rest =>
    (Callbacks.row m f s ps).bind fun result =>
      (perform m result.state rest).map fun out =>
        ⟨result.freed ++ out.released, result.kept :: out.kept, out.state⟩

variable {M : Type}

-- No page can be tested twice, even between the two iterators.
-- On a deferred scan both index directions must describe the disk
-- after exactly the claims which succeeded.
def Applied (x : World M) (m : Durability) (js : Jobs) (out : Output) :=
  out.released = (js.flatMap Prod.snd).filter (claimable x m) ∧
    out.kept = js.map (fun j => j.2.filter (fun p => !(claimable x m p))) ∧
    out.released.Nodup ∧
    (m = .deferred → Unpersisted.Matches x.window.durable
      (out.released.foldl release x.disk) out.state)

def filtered (x : World M) (m : Durability) (b : Batch) : Batch :=
  ⟨b.chunks.map (List.filter (claimable x m)), b.ids⟩

def Law :=
  ∀ M (x : World M),
    (∀ m f table hi last rs,
      ∃ b, plan x.window m f table hi last rs = some b ∧
        b.chunks.flatten.Sublist (rs.flatMap Row.pages) ∧
        ∀ info, iterate x m f table info hi last rs = some (filtered x m b)) ∧
    ∀ m s, Unpersisted.Matches x.window.durable x.disk s →
      ∀ js, (List.flatMap Prod.snd (js : Jobs)).Nodup →
        ∃ out, perform m s js = some out ∧ Applied x m js out

end MVCC.SweepPlan

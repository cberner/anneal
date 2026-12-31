-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RetainFinishSpec
import FlushCloseSpec
import SpliceTreeSpec

namespace TableProgress.Park
open Spec Point TableApi
open Dispatch (Data unit width)
open TreeFlow (boolean)
open Filter (side answer)

-- The former live end saved its leaf image before detaching the
-- guards. Resolution uses that image, not the newly sought leaf.
structure Batch where
  bound : Endpoint Bytes
  page : Bytes
  indexes : List Nat

def Batch.ids (b : Batch) := Data.vector (b.indexes.map Data.word)

def Batch.data (b : Batch) := Data.fields [input false b.bound, .page b.page, b.ids]

def Valid (cfg : Config) (b : Batch) (rows : List Entry) :=
  Fields.LeafFields cfg b.page rows ∧ ∀ i, i ∈ b.indexes → i < rows.length

def range (a : Flush.Owner) (front back settled : Data) (lost : Bool) :=
  Data.fields [Flush.tree a, front, back, settled, boolean lost]

-- Neither end has an outstanding rewrite: the opposite end was parked
-- first and the stale batch has already been replaced by its bound.
structure Rest where
  pending : Bool
  payload : Data

def Rest.data (r : Rest) := Data.tagged (if r.pending then 1 else 0) [r.payload]

structure Request where
  cfg : Config
  owner : Flush.Owner
  front : Rest
  back : Rest
  reply : Flush.Owner → Bytes → Except Data (Option Data)
  install : Flush.Owner → Bytes → Flush.Install

-- A drain empties only the vector. The following helper borrows the
-- installed root, including after a partially successful batch.
def drained (a : Flush.Owner) : Flush.Owner := ⟨{a.pool with retired := []}, a.root⟩

-- The saved bytes identify a key, not a guarantee of current membership.
-- A miss leaves the root and pending frees alone until drain_freed. A
-- hit or error can publish a new loan through the mutable helper.
def Request.loan (r : Request) (x : Entry) :=
  match r.reply r.owner x.1 with
  | .ok none => r.owner.unchanged
  | _ => r.install r.owner x.1

def Request.edited (r : Request) (x : Entry) := (r.loan x).apply r.owner

def Request.next (r : Request) (x : Entry) : Request :=
  {r with owner := drained (r.edited x)}

def Request.range (r : Request) := Park.range r.owner r.front.data r.back.data absent

def both := Data.fields [side .front, side .back]

def sides (r : Request) : List Event :=
  [Multi.get .sideNext both (present (side .front)),
    ⟨.endRef, [r.range false, side .front], r.front.data⟩,
    Multi.get .sideNext both (present (side .back)),
    ⟨.endRef, [r.range false, side .back], r.back.data⟩,
    Multi.get .sideNext both absent]

def ReleasedPages (r : Request) : List (Nat × Entry) → Prop
  | [] => True
  | (_, x) :: xs =>
    let a := r.edited x
    (∀ it free, Multi.Drain a.pool a.root it free) ∧
    (∀ old, r.reply r.owner x.1 = .ok old → ReleasedPages (r.next x) xs)

def erase (r : Request) (b : Batch) (i : Nat) (x : Entry) (reply : Data) :=
  let u := r.loan x
  let k := width r.cfg.keyWidth
  let v := width r.cfg.valueWidth
  let a := PlanDelete.view r.cfg b.page
  [Multi.get .pageNext b.ids (present (.word i)),
   Event.mk .fixed [] k, ⟨.fixed, [], v⟩, ⟨.accessor, [.page b.page, k, v], a⟩,
   Buffer.atIndex a i x, Buffer.key x, r.owner.setup r.cfg,
   ⟨.eraseByKey, [PlanDelete.helper r.cfg, .bytes x.1, .word 0],
     .fields [reply, u.root, .vector u.pages]⟩,
   ⟨.drainFreed, [Flush.tree (r.edited x)], unit⟩]

structure Outcome where
  events : List Event
  failure : Option Data
  tried : Nat
  owner : Flush.Owner

-- The release MIR skips the debug assertion on the returned Option.
-- Both successful replies drop it and advance. Only Err poisons the
-- range and prevents the next index from being fetched.
def resolve (r : Request) (b : Batch) : List (Nat × Entry) → Outcome
  | [] => ⟨[Multi.get .pageNext b.ids absent], none, 0, r.owner⟩
  | (i, x) :: xs =>
    match r.reply r.owner x.1 with
    | .error e => ⟨erase r b i x (err e), some e, 1, (r.next x).owner⟩
    | .ok old =>
      let tail := resolve (r.next x) b xs
      ⟨erase r b i x (ok (old.elim absent present)) ++ tail.events,
        tail.failure, tail.tried + 1, tail.owner⟩

def AtIndexes (r : Request) (b : Batch) (rows : List Entry) (xs : List (Nat × Entry)) :=
  xs.map Prod.fst = b.indexes ∧
    (∀ i x, (i, x) ∈ xs → rows[i]? = some x) ∧
    let t := resolve r b xs
    t.tried ≤ b.indexes.length ∧ (t.failure = none → t.tried = b.indexes.length) ∧
    ReleasedPages r xs ∧
    Writes .resolveBatch [r.range false, b.data] (sides r ++ t.events) (answer t.failure)
      ({r with owner := t.owner}.range t.failure.isSome)

def Complete (r : Request) (b : Batch) (rows : List Entry) :=
  ∃ xs, AtIndexes r b rows xs

def Law := ∀ r b rows, Valid r.cfg b rows → Complete r b rows

end TableProgress.Park

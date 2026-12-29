-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FileSpace
import NativeSweep

namespace MVCC.ServiceOps
open Reclaim Isolation

structure State where
  alloc : MemoryOps.State
  pending : Unpersisted.State

structure Aligned (c : Config) (base : Nat) (h : Work) (x : State) : Prop where
  memory : MemoryOps.Aligned c h x.alloc
  recent : Unpersisted.Matches base h.disk x.pending

-- In a usable world an epilogue allocation still in the pending set
-- has no retirement row. A subsequent deferred system retirement of
-- that page must go to the direct vector. An invalidated world cannot
-- start this transfer.
def Current (h : Work) (x : State) :=
  ∀ p, x.pending.post p = true → ∀ a, h.disk.journal p = some a → a.retired = none

def State.adopt (x : State) (p : Nat) : State :=
  ⟨{ x.alloc with privateSet := Shards.insert x.alloc.privateSet p },
    Unpersisted.erase x.pending p⟩

-- Drain the actual post set only after the user tree has closed and
-- the durable tail can no longer roll back. 'claimed' below checks
-- the result of each assertion against the current set.
def owns (g : Stage) (x : State) (ps : List Nat) :=
  match g.irreversible with
  | none => ps = []
  | some id => id = g.window.durable ∧ ps.Nodup ∧
    ∀ p, p ∈ ps ↔ x.pending.post p = true

def claimed (x : State) : List Nat → Prop
  | [] => True
  | p :: ps => Unpersisted.claim x.pending p = some (true, (x.adopt p).pending) ∧
      claimed (x.adopt p) ps

def conditional : Method → Bool
  | .queued ⟨.deferred _, _⟩ | .direct .deferred => true
  | _ => false

-- free_if_unpersisted calls free_helper directly. Durable callbacks
-- go through PageAllocator::free and discard the shard remove result.
def State.returned (x : State) (g : Stage) (p : Nat) (bits : BitmapOps.Grid)
    (free : Pool) : State :=
  let m := { x.alloc with bitmap := bits, free }
  if conditional g.method then ⟨m, Unpersisted.erase x.pending p⟩
  else ⟨{ m with privateSet := (Shards.remove m.privateSet p).2 }, x.pending⟩

def Reply (g : Stage) (x : State) (p : Nat) :=
  x.pending.pages p = conditional g.method ∧
  (conditional g.method = true →
    Unpersisted.claim x.pending p = some (true, Unpersisted.erase x.pending p)) ∧
  (Shards.remove x.alloc.privateSet p).1 = false

def State.resized (s : State) (a : BitmapOps.Grid) (xs : Pool) : State :=
  { s with alloc := { s.alloc with bitmap := a, free := xs } }

-- The untrusted services supply actual allocator operations, their
-- byte lengths, bitmap changes and the borrow of frozen data pages.
-- Only a callback appends a page to the extraction log.
inductive Run (c : Config) (g : Stage) (h : Work) (x : State) :
    Work → State → List Nat → Prop where
  | start (ps : List Nat) (taken : owns g x ps) :
      Run c g h x (ps.foldl (fun i p => i.adopt c p) h)
        (ps.foldl State.adopt x) []
  | system {i y j z target xs} (past : Run c g h x i y xs)
      (op : MemoryOps.Call c i y.alloc j z target)
      (borrow : ∀ n, target = some n → ¬g.frozen n) :
      Run c g h x j { y with alloc := z } xs
  -- The durable allocator can withdraw a free tail during commit.
  -- The system ledger, pending map and all queued pages stay fixed.
  | trim {i y xs bits free} (past : Run c g h x i y xs)
      (durable : g.irreversible.isSome = true)
      (move : FileSpace.Shrink i.disk y.alloc (y.resized bits free).alloc) :
      Run c g h x i (y.resized bits free) xs
  | callback {i y xs bits free} (past : Run c g h x i y xs) (p : Nat)
      (give : BitmapPool.Release (y.alloc.arena i) y.alloc.bitmap p bits free) :
      Run c g h x { i with disk := release i.disk p }
        (y.returned g p bits free) (xs ++ [p])

def Extracted (g : Stage) (h : Work) (xs : List Nat) :=
  xs.Nodup ∧ ∀ p, p ∈ xs → ∃ a, h.disk.journal p = some a ∧
    survives g.source a ∧ Selected g.window g.method a

def Law :=
  ∀ c g id h x, Ready g.window → Sound c g.window.latest id h →
    Aligned c g.window.durable h x → Current h x →
    (∀ ps, owns g x ps → claimed x ps) ∧
    (∀ p a, h.disk.journal p = some a → Selected g.window g.method a →
      Reply g x p) ∧
    ∀ j y xs, Run c g h x j y xs → Extracted g h xs →
      Cleanup c g h j xs ∧ Aligned c g.window.durable j y ∧ Current j y ∧
        (g.irreversible = none → ∀ p, h.adopted p = none → j.adopted p = none)

end MVCC.ServiceOps

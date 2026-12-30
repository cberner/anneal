-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MoveStore

namespace MVCC.MoveTable
open PublicMap Reclaim TreeStorage TableBytes
open MoveGrants (Requests plan)

structure Input where
  typed : Bool
  level : Nat
  view : Option Spec.View
  sum : BitVec 128
  requests : Requests

def before (a : Input) : Root :=
  a.view.map fun t => header t.root a.sum.toNat t.rows.length

def destination (a : Input) := a.view.bind fun t => a.requests t.root

-- The compactor writes the deferred checksum marker into each
-- relocated header. A hit below an unmapped root cannot change it.
def after (a : Input) : Root :=
  a.view.map fun t =>
    match a.requests t.root with
    | none => header t.root a.sum.toNat t.rows.length
    | some q => header q 999 t.rows.length

noncomputable def receiver (f : File) (typed : Bool) (r : Root) :=
  let data := (r.map fun b => Reloc.header (atPage b.page) b.checksum b.count).getD
    Reloc.absent
  if typed then Reloc.typed data else Reloc.tree f.format data

def Legal (f : File) (h : Work) (x : MemoryOps.State) (a : Input) :=
  f.size ≤ 2 ^ 32 ∧ Holds f.format h.disk.arena.store (before a) a.level a.view ∧
  ∀ t, a.view = some t → MoveGrants.Reserved h.disk.arena.store x a.requests t.pages

def Call (f : File) (h : Work) (x : MemoryOps.State) (a : Input)
    (ret recv : Reloc.Data) (m : Reloc.Memory) :=
  Reloc.Decode.Runs MoveMir.program .bytes (plan x a.requests)
    (if a.typed then .typed else .untyped)
    [receiver f a.typed (before a), .map]
    (Reloc.initial (store h.disk.arena.store)) ret recv m

def Successful (f : File) (h : Work) (x : MemoryOps.State) (a : Input)
    (ret recv : Reloc.Data) (m : Reloc.Memory) :=
  ret = Reloc.changed (destination a) ∧ recv = receiver f a.typed (after a) ∧
  (∀ t, a.view = some t →
    let cfg := plan x a.requests
    Reloc.Result f.format (store h.disk.arena.store) cfg a.level t m ∧
    Ordered.Reads false f.format Spec.compareBytes (Reloc.store m)
      (some (Spec.relocate (Reloc.address cfg m) t)) t.rows) ∧
  ∀ other j y, MoveStore.Service f h x other m j y →
    MemoryOps.Run (api f).config h x j y ∧
    Moved f h.disk.arena.store (before a) j.disk.arena.store (after a)

def Law :=
  ∀ f now id h x a, Sound (api f).config now id h →
    MemoryOps.Aligned (api f).config h x → Legal f h x a →
    (∃ ret recv m, Call f h x a ret recv m) ∧
    ∀ ret recv m, Call f h x a ret recv m → Successful f h x a ret recv m

end MVCC.MoveTable

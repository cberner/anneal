-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TablePayment

namespace MVCC.FirstWrite
open PublicMap TableBytes Reclaim Update.Machine
open TreeFlow (Storage)

-- A new tree has no earlier version or writable pages. The input to
-- the controller consists of the query and its service, including one
-- reservation. The same interface serves the directory and the data.
structure Seed where
  page : Spec.Page
  reserve : Spec.Bytes
  key : Blob
  value : Blob
  state : Type
  raw : EditCheck.Case state
  fuel : Nat

def blank : TableCaller.Snapshot := ⟨[], fun _ => none, 0, none, 0⟩

noncomputable def Seed.image (a : Seed) (f : File) :=
  TreeFlow.Grow.written f.format a.reserve (encode a.key) (encode a.value)

noncomputable def Seed.input (a : Seed) (f : File) : FiniteTable.Input :=
  ⟨fun _ => none, blank, ⟨fun _ => false, fun _ _ => ⟨a.page, a.reserve⟩⟩,
    a.key, some a.value, a.state, a.raw, a.fuel, [⟨a.page, some (a.image f)⟩]⟩

noncomputable def Seed.plan (a : Seed) (f : File) :=
  Update.Plan.spawn f.format a.page a.reserve (encode a.key) (encode a.value)

structure Checked (a : Seed) (f : File) : Prop where
  entry : Update.Plan.Installed (insertId false) a.raw.e
  target : a.raw.id = insertId false
  width : a.raw.fixed = false
  layout : a.raw.c = f.format
  pages : TreeFlow.RemovePath.Inputs f.format blank.directory (fun _ => none)
  size : TreeFlow.Grow.Input f.format (encode a.key) (encode a.value)
  room : Storage f.format blank.directory a.page a.reserve
    (Spec.leafSize f.format [(encode a.key, encode a.value)])
  run : (a.input f).trial.adding false f.format Direct.Calls.insertBytes blank.header
    (encode a.key) (encode a.value) (a.plan f) = true

def Delivered (a : Seed) (f : File) (h : Work) (x : MemoryOps.State)
    (j : Work) (y : MemoryOps.State) :=
  PageEvents.Run f (fun _ => none) h x (a.input f).delivered j y

-- Derive the terminal loan, the exact caller root (including its
-- checksum placeholder) and the full transaction event. There is no
-- premise about the caller's output or the updated tree.
def Law :=
  ∀ a f, Checked a f →
    (∀ s, FiniteTable.Accepted f s none (a.input f)) ∧
    ∀ now id h x j y, Sound (api f).config now id h →
      MemoryOps.Aligned (api f).config h x → Delivered a f h x j y →
      ∃ q n out, ∃ result : TableCaller.Completion, let e := (a.input f).edit q n out
        FiniteTable.Returned (a.input f) n out ∧ result.old = none ∧
        result.table = some (header a.page 999 1) ∧
        TableEvents.Call f h x none e result (a.input f).delivered j y ∧
        TableEvents.Installed f h x none e result (a.input f).delivered j y

end MVCC.FirstWrite

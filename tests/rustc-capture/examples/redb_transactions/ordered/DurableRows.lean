-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueueStore

namespace MVCC.DurableRows
open Reclaim Isolation Isolation.Driver QueueIndex

-- store_data_freed_pages_for takes chunks from the back of the
-- vector. Pagination starts at zero for each transaction. There
-- are no callback additions to this already detached vector.
def labels (id : Nat) : Nat → QueueStore.Chunks → List Row
  | _, [] => []
  | n, ps :: rest => ⟨⟨id, n⟩, ps⟩ :: labels id (n + 1) rest

def chunks (ps : List Nat) :=
  QueueStore.write 400 ps (List.replicate ((ps.length + 399) / 400) [])

def store : Vectors → Option (List Row)
  | [] => some []
  | (id, ps) :: vs =>
    (chunks ps).bind fun rows =>
      (store vs).map fun tail => labels id 0 rows ++ tail

def vectors (vs : Vectors) : List Row := vs.map fun e => ⟨⟨e.1, 0⟩, e.2⟩

-- The durable sweep input contains old retirements. The writer's own
-- vector is stored separately and has a strictly newer transaction id.
def recent (durable : Nat) (rs : List Row) :=
  rs.filter fun r => decide (durable < r.key.id)

variable {M : Type}

def Bound (x : World M) (a : Input) (data : List Row) :=
  check x.now .data (vectors a.memory) = true ∧
    store a.memory = some (recent x.window.durable data)

def Law :=
  (∀ vs rs, store vs = some rs →
    (rs.flatMap Row.pages).Perm ((vectors vs).flatMap Row.pages)) ∧
  ∀ M (x : World M) a data system,
    Loaded x .immediate a data system → Bound x a data →
      Matches x .deferred .data (vectors a.memory)

end MVCC.DurableRows

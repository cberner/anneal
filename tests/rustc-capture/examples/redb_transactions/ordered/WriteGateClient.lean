-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import WriteGate
import AllocRunProof
import PageDeviceProof

namespace MVCC.WriteGate.Client
open DeviceCall Pages AllocCells
open Buddy (address stop)

-- Failure of check_page_order never reaches the cache. A storage
-- error follows the very same byte request as a successful write.
theorem order (g p err) : Passes (request g p (.order err)) 24 :=
  ⟨rfl, ⟨rfl, rfl⟩, True.intro⟩

theorem invoked (g : Geometry) (p) (span : SpanRun.Checked g.layout p) :
    Passes (request g p .writable) 24 ∧
    ∀ err, Passes (request g p (.storage err)) 24 := by
  let a := address g.layout (page p)
  let n := stop g.layout (page p) - a
  have positive : a ≤ stop g.layout (page p) := Nat.le_add_right _ _
  have result : Cell.ok (.writable p a n) = .ok (value g p) := by
    have eq : n = capacity g.size p := span.bytes
    rw [eq]
    rfl
  have log : [Effect.checkOrder p, .address p g.layout, .write a n 0] =
      calls g p .writable := by
    have eq : n = capacity g.size p := span.bytes
    rw [eq]
    rfl
  exact ⟨⟨rfl, ⟨result, log⟩, True.intro, positive⟩,
    fun _ => ⟨rfl, ⟨rfl, log⟩, True.intro, positive⟩⟩

end MVCC.WriteGate.Client

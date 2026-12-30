-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import AllocRunClient
import DeviceCallProof
import SpanRunProof
import CeilRunProof

namespace MVCC.AllocRun
open Pages AllocCells DeviceCall
open Buddy (Layout address stop)

private theorem result (g : Geometry) (p : Nat) (tail : List Effect)
    (bytes : stop g.layout (page p) - address g.layout (page p) = capacity g.size p) :
    let a := address g.layout (page p)
    let len := stop g.layout (page p) - a
    Cell.ok (.writable p a len) = .ok (value g p) ∧
    [Effect.unlock, .write a len 1] ++ tail =
      .unlock :: .write a (capacity g.size p) 1 :: tail := by
  dsimp
  rw [bytes]
  exact ⟨rfl, rfl⟩

private theorem passes (g : Geometry) (n p : Nat) (low grow : Bool)
    (bound : SpanRun.Checked g.layout p) :
    Passes (request g n p low grow) 48 := by
  have test : address g.layout (page p) ≤ stop g.layout (page p) :=
    Nat.le_add_right _ _
  cases grow
  · have out := result g p (List.drop 2 (effects g n p low false)) bound.bytes
    exact ⟨rfl, out.1, out.2, rfl, True.intro, test⟩
  · have out := result g p (List.drop 2 (effects g n p low true)) bound.bytes
    exact ⟨rfl, out.1, out.2, rfl, True.intro, test⟩

theorem law : Law := by
  intro g n p size low grow
  have ord := size.valid.2.1
  have supported := size.order ▸ ord
  have bounds := GrantSize.law.2.2 g.size n size.positive supported
  obtain ⟨enough, minimum⟩ := bounds.2 p size.order
  have width := SpanRun.law g.layout p ord size.limit
  have upper : stop g.layout (page p) - address g.layout (page p) < SpanRun.word :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) size.limit
  rw [width.bytes] at upper
  exact ⟨DeviceCall.law _ _ _ Links.law.allBuddyMir.link_allocateHelper _
      (passes g n p low grow width),
    (CeilRun.law _ supported).1, width, bounds.1, enough, minimum,
    Nat.lt_of_le_of_lt enough upper⟩

end MVCC.AllocRun

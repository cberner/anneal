-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedCalls

namespace MVCC.OrderedCalls.Client
open Isolation PublicMap

def zero : Point.Guard := ⟨⟨⟨0, 0, 0⟩, [0]⟩, 1, 0⟩

theorem observations :
    value (.tagged 0 [.tagged 0 []]) = some none ∧
    value (Point.Reply.hit zero).result = some (some []) ∧
    value (Point.Reply.hit { zero with size := 1 }).result = none ∧
    value (Point.err (.word 4)) = none := ⟨rfl, rfl, rfl, rfl⟩

variable {f : File} {s : Store} {v : Option Spec.View} {xs : Rows}

theorem lookup (law : Law) (reads : Ordered.Reads false f.format Spec.compareBytes
    (TableBytes.store s) v xs) {req k out} (call : PointCall f s v req k out) :
    value out = some (get xs k) := by
  obtain ⟨_, seen, unique⟩ := (law f s v xs reads).point k req
  rw [(unique _).mp call, seen]

theorem bothEnds (law : Law) (reads : Ordered.Reads false f.format Spec.compareBytes
    (TableBytes.store s) v xs) {out}
    (call : RangeCall f s v .unbounded .unbounded false [false, true] out) :
    out.map (observe f s) =
      (consume (scan xs .unbounded .unbounded false) [false, true]).map some := by
  obtain ⟨_, seen, unique⟩ := (law f s v xs reads).bounds
    .unbounded .unbounded trivial trivial false [false, true]
  rw [(unique _).mp call, seen]

end MVCC.OrderedCalls.Client

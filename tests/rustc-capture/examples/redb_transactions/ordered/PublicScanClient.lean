-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicScan

namespace MVCC.PublicScan.Client
open Isolation TableBytes

-- Starting at the high end, then taking the low end, exhausts the
-- two-entry range. The next request can come from either end.
theorem mixed (law : Law) (a b : Spec.Entry) (d : Bool) :
    (Scan.normal [a, b] ([false, true, d].map (side true))).map reply =
      [some (some (entry b)), some (some (entry a)), some none] := by
  rw [law.1]
  cases d <;> rfl

theorem error (p : Spec.Page) : reply (.error p) ≠ reply .done := by
  intro eq
  cases eq

theorem atGap (law : Law) (f : PublicMap.File) (seek : Gap.Seek) (l r : PublicMap.Rows)
    (cut : Scan.Cut Spec.compareBytes (position seek) l r) :
    let g := Gap.start (PublicMap.api f) (l ++ r) seek
    g.entry .next = r.head?.map entry ∧ g.entry .prev = l.getLast?.map entry := by
  rw [law.2 f seek l r cut]
  exact ⟨List.head?_map, List.head?_map.trans (by rw [List.head?_reverse])⟩

end MVCC.PublicScan.Client

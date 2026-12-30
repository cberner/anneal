-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TrimRecord
import TrimCut

namespace MVCC.TrimBatch
open FileSpace TrimRecord TrimCut BitmapOps TypedCalls

-- A resize of the last region starts at the new end. Thread the
-- exact bits from one record_alloc_inner stack into the next.
-- Each stack carries its address, including the block order.
inductive Script (r : MergePlan.Region) (region : Nat) :
    Nat → Nat → Grid → List (M1.Page × List Call) → Grid → Prop where
  | endAt {i a} : Script r region i i a [] a
  | next {p : M1.Page} {hi a b c ts rest} (same : p.region = region)
      (used : Bound a p ts) (result : Checked r a p ts b)
      (more : Script r region p.stop hi b rest c) :
      Script r region p.start hi a ((p, ts) :: rest) c

def Law :=
  (∀ r region lo hi a b, RegionLimits.Contains r region a →
    (Remove region lo hi a b ↔ ∃ stacks, Script r region lo hi a stacks b)) ∧
  (∀ r region lo hi a records b c, Script r region lo hi a records b →
    Script r region lo hi a records c → b = c) ∧
  ∀ d s l, Ready d s l → ∀ force a xs,
    let k := reduction force s l
    k ≠ 0 → BitmapPool.Contents a xs →
    (Resize s l k a xs ↔ ∃ stacks,
      Script l.region l.last (l.width - k) l.width s.alloc.bitmap stacks a) ∧
    ∀ stacks, Script l.region l.last (l.width - k) l.width s.alloc.bitmap stacks a →
      Applied d s l (s.resized a xs) (TrimPolicy.smaller l k)

end MVCC.TrimBatch

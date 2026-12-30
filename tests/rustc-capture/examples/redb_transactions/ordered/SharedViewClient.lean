-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SharedView

namespace MVCC.SharedView.Client
open Isolation PublicMap PublicIsolation OrderedCalls

-- A nonempty value in just one continuation would refute isolation,
-- even if the other side returned a valid guard of a different size.
theorem unchanged {f : File} {v : Option Spec.View} {xs : Rows} {s t : Store}
    (same : EqualCalls f v xs s t) {k a b left right}
    (first : PointCall f s v a k left) (second : PointCall f t v b k right)
    (miss : value left = some none) (bs : Blob) :
    value right ≠ some (some bs) := by
  have eq := (same.get k a b).2.2 _ _ first second
  rw [← eq.1, miss]
  intro bad
  cases bad

-- Agreement is useful even when the successful caller never created
-- a second reader. Each continuation may have no further operations.
theorem now (law : Law) (f : File) (x : GuardOps.State) (s : ServiceOps.State)
    (ok : Valid (api f) x) (mem : NativeDispatch.Usable (api f) x s)
    (tree : OrderedTrees.Directory f x.store x.current.user.root)
    (openSlot : bindingAt f x = some none)
    (own : x.acquire.owns x.db.readers.next x.db.readers.first x.current.user) :
    EqualCalls f none [] x.store x.store := by
  obtain ⟨_, _, _, _, _, _, _, all⟩ := law f x s ok mem tree
  have retained : Retained f x s [] x.acquire s x.db.readers.first x.current.user :=
    ⟨.nil, own⟩
  have facts := all _ _ _ _ _ _ _ _ _ _ retained retained
  have both := facts.2.1 (by rw [openSlot]; rfl)
  rw [(facts.2.2 openSlot).1, (facts.2.2 openSlot).2] at both
  exact both

end MVCC.SharedView.Client

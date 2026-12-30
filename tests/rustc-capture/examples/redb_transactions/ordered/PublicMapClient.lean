-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicMap
import TreeStorageClient

namespace MVCC.PublicMap.Client
open Isolation TreeStorage.Client

-- The same view must answer both lookups. A present value with zero
-- bytes, a missing key and a missing root are three different cases.
theorem emptyValue (law : Law) (f : File) (size : f.size = 12) :
    (api f).traverse disk root (.point []) (.point (some [])) ∧
    (api f).traverse disk root (.point [0]) (.point none) ∧
    (api f).traverse disk root (.scan .unbounded .unbounded false)
      (.rows [([], [])]) ∧
    ¬ (api f).present disk none := by
  have tree : (api f).tableTree disk root [([], [])] := by
    have cfg : f.format = ⟨12, none, none, f.format.lt⟩ := by
      unfold File.format Spec.byteKeys File.layout
      rw [size]
    change Tree f disk root [([], [])]
    refine ⟨0, some table, ?_, rfl⟩
    rw [cfg]
    exact placed _
  have observe := (law f).1.observe _ _ _ tree
  exact ⟨observe (.point []), observe (.point [0]),
    observe (.scan .unbounded .unbounded false), fun eq => Bool.false_ne_true eq⟩

end MVCC.PublicMap.Client

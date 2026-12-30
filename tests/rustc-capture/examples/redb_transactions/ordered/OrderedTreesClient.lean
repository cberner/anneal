-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedTrees
import TreeStorageClient

namespace MVCC.OrderedTrees.Client
open Isolation PublicMap TreeStorage OrderedCalls

-- A lookup under an empty directory root really does run. It cannot
-- produce the descriptor of an existing empty table.
theorem noTable (law : Law) (f : File) (s : Store) (req : Point.ReadArgs) :
    ∃ raw, PointCall f s none req f.name raw ∧ openResult raw ≠ some none := by
  have ready := (law.2 f).directory s none 0 none ⟨trivial, rfl⟩
  obtain ⟨out, got⟩ := (ready.2 req).1
  refine ⟨out, got, ?_⟩
  rw [(ready.2 req).2 out got]
  intro eq
  cases eq

open TreeStorage.Client

theorem get (law : Law) (f : File) (size : f.size = 12) (req : Point.ReadArgs) :
    ∃ raw, PointCall f TreeStorage.Client.disk (some TreeStorage.Client.table) req [] raw ∧
      value raw = some (some []) := by
    have cfg : f.format = ⟨12, none, none, f.format.lt⟩ := by
      unfold File.format Spec.byteKeys File.layout
      rw [size]
    have stored : Holds f.format disk root 0 (some table) := by
      rw [cfg]
      exact placed _
    obtain ⟨raw, read, call⟩ :=
      ((law.2 f).table _ _ _ _ _ stored rfl).calls.point [] req
    exact ⟨raw, (call raw).mpr rfl, read⟩

end MVCC.OrderedTrees.Client

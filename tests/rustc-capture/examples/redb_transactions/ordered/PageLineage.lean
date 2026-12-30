-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageEvents

namespace MVCC.PageLineage
open PublicMap Reclaim PageEvents TableBytes

-- Every live page in the resulting view either belongs to the
-- current writer or was present byte-for-byte at the start. In
-- the latter case no delivery touched it, even transiently.
def Origin (old : Spec.Store) (v : PageEvents.Version) (j : Work) (p : Spec.Page) :=
  number p ∈ j.ledger.members ∨
  (readAt old v p = old p ∧ ∀ e ∈ v, number p ≠ number e.target)

def Unaffected (v : PageEvents.Version) (s : Store) (root : Root) (links : Links) :=
  ∀ e ∈ v, ¬Reach links s (seed root) (number e.target)

def Law :=
  ∀ f now id base h x v j y, Sound (api f).config now id h →
    MemoryOps.Aligned (api f).config h x → Run f base h x v j y →
    (Consistent h.disk.arena.store base →
      ∀ p bs, readAt base v p = some bs → Origin base v j p) ∧
    ∀ root links, Unaffected v h.disk.arena.store root links →
      Frame links (seed root) h.disk.arena.store j.disk.arena.store

end MVCC.PageLineage

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Redb.EncodedWrites
public import Anneal.Redb.LeafUpdate

@[expose] public section

namespace Anneal.Redb.Encode

/-- Root-leaf insertion, replacement or removal with the concrete output
image. Derive the abstract lookup law and tree validity from the write
and the local search and width conditions. -/
theorem update_leaf {fmt ord s t root key left right old new p flag tail}
    (before : ValidTree fmt ord s root (left ++ (slot key old ++ right)))
    (gap : Gap ord key left right)
    (write : Written s t p (leaf fmt flag (left ++ (slot key new ++ right)) ++ tail))
    (input : LeafInput fmt (left ++ (slot key new ++ right))) :
    ∃ after : ValidTree fmt ord t (some p) (left ++ (slot key new ++ right)),
      Update (contents before) (contents after) key new old :=
  written_leaf_update before gap write (read_leaf flag tail input.count input.widths input.limits)
    (input.fits flag tail)

end Anneal.Redb.Encode

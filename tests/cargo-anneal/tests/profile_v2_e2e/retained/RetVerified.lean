-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetDistances
public import RetValueStart

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

/-- Operational refinement on the unmodified retained_after_removals
unit. The endpoint readers and the mapper's backing storage and protector
discipline are separate obligations. All slice iterations and the exact
row edit, including the empty removal case, are handled here. -/
theorem retained_from_reads [UnitEntry] {a : Arguments} {s : StateTb} {fmt : Layout} {raw : Bytes}
    {xs : List Entry} {ids : List Nat}
    (page : Page s a.handle fmt raw xs.length) (h : Ready a s)
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit) (len : ids.length = a.n.toNat)
    (validIds : Retained.ValidIndices xs.length 0 ids)
    (memory : Storage a s fmt raw xs.length ids)
    (ends : EndReaders fmt raw xs.length) :
    ∃ kept cut z, Retained.Erases 0 xs ids kept cut ∧
      Steps selected (a.atInput s) (a.atResult z kept.length (payloadBytes kept)) ∧
      Restorable a s z ∧ Page z a.handle fmt raw xs.length :=
  retained page h decoded fits small len validIds memory ((ends.readers fits small).columns small)

end Removals

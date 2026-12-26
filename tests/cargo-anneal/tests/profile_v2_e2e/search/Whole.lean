-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import SearchSubslice
public import LeafEnd

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

variable {fmt : Layout} {raw q : Bytes} {xs : List Entry} {s : StateTb}
    {ac : Val} {a : Frame}

/-- Concrete execution of the pinned key_unchecked, including both indexing
helpers. The result views precisely the bytes recovered by the page decoder. -/
theorem leaf_keys (decode : decodePage fmt raw = some (.leaf xs))
    (table : Table s ac raw) (widths : Widths s.mem ac fmt) :
    KeyBody s ac (keys xs) :=
  key_body decode table (endpoints table widths _)

/-- Given a decoded page and its borrowed accessor, execute the selected
position implementation and return the lower bound and membership flag. -/
theorem leaf_position (decode : decodePage fmt raw = some (.leaf xs))
    (table : Table s a.args.accessor raw) (widths : Widths s.mem a.args.accessor fmt)
    (sorted : Ascending byteSlices xs) (kind : a.fixed = false)
    (input : Inputs s a.args (keys xs).length q) :
    ∃ u r, Steps a.prog (a.positionBegin s) (a.exit u r) ∧ Stable s u ∧
      position byteSlices q (keys xs) = some r ∧ r = rank byteSlices q (keys xs) := by
  let ordered := keys_sorted sorted
  let ⟨u,steps,keep⟩ := bytes_position (a := a) kind
    (key_read (leaf_keys decode table widths)) input ordered
  exact ⟨u,_,steps,keep,position_correct ordered input.header.fit q,rfl⟩

/-- Relate the Option<usize> returned by find_key to the map. -/
theorem leaf_find_key (decode : decodePage fmt raw = some (.leaf xs))
    (table : Table s a.args.accessor raw) (widths : Widths s.mem a.args.accessor fmt)
    (sorted : Ascending byteSlices xs) (kind : a.fixed = false)
    (input : Inputs s a.args (keys xs).length q) :
    ∃ u i, Steps a.prog (a.findBegin s) (a.returned u i) ∧ Stable s u ∧
      findKey byteSlices q xs = some i ∧ valueAt xs i = some (lookup byteSlices q xs) :=
  bytes_find_key sorted kind (key_read (leaf_keys decode table widths)) input

end Search

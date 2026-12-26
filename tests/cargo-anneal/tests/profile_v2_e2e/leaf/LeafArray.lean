-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafIds
public import ReadBase

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

noncomputable abbrev endType (index : Nat) :=
  (Anneal.MirWp.Borrowed.get keyEndBody.locals index).getD .unsupported

noncomputable abbrev arrayResultTy := endType 30
noncomputable abbrev branchTy := endType 33
noncomputable abbrev optionalSliceTy := endType 34

abbrev tableAt (i : Nat) := 4 + 4 * i

def wordValue (bs : Bytes) := bs.foldr (fun b n => b.toNat + 256*n) 0

structure OffsetAt (raw : Bytes) (i x : Nat) : Prop where
  bound : tableAt i + 4 ≤ raw.length
  word : wordValue ((raw.drop (tableAt i)).take 4) = x

end Search

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsFinalFrame
public import RetPage

@[expose] public section

namespace Insert.Tail

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {e : Tail} {s : StateTb} {n : Nat}

abbrev castLeft (e : Tail) (s : StateTb) (n : Nat) :=
  outer.atPc s 2 33 3
    (e.ls Search.unit unset unset (live (wide n)) dead dead dead dead unset dead) e.clean

abbrev hadRight (e : Tail) (s : StateTb) (n : Nat) :=
  outer.atPc s 2 33 6
    (e.ls Search.unit unset unset (live (wide n)) dead dead unset (word e.extra) unset dead) e.clean

abbrev converted (e : Tail) (s : StateTb) (n : Nat) :=
  outer.atPc s 2 33 8
    (e.ls Search.unit unset unset (live (wide n)) dead dead (live (wide e.extra)) dead unset dead)
    e.clean

abbrev joined (e : Tail) (s : StateTb) (n : Nat) :=
  outer.atPc s 2 34 1
    (e.ls Search.unit unset (live (wide (n + e.extra))) (live (wide n)) dead dead
      (live (wide e.extra)) dead unset dead) e.clean

abbrev withBound (e : Tail) (s : StateTb) (n : Nat) :=
  outer.atPc s 2 35 0
    (e.ls Search.unit unset (live (wide n)) dead dead dead dead dead unset
      (live (wide 4294967295))) e.clean

abbrev high (e : Tail) (s : StateTb) (yes : Bool) :=
  outer.atPc s 2 35 1 (e.ls Search.unit (flag yes) unset dead dead dead dead dead unset unset)
    e.clean

theorem cast (e : Tail) (s : StateTb) (a : Fits n) (b : Fits e.extra) :
    Steps prog (e.seen s n) (e.converted s n) := by
  refine Steps.thenDo (t := e.castLeft s n) ?_ (Steps.thenDo (t := e.hadRight s n) ?_ ?_)
  · let mid := outer.atPc s 2 33 1
      (e.ls Search.unit unset unset unset (word n) dead dead dead unset dead) e.clean
    refine Steps.move (t := mid) rfl ?_
    exact Steps.move (assignAt rfl rfl rfl rfl rfl rfl (Insert.widen rfl a)
      (wideValid a) rfl rfl rfl rfl) (Steps.one rfl)
  · let mid := outer.atPc s 2 33 5
      (e.ls Search.unit unset unset (live (wide n)) dead dead unset unset unset dead) e.clean
    exact Steps.move rfl (Steps.move (t := mid) rfl
      (Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl b.valid rfl rfl rfl rfl)))
  · exact Steps.move (assignAt rfl rfl rfl rfl rfl rfl (Insert.widen rfl b)
      (wideValid b) rfl rfl rfl rfl) (Steps.one rfl)

end Insert.Tail

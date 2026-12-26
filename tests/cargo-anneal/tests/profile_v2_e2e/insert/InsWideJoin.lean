-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsScale

@[expose] public section

namespace Insert.Tail

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


variable {n : Nat}

theorem checkedTotal (e : Tail) (s : StateTb) (h : Fits (n + e.extra)) :
    Steps prog (e.seen s n) (e.withBound s (n+e.extra)) := by
  have a : Fits n := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have b : Fits e.extra := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  refine (e.cast s a b).thenDo (Steps.thenDo (t := e.joined s n) ?_ ?_)
  · let active := fun bb pc pair => outer.atPc s 2 bb pc
      (e.ls Search.unit unset unset (live (wide n)) dead dead (live (wide e.extra)) dead pair dead)
      e.clean
    refine Steps.move (t := active 33 9 (live (widePair (n + e.extra)))) ?_ ?_
    · exact assignAt rfl rfl rfl rfl rfl rfl
        (Removals.checked (.inr rfl) rfl rfl (wideAdd a b h)) (widePairValid h) rfl rfl rfl rfl
    refine Steps.move (t := active 34 0 (.partialTuple [some (wide (n + e.extra)),none])) rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl (wideValid h) rfl rfl rfl rfl)
  · let ready := outer.atPc s 2 34 4
      (e.ls Search.unit unset (live (wide (n+e.extra))) dead dead dead dead dead unset unset) e.clean
    refine Steps.move rfl (Steps.move rfl (Steps.move (t := ready) rfl (Steps.one ?_)))
    exact eval_core (s'' := ready) (x := wide 4294967295) (tag := .none)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (write_at (wideValid (by unfold Fits; decide)) rfl rfl rfl rfl)

end Insert.Tail

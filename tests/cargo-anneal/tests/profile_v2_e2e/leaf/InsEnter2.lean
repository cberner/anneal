-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsFrame

@[expose] public section

namespace Insert.Make

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

variable {a : Make} {s : StateTb} {raw : Bytes}

abbrev flagPc (a : Make) (s : StateTb) (bb pc : Nat) (tmp test : LocalSlot) :=
  a.k.atPc s leafConstructorId bb pc ([unset,live a.page,live a.key,live a.val,tmp,test,dead,dead,dead,dead,unset,unset,dead,
    unset,dead,dead,dead,dead,dead,unset] ++ assertEqSlots ++
      List.replicate 12 dead ++ [unset] ++ assertEqCopies) a.clean

theorem skipDebug (a : Make) (s : StateTb) :
    Steps prog (a.initial s) (a.flagPc s 6 2 dead dead) := by
  refine Steps.move (t := a.flagPc s 0 1 unit dead) rfl ?_
  refine Steps.move (t := a.flagPc s 0 2 unit unset) rfl ?_
  refine Steps.move (t := a.flagPc s 0 3 unit (flag false)) rfl ?_
  refine Steps.move (t := a.flagPc s 5 0 unit unset) rfl ?_
  refine Steps.move (t := a.flagPc s 5 1 unit unset) rfl ?_
  refine Steps.move (t := a.flagPc s 6 0 unit unset) rfl ?_
  refine Steps.move (t := a.flagPc s 6 1 unit dead) rfl ?_
  exact Steps.one rfl

theorem enter (a : Make) (s : StateTb) :
    Steps prog (a.initial s) (a.atBuf s 9 unset dead .none) := by
  let here := a.k.atPc s leafConstructorId 6 5
    (a.slots unset unset unset unset dead dead dead dead dead dead dead dead dead) a.clean
  have opened : Steps prog (a.flagPc s 6 2 dead dead) here :=
    Steps.move rfl (Steps.move rfl (Steps.one rfl))
  refine (a.skipDebug s).thenDo (opened.thenDo ?_)
  exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

end Insert.Make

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

@[expose] public section

namespace Insert.Tail

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


abbrev left (e : Tail) (s : StateTb) (pc : Nat) (out free extra x y : LocalSlot) :=
  outer.atPc s 2 37 pc (e.head out free extra ++ List.replicate 8 dead ++
    [unset,dead,unset,x,y]) e.clean

abbrev compareAt (e : Tail) (s : StateTb) :=
  e.left s 9 unset (word e.free) (word e.extra) (word e.extra) (word e.free)

theorem tooLarge (e : Tail) (s : StateTb) :
    Steps prog (e.endGuard s true) (e.failed s) := by
  let init := outer.atPc s 2 36 3 (e.head (flag false) (word e.free) (word e.extra) ++
    [Search.unit,unset,dead,dead,dead,dead,dead,dead,unset,dead,unset,dead,dead]) e.clean
  let part := outer.atPc s 2 36 5 (e.head (flag false) (word e.free) (word e.extra) ++
    Inspect.tail29.drop 24) e.clean
  refine Steps.thenDo (t := init) ?_ (Steps.thenDo (t := part) ?_ ?_)
  · exact Steps.move rfl (Steps.move rfl (Steps.one rfl))
  · exact Steps.move rfl (Steps.one rfl)
  · exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

theorem setupCompare (e : Tail) (s : StateTb) (extra : Fits e.extra) (free : Fits e.free) :
    Steps prog (e.endGuard s false) (e.compareAt s) := by
  let mid := outer.atPc s 2 37 3
    (e.ls Search.unit unset dead dead dead dead dead dead unset dead) e.clean
  let pre := e.left s 6 unset (word e.free) (word e.extra) unset dead
  let last := e.left s 8 unset (word e.free) (word e.extra) (word e.extra) unset
  refine Steps.thenDo (t := mid) ?_ (Steps.thenDo (t := pre) ?_ ?_)
  · exact Steps.move rfl (Steps.move rfl (Steps.one rfl))
  · exact Steps.move rfl (Steps.move rfl (Steps.one rfl))
  · refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl rfl extra.valid rfl rfl rfl rfl) ?_
    exact Steps.move (t := last) rfl
      (Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl free.valid rfl rfl rfl rfl))

theorem answer (e : Tail) (s : StateTb) (extra : Fits e.extra) (free : Fits e.free) :
    Steps prog (e.endGuard s false) (e.ended s (decide (e.extra ≤ e.free))) := by
  let result := flag (decide (e.extra ≤ e.free))
  let mid := e.left s 10 result (word e.free) (word e.extra) unset unset
  let endStage := e.left s 12 result (word e.free) (word e.extra) dead dead
  refine (e.setupCompare s extra free).thenDo (Steps.move (t := mid) ?_ ?_)
  · exact assignAt rfl rfl rfl rfl rfl rfl
      (Insert.compare (.inr (.inr rfl)) rfl rfl (leq extra free)) rfl rfl rfl rfl rfl
  · exact Steps.move rfl (Steps.move (t := endStage) rfl (Steps.move rfl (Steps.one rfl)))

end Insert.Tail

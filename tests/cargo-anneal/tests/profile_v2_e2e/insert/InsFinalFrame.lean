-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsStored
public import InsCast

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


/-- Mode after both widths have been borrowed into consecutive spills. -/
structure Tail where
  f : Inspect
  id : Nat
  free : Nat

namespace Tail

abbrev extra (e : Tail) := e.f.d.total
abbrev head (e : Tail) (out free extra : LocalSlot) :=
  e.f.head out (Inspect.slot (e.id+1)) (Inspect.slot (e.id+2)) (Inspect.slot e.id) ++
    [dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,unset,
     dead,dead,dead,dead,dead,dead,dead,dead,dead,unset,
     free,dead,dead,dead,dead,dead,dead,unset,
     extra,dead,dead,dead,dead,unset,dead,dead,dead,dead,unset,dead,dead,dead,dead,unset]

abbrev ls (e : Tail) (guard cmp sum x count loan y copy carry max : LocalSlot) :=
  e.head unset (word e.free) (word e.extra) ++
    [guard,cmp,sum,x,count,loan,y,copy,carry,max,unset,dead,dead]

abbrev tags (e : Tail) (t : TbTagVal) :=
  e.f.labels .none .none .none ++ List.replicate 50 .none ++ [t] ++ List.replicate 7 .none

abbrev clean (e : Tail) := e.tags .none

abbrev ready (e : Tail) (s : StateTb) :=
  outer.atPc s 2 32 2 (e.ls dead dead dead dead dead dead dead dead unset dead) e.clean

abbrev request (e : Tail) (s : StateTb) :=
  outer.atPc s 2 32 8 (e.ls Search.unit unset unset unset unset unset dead dead unset dead) e.clean

abbrev ask (e : Tail) (s : StateTb) (t : TbTagVal) :=
  outer.atPc s 2 32 9
    (e.ls Search.unit unset unset unset unset (live (Inspect.addr e.id)) dead dead unset dead)
    (e.tags t)

abbrev seen (e : Tail) (s : StateTb) (n : Nat) :=
  outer.atPc s 2 33 0 (e.ls Search.unit unset unset unset (word n) unset dead dead unset dead)
    e.clean

abbrev endGuard (e : Tail) (s : StateTb) (yes : Bool) :=
  outer.atPc s 2 (if yes then 36 else 37) 0
    (e.ls Search.unit unset unset dead dead dead dead dead unset unset) e.clean

abbrev failed (e : Tail) (s : StateTb) :=
  outer.atPc s 2 38 0 (e.head (flag false) dead dead ++ Inspect.tail29.drop 24) e.clean

abbrev ended (e : Tail) (s : StateTb) (yes : Bool) :=
  outer.atPc s 2 37 14 (e.head (flag yes) dead dead ++ Inspect.tail29.drop 24) e.clean

end Tail
end Insert

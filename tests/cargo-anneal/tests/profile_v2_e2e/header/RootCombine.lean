-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RootExtract

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.KeyOrder Captured Anneal.MirWp.Borrowed
open Anneal.MirWp.ReadState

namespace Pack

abbrev mid (k : Link) (s : StateTb) (r i o bb pc : Nat)
    (value : Nat) (a b c d e f : LocalSlot) :=
  k.atPc s 2 bb pc [unset,live (page r i o),live (long value),dead,dead,
    a,b,dead,dead,unset,unset,c,d,e,f,unset,unset,dead] tags

abbrev atOrder (k : Link) (s : StateTb) (r i o : Nat) :=
  mid k s r i o 4 0 (row r i) dead dead unset unset (live (long o)) unset

abbrev shiftLast (k : Link) (s : StateTb) (r i o : Nat) :=
  mid k s r i o 5 0 (row r i) dead dead unset (live (long (top5 o))) dead dead

abbrev whole (k : Link) (s : StateTb) (r i o : Nat) :=
  mid k s r i o 5 4 (packed r i o) dead dead dead dead dead dead

variable (k : Link) (s : StateTb) {r i o : Nat}

theorem fetch_order (r i : Nat) (ho : Octet o) :
    Steps (prog 2) (shiftFirst k s r i o) (atOrder k s r i o) := by
  let pos := mid k s r i o 3
  let val := live (long (region r))
  let st := pos 9 (row r i) dead dead unset unset unset (live (field .i8 o))
  refine Steps.move (t := pos 1 (cut i) val unset dead dead dead dead)
    (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inr (.inl rfl)) rfl rfl (shift_region r)) (field_valid (region64 r))
      rfl rfl rfl rfl) ?_
  refine Steps.move (t := pos 2 (cut i) val dead dead dead dead dead) rfl ?_
  refine Steps.move (t := pos 3 (row r i) unset dead dead dead dead dead)
    (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inl rfl) rfl rfl (add_region r i)) (field_valid (row64 r i))
      rfl rfl rfl rfl) ?_
  refine Steps.move (t := pos 4 (row r i) dead dead dead dead dead dead) rfl ?_
  refine Steps.move (t := pos 5 (row r i) dead dead unset dead dead dead) rfl ?_
  refine Steps.move (t := pos 6 (row r i) dead dead unset unset dead dead) rfl ?_
  refine Steps.move (t := pos 7 (row r i) dead dead unset unset unset dead) rfl ?_
  refine Steps.move (t := pos 8 (row r i) dead dead unset unset unset unset) rfl ?_
  refine Steps.move (t := st)
    (assignAt rfl rfl rfl rfl rfl rfl rfl (field_valid ho) rfl rfl rfl rfl) ?_
  exact Steps.one (eval_core (s'' := st) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (widen st 13 (.inr rfl) ho (byte64 ho)) (write_at (field_valid (byte64 ho)) rfl rfl rfl rfl))

theorem check_last (r i : Nat) (ho : Octet o) :
    Steps (prog 2) (atOrder k s r i o) (shiftLast k s r i o) := by
  let pos := mid k s r i o 4
  let val := live (long (top5 o))
  refine Steps.move (t := pos 1 (row r i) dead dead unset unset (live (long o)) dead) rfl ?_
  refine Steps.move (t := pos 2 (row r i) dead dead unset val unset dead)
    (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inr (.inr rfl)) rfl rfl (trim_order (byte64 ho))) (field_valid (top64 o))
      rfl rfl rfl rfl) ?_
  refine Steps.move (t := pos 3 (row r i) dead dead unset val dead dead) rfl ?_
  refine Steps.move rfl ?_
  refine Steps.move rfl ?_
  exact Steps.one rfl

theorem combine (r i o : Nat) :
    Steps (prog 2) (shiftLast k s r i o) (whole k s r i o) := by
  let pos := mid k s r i o 5
  let val := live (long (order o))
  refine Steps.move (t := pos 1 (row r i) dead dead val unset dead dead)
    (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inr (.inl rfl)) rfl rfl (shift_order o)) (field_valid (order64 o))
      rfl rfl rfl rfl) ?_
  refine Steps.move (t := pos 2 (row r i) dead dead val dead dead dead) rfl ?_
  refine Steps.move (t := pos 3 (packed r i o) dead dead unset dead dead dead)
    (assignAt rfl rfl rfl rfl rfl rfl
      (binary (.inl rfl) rfl rfl (add_order r i o)) (field_valid (packed_ok r i o))
      rfl rfl rfl rfl) ?_
  exact Steps.one rfl

end Pack
end Branch

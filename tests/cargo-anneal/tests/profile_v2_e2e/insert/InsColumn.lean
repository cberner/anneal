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
public import WidthRead

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec
open Search.Spill (Slot)
open Search (widthTy)

theorem widthReadable {w : Option Nat} (ok : checkValV2 (optWidth w) widthTy = true) :
    Readable widthTy (optWidth w) Spill.layout := by
  refine ⟨⟨rfl,rfl,Codec.width w,Codec.encWidth ok,?_,Codec.decWidth ok⟩,rfl,rfl,rfl,rfl,?_⟩
  · cases w <;> rfl
  · cases w <;> exact fun _ _ => rfl

def field (w : Option Nat) (ok : checkValV2 (optWidth w) widthTy = true) : Slot :=
  ⟨w,label w,widthReadable ok,by
    unfold stored
    rw [show profileV2TargetEndian = .little from rfl,Codec.encWidth ok]
    cases w <;> rfl⟩

/-- The first test promotes the key width. The second test also has
the key slot in scope. All offsets are taken from the captured body. -/
structure Column where
  f : Inspect
  id : Nat
  free : Nat
  prev : Option Nat

namespace Column

abbrev second (c : Column) := c.prev.isSome
abbrev pc (c : Column) (k : Nat) := (if c.second then 26 else 20) + k
abbrev start (c : Column) := if c.second then 2 else 3
abbrev src (c : Column) := if c.second then 4 else 3
abbrev dst (c : Column) := if c.second then 50 else 45
abbrev tmp (c : Column) := if c.second then 49 else 44
abbrev width (c : Column) := if c.second then c.f.d.fmt.valueWidth else c.f.d.fmt.keyWidth
abbrev fee (c : Column) := Space.lane c.width
abbrev entry (c : Column) (ok : WidthsOk c.f.d.fmt) : Slot :=
  field c.width (by unfold width; split <;> first | exact ok.val | exact ok.key)

abbrev empty : List LocalSlot := [dead,dead,dead,dead,unset]

abbrev slots (c : Column) (a : Nat) (ws : LocalSlot) (row : List LocalSlot) :=
  (match c.prev with
  | none => c.f.head unset ws (live c.f.d.wv) (Inspect.slot c.id)
  | some first => c.f.head unset (Inspect.slot first) ws (Inspect.slot c.id)) ++
    [dead,dead,dead,dead,dead,dead,dead,dead,dead,dead,unset,
     dead,dead,dead,dead,dead,dead,dead,dead,dead,unset,
     Borrowed.word c.free,dead,dead,dead,dead,dead,dead,unset,
     Borrowed.word a,dead,dead,dead,dead,unset] ++
    (if c.second then empty ++ row else row ++ empty) ++ Inspect.tail29.drop 24

abbrev tags (c : Column) (w ref : TbTagVal) :=
  if c.second then c.f.labels .none w .none ++ List.replicate 42 .none ++
    [ref] ++ List.replicate 15 .none
  else c.f.labels w c.f.d.tv .none ++ List.replicate 37 .none ++ [ref] ++ List.replicate 20 .none

abbrev prior (c : Column) (s : StateTb) (a : Nat) :=
  outer.atPc s 2 (c.pc 0) c.start (c.slots a (live (optWidth c.width)) empty)
    (c.tags (label c.width) .none)

abbrev testing (c : Column) (s : StateTb) (a : Nat) :=
  outer.atPc s 2 (c.pc 0) (c.start + 3)
    (c.slots a (live (optWidth c.width)) [Search.unit,unset,unset,dead,unset])
    (c.tags (label c.width) .none)

abbrev borrowed (c : Column) (s : StateTb) (a i : Nat) (t : TbTagVal) :=
  outer.atPc s 2 (c.pc 0) (c.start + 4)
    (c.slots a (Inspect.slot i) [Search.unit,unset,live (Inspect.addr i),dead,unset])
    (c.tags .none t)

abbrev check (c : Column) (s : StateTb) (a i : Nat) (absent : Bool) :=
  outer.atPc s 2 (c.pc 1) 0
    (c.slots a (Inspect.slot i) [Search.unit,flag absent,unset,dead,unset])
    (c.tags .none .none)

abbrev after (c : Column) (s : StateTb) (a i : Nat) :=
  outer.atPc s 2 (c.pc 6) 2 (c.slots a (Inspect.slot i) empty) (c.tags .none .none)

end Column
end Insert

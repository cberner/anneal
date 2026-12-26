-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsReadLength
public import RetEdgeMath

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


abbrev need (f : Inspect) (id : Nat) (v : Val) (cap : Nat) (used loan : LocalSlot) :=
  f.costs id unset (Borrowed.word cap) dead (live v) dead used loan

abbrev beforeUsed (f : Inspect) (s : StateTb) (id : Nat) (v : Val) (t : TbTagVal) (cap : Nat) :=
  outer.atPc s 2 15 3 (f.need id v cap unset unset) (f.costTags .none t .none .none)

abbrev askUsed (f : Inspect) (s : StateTb) (id : Nat) (v : Val) (t y : TbTagVal) (cap : Nat) :=
  outer.atPc s 2 15 4 (f.need id v cap unset (live (addr id))) (f.costTags .none t .none y)

abbrev costed (f : Inspect) (s : StateTb) (id : Nat) (v : Val) (t : TbTagVal) (cap used : Nat) :=
  outer.atPc s 2 16 0 (f.need id v cap (Borrowed.word used) unset)
    (f.costTags .none t .none .none)

abbrev deltaAt (f : Inspect) (id free : Nat) (total k x v y : LocalSlot) :=
  f.idle id ++ [Borrowed.word free,dead,dead,dead,dead,dead,dead,unset,total,k,x,v,y] ++ tail29.drop 13

abbrev deltaTags (f : Inspect) (x y : TbTagVal) :=
  f.entryTags ++ List.replicate 31 .none ++ [x,.none,y] ++ List.replicate 24 .none

abbrev remaining (f : Inspect) (s : StateTb) (id free : Nat) :=
  outer.atPc s 2 17 4 (f.deltaAt id free dead dead dead dead dead) f.clean

abbrev beforeKey (f : Inspect) (s : StateTb) (id free : Nat) :=
  outer.atPc s 2 17 7 (f.deltaAt id free unset unset unset dead dead) f.clean

abbrev keyInput (f : Inspect) (s : StateTb) (id free : Nat) (t : TbTagVal) :=
  outer.atPc s 2 17 8 (f.deltaAt id free unset unset (live f.d.k) dead dead)
    (f.deltaTags t .none)

abbrev keyResult (f : Inspect) (s : StateTb) (id free : Nat) :=
  outer.atPc s 2 18 0 (f.deltaAt id free unset (Borrowed.word f.d.keyLen.toNat) unset dead dead) f.clean

variable {f : Inspect} {s : StateTb}

theorem subtract (f : Inspect) (s : StateTb) (id : Nat) (v : Val) (t : TbTagVal)
    {cap used : Nat} (fit : Fits cap) (le : used ≤ cap) :
    Steps prog (f.costed s id v t cap used) (f.remaining s id (cap - used)) := by
  let start := outer.atPc s 2 16 1 (f.need id v cap (Borrowed.word used) dead) (f.costTags .none t .none .none)
  let taken := outer.atPc s 2 17 1
    (f.costs id (Borrowed.word (cap - used)) (Borrowed.word cap) dead (live v) dead (Borrowed.word used) dead)
    (f.costTags .none t .none .none)
  have ok : Fits (cap - used) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) fit
  have check := Removals.difference fit (Nat.sub_add_cancel le).symm
  let active := fun b i pair => outer.atPc s 2 b i
    (f.idle id ++ [unset,Borrowed.word cap,dead,live v,dead,Borrowed.word used,dead,pair]
      ++ tail29.drop 8) (f.costTags .none t .none .none)
  have first : Steps prog start taken := by
    refine Steps.move (t := active 16 2 (live (Removals.okVal (cap-used)))) ?_ ?_
    · exact assignAt rfl rfl rfl rfl rfl rfl
        (Removals.checked (.inl rfl) rfl rfl check) ok.pair rfl rfl rfl rfl
    refine Steps.move (t := active 17 0 (.partialTuple [some (usize (cap-used)),none])) rfl ?_
    exact Steps.one (assignAt rfl rfl rfl rfl rfl rfl rfl ok.valid rfl rfl rfl rfl)
  exact Steps.move (t := start) rfl (first.thenDo
    (Steps.move rfl (Steps.move rfl (Steps.one rfl))))

theorem keyBytes (h : Ref s bytes f.d.k f.kt) (below : Below s.nextFrameId s.tbState.frames)
    (id free : Nat) :
    ∃ z, Steps prog (f.remaining s id free) (f.keyResult z id free) ∧ Stable s z := by
  have init : Steps prog (f.remaining s id free) (f.beforeKey s id free) :=
    Steps.move rfl (Steps.move rfl (Steps.one rfl))
  have lent : ∃ u t, Steps prog (f.beforeKey s id free) (f.keyInput u id free t) ∧
      Stable s u ∧ Ref u bytes f.d.k t := by
    exact borrow (src := 5) (dst := 39) (ts' := fun t => f.deltaTags t .none)
      h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  let ⟨u,t,step,keep,child⟩ := lent
  let st := f.keyInput u id free t
  have eq : Stable u st := overlay _ _
  let prior := keep.trans eq
  let ⟨z,tested,after⟩ := bytesLen (child.keep eq.toPreserve) (Make.limitBelow prior below) 38
  have valid : Fits f.d.keyLen.toNat := u64_toNat_lt _
  rw [Removals.emitted valid] at tested
  refine ⟨z,init.thenDo (step.thenDo (Steps.one ?_)),prior.trans after⟩
  exact eval_core (s'' := z) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl tested (write_at valid.valid rfl rfl rfl rfl)

end Insert.Inspect

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchMemory
public import BranchGetter
public import ReadReturn

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument Field readFieldTb)

structure Indexed where
  entry : Nat
  k : Link
  ac : Val
  t : TbTagVal
  i : Nat

noncomputable abbrev Indexed.prog (b : Indexed) := entryProgForBody program b.entry

/-- The page is stored by shared reference, with its own pointer provenance
independent of the tag on the accessor. -/
noncomputable abbrev storedTag (s : StateTb) (aid : Nat) (off : UInt64) :=
  TbTagVal.ptrTag (tbLookupMemTag aid (off.toNat + 16) s.memTags)

structure PageData (s : StateTb) (id : Nat) (off : UInt64) (p : PtrVal) (n : UInt64)
    (raw : Bytes) : Prop where
  buffer : Buffer s id off p n raw
  valid : refValidInMemTb s.mem .shared ty_2 (argument id off) {} none [] = .ok ()
  nested : tbEntryNestedRefsValid s.mem pageRef (argument id off) = .ok ()

def Table (s : StateTb) (v : Val) (raw : Bytes) : Prop :=
  ∃ aid off id pos p n, v = argument aid off ∧
    Field s.mem aid off 2 8 pageRef (argument id pos) 32 ∧
    Shared s ty_2 (argument id pos) (storedTag s aid off) ∧ PageData s id pos p n raw

variable {s u : StateTb} {raw : Bytes} {p : PtrVal} {id : Nat} {pos n : UInt64}
  {v : Val} {t : TbTagVal}

theorem PageData.keep (h : PageData s id pos p n raw) (pres : Preserve s u) :
    PageData u id pos p n raw :=
  ⟨h.buffer.keep pres,by rw [pres.mem]; exact h.valid,by rw [pres.mem]; exact h.nested⟩

theorem PageData.call (h : PageData s id pos p n raw) :
    Valid s.mem [(pageRef,argument id pos)] [pageRef] [argument id pos] := by
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl⟩
  have ok : refsValidInMemTb s.mem pageRef (argument id pos) (lookupLocalFacts 1 [])
      (lookupPointeeSize 1 []) [] [] = .ok () := h.valid
  dsimp only [entryRefsValidTb,tbRefsValidList]
  rw [ok,h.nested]
  rfl

theorem Table.keep (h : Table s v raw) (pres : Preserve s u) : Table u v raw := by
  let ⟨aid,off,id,pos,p,n,arg,field,shared,page⟩ := h
  refine ⟨aid,off,id,pos,p,n,arg,by rw [pres.mem]; exact field,?_,page.keep pres⟩
  unfold storedTag
  rw [pres.stored]
  exact shared.keep pres

theorem Table.size (h : Table s v raw) : Fits raw.length := by
  let ⟨_,_,_,_,_,n,_,_,_,page⟩ := h
  rw [← page.buffer.plain.size]
  exact u64_toNat_lt n

/-- The three MIR sites reading the backing page, parameterized by the
offsets already computed in the caller. -/
inductive Load where
  | child (atByte : Nat)
  | key (first last : Nat)
  | endpoint (atByte : Nat)

namespace Load

abbrev caller : Load → Nat
  | .child _ => 3
  | .key _ _ => 5
  | .endpoint _ => 6

noncomputable abbrev body : Load → Body
  | .child _ => body_3
  | .key _ _ => body_5
  | .endpoint _ => body_6

abbrev block : Load → Nat
  | .child _ => 10
  | .key _ _ => 8
  | .endpoint _ => 15

abbrev resume : Load → Nat
  | .child _ | .key _ _ => 11
  | .endpoint _ => 16

abbrev pc : Load → Nat
  | .child _ | .key _ _ => 11
  | .endpoint _ => 14

abbrev field : Load → Nat
  | .child _ => 36
  | .key _ _ => 31
  | .endpoint _ => 55

abbrev dst : Load → Nat
  | .child _ => 28
  | .key _ _ => 26
  | .endpoint _ => 42

abbrev childInit (b : Indexed) (x : Nat) :=
  [unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset,word x,
   dead,dead,dead,dead,dead,unset,unset,dead,dead,dead,unset,unset]

abbrev keyInit (b : Indexed) (x y : Nat) :=
  [unset,live b.ac,word b.i,dead,dead,dead,dead,dead,unset,word x,
   dead,dead,word y,dead,dead,dead,dead,unset,dead,unset,dead,dead]

abbrev endInit (b : Indexed) (x : Nat) :=
  [unset,live b.ac,word b.i,dead,unset,dead,unset,dead,dead,dead,dead,dead,dead,
   dead,unset,unset,unset,word x,dead,dead,dead,dead,dead,unset,dead,dead,unset,
   unset,dead,dead,dead,unset,unset]

abbrev slots (a : Load) (b : Indexed) (out loan page : LocalSlot) :=
  match a with
  | .child x => childInit b x ++ List.replicate 6 unset ++
      [out,loan,dead,dead,dead,dead,dead,unset,page]
  | .key x y => keyInit b x y ++ List.replicate 4 unset ++ [out,loan,dead,dead,dead,page]
  | .endpoint x => endInit b x ++ List.replicate 9 unset ++
      [out,loan,dead,dead,dead,dead,dead,unset,unset,dead,unset,dead,dead,page]

abbrev tags (a : Load) (b : Indexed) (out loan page : TbTagVal) :=
  [TbTagVal.none,b.t] ++ List.replicate (a.dst-2) .none ++ [out,loan] ++
    List.replicate (a.field-a.dst-2) .none ++ [page]

abbrev before (a : Load) (b : Indexed) (s : StateTb) :=
  b.k.atPc s a.caller a.block a.pc (a.slots b unset unset unset) (a.tags b .none .none .none)

abbrev loaded (a : Load) (b : Indexed) (s : StateTb) (page : Val) (tag : TbTagVal) :=
  b.k.atPc s a.caller a.block (a.pc+1) (a.slots b unset unset (live page)) (a.tags b .none .none tag)

abbrev invoking (a : Load) (b : Indexed) (s : StateTb) (page : Val) (tag loan : TbTagVal) :=
  b.k.atPc s a.caller a.block (a.pc+2)
    (a.slots b unset (live page) (live page)) (a.tags b .none loan tag)

abbrev saved (a : Load) (b : Indexed) (page : Val) (tag : TbTagVal) :=
  b.k.frame a.caller a.block (a.pc+2) (a.slots b unset unset (live page)) (a.tags b .none .none tag)

abbrev done (a : Load) (b : Indexed) (s : StateTb) (page out : Val) (tag ret : TbTagVal) :=
  b.k.atPc s a.caller a.resume 0 (a.slots b (live out) unset (live page)) (a.tags b ret .none tag)

end Load
end Branch

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument Field readFieldTb)

namespace Load

abbrev pagePlace : Place := ⟨1,[.deref,.field 0 pageRef]⟩

variable {s z : StateTb} {raw : Bytes} {p : PtrVal} {id : Nat} {pos n : UInt64}
  {b : Indexed} {tag t : TbTagVal}

theorem fetch (a : Load) (table : Table s b.ac raw) (shared : Shared s ty_4 b.ac b.t) :
    ∃ u id pos p n tag, Steps b.prog (a.before b s) (a.loaded b u (argument id pos) tag) ∧
      Stable s u ∧ Shared u ty_2 (argument id pos) tag ∧ PageData u id pos p n raw := by
  let st := a.before b s
  have ready : Stable s st := overlay _ _
  let ⟨aid,off,id,pos,p,n,arg,field,stored,page⟩ := table.keep ready.toPreserve
  have base := shared.keep ready.toPreserve
  rw [arg] at base
  let ls := a.slots b unset unset unset
  let ts := a.tags b .none .none .none
  let t := storedTag st aid off
  let ⟨u,copy,keep⟩ := field.copyRange (branch_range base) ls ts
  have project : evalOperandToSlotTb a.body.locals ls ts st (.copy pagePlace) =
      readFieldTb st aid off 2 8 pageRef b.t ls ts 32 := by
    unfold ls slots childInit endInit keyInit
    rw [arg]
    cases a <;> rfl
  have operand : evalOperandToSlotTb a.body.locals ls ts st (.copy pagePlace) =
      .ok (pageRef,some (argument id pos),t,ls,ts,u) := project.trans copy
  have view := page.keep keep.toPreserve
  have rhs : evalRvalueTb {} (some a.field) a.body.locals ls ts st pageRef
      (.use (.copy pagePlace)) [] = .ok (argument id pos,t,ls,ts,u) := by
    have ok : refsValidInMemTb u.mem pageRef (argument id pos) (lookupLocalFacts a.field [])
        (lookupPointeeSize a.field []) [] [] = .ok () := view.valid
    dsimp only [evalRvalueTb]
    rw [operand]
    dsimp only
    rw [ok]
    rfl
  refine ⟨u,id,pos,p,n,t,Steps.one ?_,ready.trans keep,stored.keep keep.toPreserve,view⟩
  cases a <;> exact statement rfl rfl rfl rfl
    (assign (s' := u) rfl rfl rhs (write_local rfl rfl rfl rfl) rfl)

theorem lend (a : Load) (b : Indexed) (h : PageData s id pos p n raw)
    (shared : Shared s ty_2 (argument id pos) tag) :
    ∃ u t, Steps b.prog (a.loaded b s (argument id pos) tag)
      (a.invoking b u (argument id pos) tag t) ∧ Stable s u ∧ Ref u ty_2 (argument id pos) t := by
  have ref : Ref s ty_2 (argument id pos) tag := ⟨shared,h.valid,rfl⟩
  cases a with
  | child x =>
    exact borrow (ts' := fun t => (Load.child x).tags b .none t tag) ref
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  | key x y =>
    exact borrow (ts' := fun t => (Load.key x y).tags b .none t tag) ref
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  | endpoint x =>
    exact borrow (ts' := fun t => (Load.endpoint x).tags b .none t tag) ref
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl

end Load
end Branch

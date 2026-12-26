-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Whole
public import LeafEntry
public import ReadResult

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Caller

variable {prog : Program} {s u : StateTb} {input : Query} {v : Val}

theorem returns (valid : validCallerMemory input.callerMem = true)
    (start : initStateTbWith prog tbProgramMeta input = .ok s) (steps : Steps prog s u)
    (top : Top u 1 []) (mem : u.mem = entryMemoryWithCaller input.callerMem)
    (caller : u.callerMem = input.callerMem) (ls : List LocalSlot)
    (plain : ∀ st, tbRetireSlots st ls = .ok st)
    (exit : evalStepTbWithState prog tbProgramMeta 0 u = leave u v ls) :
    Returns prog input v := by
  let ⟨z,done,keep,_⟩ := clean top plain
  have last : evalStepTbWith prog tbProgramMeta 0 u =
      .done (.returned ⟨v,input.callerMem⟩) := by
    unfold evalStepTbWith
    rw [exit]
    unfold leave
    rw [done]
    dsimp only
    rw [keep.mem,keep.caller,mem,caller,extractReturnMemoryV2_entryMemory,
      extractCallerMemory_entry _ valid]
  let ⟨_,run⟩ := Steps.follow steps ⟨1,.done last⟩
  exact SharedBorrow.Run.exact_result start run

abbrev source (id : Nat) (args : Args) : Frame :=
  ⟨id,false,⟨1,none,none,[]⟩,args⟩

theorem position_returns (valid : validCallerMemory input.callerMem = true)
    (a : Args) (r : Nat × Bool)
    (start : initStateTbWith (source 15 a).prog tbProgramMeta input =
      .ok ((source 15 a).positionBegin s))
    (steps : Steps (source 15 a).prog ((source 15 a).positionBegin s) ((source 15 a).exit u r))
    (top : Top u 1 []) (mem : u.mem = entryMemoryWithCaller input.callerMem)
    (caller : u.callerMem = input.callerMem) :
    Returns (source 15 a).prog input (pairVal r.1 r.2) := by
  have eq : Stable u ((source 15 a).exit u r) := overlay _ _
  exact returns valid start steps (eq.top top) mem caller (a.exitSlots r) (fun _ => rfl) rfl

theorem find_returns (valid : validCallerMemory input.callerMem = true)
    (a : Args) (i : Option Nat)
    (start : initStateTbWith (source 12 a).prog tbProgramMeta input =
      .ok ((source 12 a).findBegin s))
    (steps : Steps (source 12 a).prog ((source 12 a).findBegin s) ((source 12 a).returned u i))
    (top : Top u 1 []) (mem : u.mem = entryMemoryWithCaller input.callerMem)
    (caller : u.callerMem = input.callerMem) :
    Returns (source 12 a).prog input (.optionVal (i.map usize)) := by
  have eq : Stable u ((source 12 a).returned u i) := overlay _ _
  let slots := [live (.optionVal (i.map usize)),live a.accessor,live a.query,
    dead,dead,dead,dead,dead,dead,dead]
  refine returns valid start steps (eq.top top) mem caller slots (fun _ => rfl) ?_
  cases i <;> rfl

end Caller
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Caller

theorem byte_method : Method (entryProgForBody program 15) 15 body_15 .query :=
  ⟨rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩

theorem find_method : Method (entryProgForBody program 12) 12 body_12 .query :=
  ⟨rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩

end Caller
end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Caller

/-- One invocation of either selected search method. `aid` and `off`
identify the borrowed accessor. `p` and `len` identify its backing page.
`q` and `l` identify the search key. -/
structure Invocation where
  cm : CallerMemory
  aid : Nat
  off : UInt64
  p : PtrVal
  len : UInt64
  q : PtrVal
  l : UInt64
  fmt : Layout
  raw : Bytes
  rows : List Entry
  query : Bytes

abbrev Invocation.input (x : Invocation) : Query :=
  ⟨args x.aid x.off x.q x.l,x.cm⟩

abbrev Invocation.actual (x : Invocation) (t w : TbTagVal) : Args :=
  ⟨argument x.aid x.off,t,.slicePtr x.q x.l,w⟩

/-- The physical fields, initialized page bytes and query correspond to
the logical page and query. These conditions do not mention executions,
control flow, borrow tags, memory after the call or the result. -/
structure Represents (x : Invocation) (ord : KeyOrder) : Prop where
  image : Image (entryMemoryWithCaller x.cm) x.aid x.off x.fmt x.raw
    (keys x.rows).length x.p x.len
  plain : PlainSlice (entryMemoryWithCaller x.cm) (x.q,x.l) x.query
  decode : decodePage x.fmt x.raw = some (.leaf x.rows)
  sorted : Ascending ord x.rows

variable {x : Invocation} {ord : KeyOrder}

theorem Represents.begin {id : Nat} {body : Body}
    (h : Represents x ord) (method : Method (entryProgForBody program id) id body .query)
    (valid : ValidEntryArgsTb body x.input) :
    ∃ s t w, initStateTbWith (entryProgForBody program id) tbProgramMeta x.input =
        .ok (atInput id body x.input.args s [t,w]) ∧
      Ready s x.cm .query x.aid x.off x.p x.len x.raw x.q x.l t w ∧
      Inputs s (x.actual t w) (keys x.rows).length x.query ∧
      Widths s.mem (argument x.aid x.off) x.fmt := by
  let ⟨s,t,w,start,ready,header⟩ := enter method valid h.image (resident_byte h.plain)
  have check := valid.2.1
  rw [method.signature] at check
  change (true && (checkValV2 (.slicePtr x.q x.l) slice && true)) = true at check
  refine ⟨s,t,w,start,ready,⟨header,ready.accessorLive,?_,ready.top.below⟩,?_⟩
  · refine ⟨⟨x.q,x.l,rfl,?_⟩,ready.queryLive,bool_and_left (bool_and_right check)⟩
    rw [ready.mem]
    exact h.plain
  · rw [ready.mem]
    exact h.image.widths

end Caller

open Caller

/-- The actual byte-key position method terminates with the model's exact
lower bound and hit flag, preserving the caller's memory. -/
theorem position_bytes_exact (x : Invocation)
    (valid : ValidEntryArgsTb body_15 x.input) (page : Represents x byteSlices) :
    ∃ r : Nat × Bool, Returns (entryProgForBody program 15) x.input (pairVal r.1 r.2) ∧
      position byteSlices x.query (keys x.rows) = some r ∧
      r = rank byteSlices x.query (keys x.rows) := by
  let ⟨s,t,w,start,ready,inp,widths⟩ := page.begin byte_method valid
  let a := x.actual t w
  let ⟨u,r,steps,keep,model,ranked⟩ := leaf_position (a := source 15 a)
    page.decode (ready.table page.image) widths page.sorted rfl inp
  exact ⟨r,position_returns valid.1 a r start steps (keep.top ready.top)
    (keep.mem.trans ready.mem) (keep.caller.trans ready.caller),model,ranked⟩

/-- The actual byte-key find_key terminates with the index of the matching
entry, or None. Following that result gives the ordered map lookup. -/
theorem find_bytes_exact (x : Invocation)
    (valid : ValidEntryArgsTb body_12 x.input) (page : Represents x byteSlices) :
    ∃ i : Option Nat, Returns (entryProgForBody program 12) x.input (.optionVal (i.map usize)) ∧
      findKey byteSlices x.query x.rows = some i ∧
      valueAt x.rows i = some (lookup byteSlices x.query x.rows) := by
  let ⟨s,t,w,start,ready,inp,widths⟩ := page.begin find_method valid
  let a := x.actual t w
  let ⟨u,i,steps,keep,model,result⟩ := leaf_find_key (a := source 12 a)
    page.decode (ready.table page.image) widths page.sorted rfl inp
  exact ⟨i,find_returns valid.1 a i start steps (keep.top ready.top)
    (keep.mem.trans ready.mem) (keep.caller.trans ready.caller),model,result⟩

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured

namespace Regression
open Caller

-- The query aliases the only stored key. The accessor, the variable-width
-- page and the query all live in the same allocation.
abbrev page : Bytes := [1,0,1,0,13,0,0,0,14,0,0,0,7,9]
abbrev ordinary : AllocByte := .init 0 none
abbrev allocation : Allocation :=
  ⟨1,3,.shared,List.replicate 32 ordinary ++ [.init 56 (some 1)] ++
    List.replicate 7 (.init 0 (some 1)) ++ [.init 14 none] ++
    List.replicate 7 ordinary ++ [.init 1 none] ++ List.replicate 7 ordinary ++
    page.map (fun b => .init b none),true⟩

abbrev sample : Invocation :=
  ⟨⟨[allocation]⟩,1,0,⟨some 1,56,.isize⟩,14,⟨some 1,68,.isize⟩,1,
    ⟨4096,by decide,none,none⟩,page,[([7],[9])],[7]⟩

private noncomputable abbrev memory := entryMemoryWithCaller sample.cm

private theorem same {id : Nat} {a : Allocation} (eq : some 1 = some id)
    (find : findAllocation id memory.allocations = some a) : a = allocation := by
  cases eq
  exact (Option.some.inj (show some allocation = some a from find)).symm

private theorem sample_page : Represents sample byteSlices := by
  have base : SharedBorrow.InMemory memory 1 0 56 3 allocation :=
    ⟨rfl,rfl,by decide,rfl⟩
  have small : allocation.bytes.length < Nat.pow 2 64 := by decide
  have data : PlainSlice memory (sample.p,sample.len) page := by
    refine ⟨rfl,rfl,?_⟩
    intro id a eq find
    rw [same eq find]
    rfl
  have query : PlainSlice memory (sample.q,sample.l) [7] := by
    refine ⟨rfl,rfl,?_⟩
    intro id a eq find
    rw [same eq find]
    rfl
  refine ⟨?_,query,rfl,.cons (fun _ h => by cases h) .nil⟩
  refine ⟨⟨rfl,?_,allocation,base,small,rfl,rfl⟩,
    ⟨rfl,?_,allocation,base,small,rfl,rfl⟩,⟨rfl,?_,allocation,base,small,rfl,rfl⟩,
    ⟨allocation,base,small,rfl,rfl⟩,?_,?_,data,rfl,?_⟩
  · decide
  · decide
  · decide
  · intro w h; cases h
  · decide
  · intro id a eq find
    rw [same eq find]
    exact small

/-- Exercise the entry preconditions as well as both public results on
a nonempty variable-width leaf with overlapping shared slices. -/
theorem same_allocation :
    Caller.Returns (entryProgForBody program 15) sample.input (pairVal 0 true) ∧
    Caller.Returns (entryProgForBody program 12) sample.input (.optionVal (some (usize 0))) := by
  let ⟨r,first,_,eq⟩ := position_bytes_exact sample ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩ sample_page
  let ⟨i,second,idx,_⟩ := find_bytes_exact sample ⟨rfl,rfl,rfl,fun _ => rfl,rfl⟩ sample_page
  have hit : some (some 0) = some i := idx
  rw [eq] at first
  rw [← Option.some.inj hit] at second
  exact ⟨first,second⟩

end Regression
end Search

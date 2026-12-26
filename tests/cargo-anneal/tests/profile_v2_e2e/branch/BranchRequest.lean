-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchEntry
public import ReadExit
public import PageSteps

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.KeyOrder

/-- Parameters for a call to the actual BranchAccessor<PageImpl>.
The page and the query can be slices into the same allocation. -/
structure Invocation where
  cm : CallerMemory
  d : Placement
  q : PtrVal
  l : UInt64
  fmt : Layout
  raw : Bytes
  ps : List PageNo
  ks : List Bytes
  query : Bytes

abbrev Invocation.input (x : Invocation) : Query := ⟨Entry.args x.d x.q x.l,x.cm⟩
noncomputable abbrev orderFor (fixed : Bool) := if fixed then unsigned64 else byteSlices

/-- Initialized caller bytes for the two disjoint 32-byte structs, Arc
storage, and query. The accessor's decoded width and count agree with
those used to parse the page. Separators are strictly increasing. -/
structure Represents (x : Invocation) (ord : KeyOrder) : Prop where
  image : Image (entryMemoryWithCaller x.cm) x.d x.fmt.keyWidth x.ks.length x.raw
  plain : PlainSlice (entryMemoryWithCaller x.cm) (x.q,x.l) x.query
  check : checkValV2 (.slicePtr x.q x.l) slice = true
  decoded : decodePage x.fmt x.raw = some (.branch x.ps x.ks)
  sorted : Sorted ord x.ks

open Entry

theorem answer_returns (fixed : Bool) (x : Invocation) (a : Args)
    {s u : StateTb} {i : Nat} {v : Val} {p : PageNo}
    (start : initStateTbWith (entryProgram fixed) tbProgramMeta x.input =
      .ok ((source fixed a).positionBegin s))
    (steps : Steps (entryProgram fixed) ((source fixed a).positionBegin s)
      ((source fixed a).exit u i v numberTag))
    (safe : U64.Safe s) (top : Top s 1 []) (caller : s.callerMem = x.cm)
    (progress : U64.Progress s u) (shape : represents p v) :
    Caller.Returns (entryProgram fixed) x.input (answer i v) := by
  let ⟨r,j,o,_,_,_,_,eq⟩ := shape
  subst v
  have same : Stable u ((source fixed a).exit u i
      (.tuple [field .i32 r,field .i32 j,field .i8 o]) numberTag) := overlay _ _
  have keep := progress.trans (.stable same)
  refine U64.returns (input := x.input) start steps (keep.top top) (keep.safe safe)
    (keep.caller.trans caller) (a.ended i (.tuple [field .i32 r,field .i32 j,field .i8 o]))
    (fun _ => rfl) ?_
  cases fixed <;> rfl

end Branch

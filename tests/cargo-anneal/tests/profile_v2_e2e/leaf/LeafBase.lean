-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import LeafIds
public import ReadBase

@[expose] public section

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

variable {s : StateTb} {v : Val} {tv : TbTagVal} {aid n : Nat} {off : UInt64} {a : Allocation}

abbrev numAt (k : Link) (s : StateTb) (v : Val) (tv : TbTagVal) (i : Nat) (out : LocalSlot) :=
  k.atPc s countId 0 i [out, live v] [.none, tv]

theorem num_pairs (e : Nat) (k : Link) (h : Header s.mem v n) (shared : Shared s Anneal.Redb.LeafField.leaf v tv) :
    ∃ u, Steps (entryProgForBody program e) (numAt k s v tv 0 unset)
      (numAt k u v tv 1 (word n)) ∧ Stable s u := by
  exact Anneal.Redb.LeafHeader.num_pairs (id := countId) k h shared rfl rfl rfl rfl rfl rfl

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

variable {n : Nat}

structure Key where
  entry : Nat
  k : Link
  ac : Val
  t : TbTagVal
  i : Nat

noncomputable abbrev Key.prog (b : Key) := entryProgForBody program b.entry

theorem indexed {m : MemoryState} {v : Val} {i : Nat}
    (h : Header m v n) (fit : i ≤ 65535) :
    Valid m [(accessor,v),(uint,usize i)] [accessor,uint] [v,usize i] := by
  let ⟨aid, off, _, shape, _⟩ := h.count
  subst v
  refine ⟨rfl, rfl, ?_, Anneal.Redb.LeafHeader.accessor_refs h.nested [] rfl rfl ?_,
    h.call.owned, h.call.disjoint⟩
  · change (true && (checkValV2 (usize i) uint && true)) = true
    rw [small fit]
    rfl
  · have ok : refsValidInMemTb m accessor (argument aid off) (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := h.valid
    dsimp only [tbRefsValidList]
    rw [ok, h.nested]
    rfl

structure Receiver (s : StateTb) (x : Val) (t : TbTagVal) (n : Nat) : Prop where
  header : Header s.mem x n
  shared : Shared s Anneal.Redb.LeafField.leaf x t
  below : Below s.nextFrameId s.tbState.frames

theorem Receiver.keep {s u : StateTb} {x : Val} {t : TbTagVal} {n : Nat}
    (h : Receiver s x t n) (pres : Stable s u) : Receiver u x t n := by
  refine ⟨h.header.keep pres.toPreserve, h.shared.keep pres.toPreserve, ?_⟩
  rw [pres.frames]
  exact fun f hf => Nat.lt_of_lt_of_le (h.below f hf) pres.next

abbrev boundId (last : Bool) := if last then keyEndId else keyStartId
noncomputable abbrev boundBody (last : Bool) := if last then keyEndBody else keyStartBody
abbrev finalPc (last : Bool) := if last then 26 else 6
abbrev endpoint (ks : Nat → Option Nat) (last : Bool) (i : Nat) :=
  ks (if last then i+1 else i)

noncomputable abbrev Key.boundBegin (b : Key) (s : StateTb) (last : Bool) :=
  let f := boundBody last
  b.k.atPc s (boundId last) 0 0 (initLocalsLoop f [b.ac,usize b.i] 0 f.locals)
    (tbInitCallLocalTags f.argumentCount [b.t,.none] 0 f.locals)

abbrev Key.boundDone (b : Key) (s : StateTb) (last : Bool) (x : Nat)
    (ls : List LocalSlot) (ts : List TbTagVal) :=
  b.k.atPc s (boundId last) (finalPc last) (if last then 0 else 1)
    (live (someWord x) :: ls) (tagged :: ts)

/-- Start and end are ordinary Rust methods. The result may leave different
scratch slots live on the fixed and variable paths. None own storage. -/
def BoundRun (b : Key) (s : StateTb) (last : Bool) (x : Nat) : Prop :=
  ∃ u ls ts, Steps b.prog (b.boundBegin s last) (b.boundDone u last x ls ts) ∧
    Stable s u ∧ (∀ st, tbRetireSlots st ls = .ok st)

def EndpointCalls (s : StateTb) (ac : Val) (fmt : Layout) (raw : Bytes) (n : Nat) : Prop :=
  ∀ {u : StateTb} (b : Key) (last : Bool) {x}, Preserve s u → b.ac = ac →
    Receiver u b.ac b.t n → b.i < n →
    endpoint (keyPositions fmt raw n) last b.i = some x → x ≤ raw.length →
    BoundRun b u last x

end Search

namespace Search
open Anneal.Redb.LeafHeader (Header CountField)
open Anneal.Redb.LeafField
open Anneal.MirWp.Borrowed
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.Redb Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Captured
open Anneal.Redb.Retained

noncomputable abbrev pageTag (s : StateTb) (aid : Nat) (off : UInt64) :=
  TbTagVal.ptrTag (tbLookupMemTag aid (off.toNat + 32) s.memTags)

abbrev pagePlace : Place := ⟨1, [.deref, .field 0 slice]⟩

variable {s : StateTb} {raw : Bytes}

/-- Validated backing for reading the key-offset table. -/
def Table (s : StateTb) (v : Val) (raw : Bytes) :=
  ∃ aid off p n, v = argument aid off ∧ Field s.mem aid off 4 16 slice (.slicePtr p n) ∧
    View s (.slicePtr p n) (pageTag s aid off) raw ∧ LimitedAt s.mem p

theorem Table.keep {v : Val} {u : StateTb} (h : Table s v raw) (pres : Preserve s u) :
    Table u v raw := by
  let ⟨aid,off,p,n,arg,field,page,limit⟩ := h
  refine ⟨aid,off,p,n,arg,by rw [pres.mem]; exact field,?_,by rw [pres.mem]; exact limit⟩
  unfold pageTag
  rw [pres.stored]
  exact page.keep pres

theorem Table.size {v : Val} (h : Table s v raw) : Fits raw.length := by
  let ⟨_,_,_,_,_,_,page,_⟩ := h
  exact page.size

end Search

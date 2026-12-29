-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsGrowth

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (arcTy address handle data)
open Search.Caller (Resident)

/-- A real pair of PageImpl fields and a page in its Arc allocation. No
condition on the bytes of the proposed key and value beyond TB validity
is needed. This method only measures those two slices. -/
structure Image (m : MemoryState) (d : Input) (pg inner : Nat)
    (off len : UInt64) (raw : Bytes) : Prop where
  arc : Field m d.pid d.off 0 16 arcTy (handle (address inner off) len) 32
  number : Number.Stored m d.pid d.off pg
  valid : tbByteArcValid m (address inner off) len = true
  backing : ∃ a, findAllocation inner m.allocations = some a ∧ a.live = true ∧
    Fits a.bytes.length ∧ off.toNat + tbByteArcSize len ≤ a.bytes.length
  plain : PlainSlice m (advance (address inner off) 16,len) raw
  check : checkValV2 (data (address inner off) len) slice = true

namespace Entry

variable {m : MemoryState} {q : PtrVal} {l : UInt64} {d : Input} {cm : CallerMemory}

structure Arg (m : MemoryState) (q : PtrVal) (l : UInt64) : Prop where
  valid : refValidInMemTb m .shared bytes (.slicePtr q l) {} none [] = .ok ()
  check : checkValV2 (.slicePtr q l) slice = true
  resident : Resident m q (l.toNat * 1)

private theorem argumentOk
    (h : (match refValidInMemTb m .shared bytes (.slicePtr q l) {} none [] with
      | .ok () => true | .error _ => false) = true)
    (check : checkValV2 (.slicePtr q l) slice = true) : Arg m q l := by
  have valid : refValidInMemTb m .shared bytes (.slicePtr q l) {} none [] = .ok () := by
    cases eq : refValidInMemTb m .shared bytes (.slicePtr q l) {} none [] with
    | error k => rw [eq] at h; cases h
    | ok => rfl
  refine ⟨valid,check,?_⟩
  rw [Nat.mul_one]
  have val : refValidInMem m .shared bytes (.slicePtr q l) = .ok () := valid
  let ⟨_,_,empty,backed⟩ := sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem val)
  cases eq : q.allocId with
  | none => exact .inl ⟨eq,(empty eq).2⟩
  | some aid =>
    let ⟨a,found,live,bound,_⟩ := backed aid eq
    exact .inr ⟨aid,a,eq,found,live,bound⟩

theorem args (valid : ValidEntryArgsTb body_2 (d.query cm)) :
    WidthsOk d.fmt ∧ Arg (entryMemoryWithCaller cm) d.key d.keyLen ∧
    Arg (entryMemoryWithCaller cm) d.value d.valLen := by
  let ⟨_,ok,refs,_⟩ := valid
  change checkArgsMatchV2 d.args Input.types = true at ok
  change entryRefsValidTb {} (entryMemoryWithCaller cm) 1 Input.types d.args [] = true at refs
  dsimp only [Input.args,Input.types,entryRefsValidTb,tbRefsValidList] at refs
  dsimp only [Input.args,Input.types,checkArgsMatchV2] at ok
  have formats := bool_and_right (bool_and_right ok)
  have pair := bool_and_right (bool_and_right formats)
  have shared := bool_and_right (bool_and_right (bool_and_right (bool_and_right
    (bool_and_left refs))))
  exact ⟨⟨bool_and_left formats,bool_and_left (bool_and_right formats)⟩,
    argumentOk (bool_and_left (bool_and_left shared)) (bool_and_left pair),
    argumentOk (bool_and_left (bool_and_left (bool_and_right shared)))
      (bool_and_left (bool_and_right pair))⟩

end Entry
end Insert

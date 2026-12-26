-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsEntry
public import InsGuardsRun

@[expose] public section

namespace Insert

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec (Restored restored_entry)
open Branch (address)
variable {cm : CallerMemory} {d : Input} {pg inner : Nat} {off len : UInt64}
    {raw : Bytes} {rows : List Anneal.Redb.Entry}

/-- Exact caller-visible result of the checked MIR of the pinned
LeafMutator::sufficient_insert_inplace_space::<PageImpl>. The assumptions
describe the supplied page bytes, argument validity, the position of a
possible insertion and redb's MAX_PAIR_LENGTH. There is no premise about
any callee outcome, the capacity decision, or the success of execution. -/
theorem sufficient_insert_inplace_space
    (valid : ValidEntryArgsTb body_2 (d.query cm))
    (image : Image (entryMemoryWithCaller cm) d pg inner off len raw)
    (decode : decodePage d.fmt raw = some (.leaf rows)) (fits : LeafFits d.fmt raw rows)
    (position : d.pos ≤ rows.length) (pair : d.keyLen.toNat + d.valLen.toNat ≤ 4026531840) :
    WellFormedTbWith prog tbProgramMeta (d.query cm) ∧
    ¬ DivergesTbWith prog tbProgramMeta (d.query cm) ∧
    ∀ out, BehaviorTbWith prog tbProgramMeta (d.query cm) out ↔
      out = .returned ⟨.bool (Inspect.decision d pg raw rows),cm⟩ := by
  let ⟨ok,key,val⟩ := Entry.args valid
  have size : raw.length < Nat.pow 2 63 := by
    rw [← image.plain.size]
    exact (sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem image.plain.valid)).2.1
  let facts : Facts d raw rows := ⟨ok,fits,decode,size,position,pair⟩
  let ⟨s,pt,kt,vt,init,start⟩ := Entry.enter valid image
  let f : Inspect := ⟨d,pt,kt,vt⟩
  let ⟨u,t,y,step,keep,page⟩ := Inspect.accessorNew (f := f) start.page start.top.below
    ok facts.count (leaf_count decode)
  have mem := keep.mem.trans start.mem
  have caller := keep.caller.trans start.caller
  have restored : Restored u.callerMem u.mem := by
    rw [caller,mem]
    exact restored_entry valid.1
  have loc : Codec.Located (advance (address inner off) 16) := ⟨inner,_,rfl⟩
  have result := Inspect.run (f := f) (pg := pg) facts (keep.top start.top) restored loc
    (start.page.keep keep.toPreserve) (by rw [mem]; exact image.number)
    (start.key.keep keep.toPreserve) (start.val.keep keep.toPreserve)
    (by rw [mem]; exact key.resident) (by rw [mem]; exact val.resident) page t
  rw [caller] at result
  let ⟨_,run⟩ := result.before step
  exact SharedBorrow.Run.exact_result init run

private theorem yes (b : Bool) (cm : CallerMemory) :
    TerminalOut.returned ⟨.bool true,cm⟩ = .returned ⟨.bool b,cm⟩ ↔ b = true := by
  cases b with
  | false => exact ⟨(fun h => by cases h),fun h => by cases h⟩
  | true => exact ⟨fun _ => rfl,fun _ => rfl⟩

/-- When the caller supplies the new pair, characterize the true branch
in terms of LeafFits for the list *after insertion*, the 32-bit end
bound, and the append-only policy on higher-order pages. -/
theorem accepts_pair {left right : List Anneal.Redb.Entry} {e : Anneal.Redb.Entry}
    (valid : ValidEntryArgsTb body_2 (d.query cm))
    (image : Image (entryMemoryWithCaller cm) d pg inner off len raw)
    (decode : decodePage d.fmt raw = some (.leaf (left ++ right)))
    (fits : LeafFits d.fmt raw (left ++ right)) (position : d.pos = left.length)
    (key : PlainSlice (entryMemoryWithCaller cm) (d.key,d.keyLen) e.1)
    (val : PlainSlice (entryMemoryWithCaller cm) (d.value,d.valLen) e.2)
    (wk : widthOk d.fmt.keyWidth e.1) (wv : widthOk d.fmt.valueWidth e.2)
    (pair : e.1.length + e.2.length ≤ 4026531840) :
    BehaviorTbWith prog tbProgramMeta (d.query cm) (.returned ⟨.bool true,cm⟩) ↔
      LeafFits d.fmt raw (left ++ e :: right) ∧
      Space.occupied d.fmt (left ++ e :: right) ≤ 4294967295 ∧
      (0 < pageOrder pg → right = []) := by
  have bounded : d.pos ≤ (left ++ right).length := by
    rw [position,List.length_append]
    exact Nat.le_add_right _ _
  rw [← key.size,← val.size] at pair
  have run := sufficient_insert_inplace_space valid image decode fits bounded pair
  rw [run.2.2,yes]
  unfold Inspect.decision Input.total
  rw [position,key.size,val.size]
  exact Space.accepts fits wk wv (pageOrder pg)

end Insert

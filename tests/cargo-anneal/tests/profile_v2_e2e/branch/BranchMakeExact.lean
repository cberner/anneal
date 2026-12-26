-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchMakeReturn
public import BranchExample

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search
open Anneal.Redb.LeafField (argument)

/-- Calling the selected BranchAccessor::new on a real PageImpl returns
the page pointer, decoded separator count and exact width. This is
independent of whether an accessor already exists in caller memory. -/
theorem new_exact {d : Placement} {cm : CallerMemory} {fmt : Layout} {raw : Bytes}
    {ps : List PageNo} {ks : List Bytes}
    (valid : ValidEntryArgsTb body_9 ⟨Constructor.args d fmt.keyWidth,cm⟩)
    (h : PageBacking (entryMemoryWithCaller cm) d raw)
    (parsed : decodePage fmt raw = some (.branch ps ks)) :
    Caller.Returns Constructor.prog ⟨Constructor.args d fmt.keyWidth,cm⟩
      (d.contents fmt.keyWidth ks.length) := by
  let ⟨_,count,_⟩ := branch_columns parsed
  let ⟨s,t,start,ref,top,page,caller,mem,width⟩ := Constructor.enter h valid
  let a := Constructor.source d fmt.keyWidth t
  let ⟨u,y,steps,keep,ret⟩ := Build.construct (a := a) page ref rfl top.below width count
  have finish := Constructor.final h valid.1 (keep.mem.trans mem)
    (keep.caller.trans caller) (keep.top top) ret fmt.keyWidth t ks.length
  let ⟨_,run⟩ := Steps.follow steps ⟨1,.done finish⟩
  exact SharedBorrow.Run.exact_result start run

/-- No additional validity or width condition is imposed on a search
image. Its decoded PageImpl can be passed directly to the constructor. -/
theorem Invocation.admitted {fixed : Bool} (x : Invocation)
    (valid : ValidEntryArgsTb (Entry.entryBody fixed) x.input)
    (h : Image (entryMemoryWithCaller x.cm) x.d x.fmt.keyWidth x.ks.length x.raw) :
    ValidEntryArgsTb body_9 ⟨Constructor.args x.d x.fmt.keyWidth,x.cm⟩ := by
  let m := entryMemoryWithCaller x.cm
  have width : checkValV2 (optWidth x.fmt.keyWidth) widthTy = true := by
    cases eq : x.fmt.keyWidth with
    | none => rfl
    | some w => exact (h.widthFit w eq).option
  refine ⟨valid.1,?_,?_,?_,?_⟩
  · change (true && (checkValV2 (optWidth x.fmt.keyWidth) widthTy && true)) = true
    rw [width]
    rfl
  · change entryRefsValidTb {} m 1 Constructor.types
      (Constructor.args x.d x.fmt.keyWidth) [] = true
    have ok : refsValidInMemTb m pageRef x.d.page (lookupLocalFacts 1 [])
        (lookupPointeeSize 1 []) [] [] = .ok () := h.page_valid
    dsimp only [entryRefsValidTb,tbRefsValidList,Constructor.types,Constructor.args]
    rw [ok]
    cases x.fmt.keyWidth <;> rfl
  · intro _
    cases x.fmt.keyWidth <;> rfl
  · cases x.fmt.keyWidth <;> rfl

abbrev Invocation.construct (x : Invocation) : Query :=
  ⟨Constructor.args x.d x.fmt.keyWidth,x.cm⟩

def Invocation.stored (x : Invocation) (v : Val) : Prop :=
  ∃ a, SharedBorrow.InMemory (entryMemoryWithCaller x.cm) x.d.aid x.d.off.toNat 32 3 a ∧
    decodeValV2 .little ty_4 ((a.bytes.drop x.d.off.toNat).take 32) = .ok (some v)

theorem Invocation.constructed {fixed : Bool} (x : Invocation)
    (valid : ValidEntryArgsTb (Entry.entryBody fixed) x.input)
    (h : Image (entryMemoryWithCaller x.cm) x.d x.fmt.keyWidth x.ks.length x.raw)
    (decoded : decodePage x.fmt x.raw = some (.branch x.ps x.ks)) :
    ∃ v, x.stored v ∧ Caller.Returns Constructor.prog x.construct v :=
  ⟨_,h.decode,new_exact (x.admitted (fixed := fixed) valid h) h.backing_only decoded⟩

namespace Regression

/-- The independently executed constructor delivers exactly the fields
of the branch receiver used by both concrete child_for_key checks. -/
theorem constructed (fixed : Bool) :
    let x := sample fixed
    Caller.Returns Constructor.prog ⟨Constructor.args x.d x.fmt.keyWidth,x.cm⟩
      (x.d.contents x.fmt.keyWidth x.ks.length) := by
  let x := sample fixed
  have h := page fixed
  exact new_exact (x.admitted (fixed := fixed) (accepted fixed) h.image) h.image.backing_only h.decoded

end Regression
end Branch

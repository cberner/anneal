-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import BranchSelected

@[expose] public section

namespace Branch
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.MirWp.ReadState Anneal.InitLemmas
open Anneal.MirWp.Borrowed
open Anneal.Redb Anneal.Redb.BinarySearch Captured Search

namespace Stop

variable {s : StateTb} {xs raw : Bytes} {n i : Nat} {a : Frame}

theorem check_answer (fit : Fits i) (size : xs.length = 8) :
    checkValV2 (answer i (number xs)) ty_8 = true := by
  change (checkValV2 (usize i) uint && (checkValV2 (number xs) pageTy && true)) = true
  rw [fit.valid,valid size]
  rfl

theorem pack {tys : List MirTy} {ls ls' : List LocalSlot} {ts ts' : List TbTagVal}
    {args : List Operand} (fit : Fits i) (size : xs.length = 8)
    (eval : evalArgOperandsTb tys ls ts s args =
      .ok ([(uint,usize i),(pageTy,number xs)],[.none,numberTag],ls',ts',s)) :
    evalRvalueTb {} (some 0) tys ls ts s ty_8 (.aggregateStruct ty_8 args) [] =
      .ok (answer i (number xs),answerTag numberTag,ls',ts',s) := by
  have values : checkValV2List [usize i,number xs] [uint,pageTy] = true :=
    check_answer fit size
  dsimp only [evalRvalueTb]
  rw [eval]
  change (if !checkValV2List [usize i,number xs] [uint,pageTy] then
    Except.error FaultKind.unsupported else
      Except.ok (answer i (number xs),answerTag numberTag,ls',ts',s)) = _
  rw [values]
  rfl

theorem hit_answer (a : Frame) (s : StateTb) (lo hi mid : Nat) (v : Val) (t : TbTagVal)
    (fit : Fits mid) (size : xs.length = 8) :
    Steps a.prog ((hit lo hi mid v t).packing a s xs)
      (a.exit s mid (number xs) numberTag) := by
  let out := live (answer mid (number xs))
  let tags := a.args.tags (answerTag numberTag)
  let packed := a.link.atPc s a.id 13 4 (a.args.locals out (middle (.hit lo hi mid v t)))
    (a.args.tags (answerTag numberTag) t)
  let done := a.link.atPc s a.id 13 8 (a.args.locals out (blank (word lo) (word hi))) tags
  have put : Steps a.prog ((hit lo hi mid v t).packing a s xs) packed := by
    unfold packing packed Frame.id
    cases a.fixed <;> (
      refine Steps.move rfl ?_
      refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
        (pack fit size rfl) (check_answer fit size) rfl rfl rfl rfl) ?_
      exact Steps.move rfl (Steps.one rfl))
  have drain : Steps a.prog packed done := by
    unfold packed done Frame.id
    cases a.fixed <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))
  refine put.thenDo (drain.thenDo ?_)
  unfold done Frame.exit Frame.id
  cases a.fixed <;> exact Steps.move rfl (Steps.move rfl (Steps.move rfl (Steps.one rfl)))

theorem miss_answer (a : Frame) (s : StateTb) (lo hi : Nat)
    (fit : Fits lo) (size : xs.length = 8) :
    Steps a.prog ((miss lo hi).packing a s xs)
      (a.exit s lo (number xs) numberTag) := by
  let packed := a.link.atPc s a.id 23 4
    (a.args.locals (live (answer lo (number xs))) (middle (.miss lo hi)))
    (a.args.tags (answerTag numberTag))
  have put : Steps a.prog ((miss lo hi).packing a s xs) packed := by
    unfold packing packed Frame.id
    cases a.fixed <;> (
      refine Steps.move rfl ?_
      refine Steps.move (assignAt rfl rfl rfl rfl rfl rfl
        (pack fit size rfl) (check_answer fit size) rfl rfl rfl rfl) ?_
      exact Steps.move rfl (Steps.one rfl))
  refine put.thenDo ?_
  unfold packed Frame.exit Frame.id
  cases a.fixed <;> exact Steps.move rfl (Steps.move rfl (Steps.one rfl))

/-- The equal-key exit and the exhausted interval both call child_page
at the rank. A separator equal to the query goes to its left child. -/
theorem answer_at (stop : Stop) (h : Receiver s a.args.accessor a.args.accessorTag n)
    (table : Table s a.args.accessor raw) (ok : Clear a.link) (hi : stop.index ≤ n)
    (bound : childOffset n stop.index + 8 ≤ raw.length) :
    ∃ u, Steps a.prog (stop.atExit a s)
      (a.exit u stop.index (number (childBytes raw n stop.index)) numberTag) ∧ Stable s u := by
  let ⟨u,read_,keep⟩ := stop.selected (a := a) h table ok hi bound
  have size := Child.page_size bound
  have fit := fit_count (Nat.le_trans hi h.header.fit)
  refine ⟨u,Steps.thenDo read_ (Steps.thenDo (stop.unwrap a u size) ?_),keep⟩
  cases stop with
  | hit l r m v t => exact hit_answer a u l r m v t fit size
  | miss l r => exact miss_answer a u l r fit size

end Stop

abbrev Frame.countTags (a : Frame) (t : TbTagVal) :=
  [TbTagVal.none,a.args.accessorTag,a.args.queryTag,.none,.none,t] ++ List.replicate 55 .none

noncomputable abbrev Frame.countSite (a : Frame) : Site :=
  ⟨a.entry,a.link,a.id,a.body.locals,0,5,4,a.args.initial (word 0),a.countTags⟩

theorem Frame.read_count {s : StateTb} {a : Frame} {n : Nat}
    (h : Receiver s a.args.accessor a.args.accessorTag n) (ok : Clear a.link) :
    ∃ u, Steps a.prog (a.count s) (a.counted u n) ∧ Stable s u := by
  refine a.countSite.run h (Branch.read_count s a.args.accessor n h.header.fit) ok
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · unfold Clear heapFrame Site.next Site.saved Frame.countSite Frame.id
    cases a.fixed <;> exact fun _ => ok
  · unfold Site.before Site.calling Frame.countSite Frame.id
    cases a.fixed <;>
      exact borrow (ts' := a.countTags) (h.header.ref h.shared)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
  all_goals simp only [Frame.countSite,Frame.id,Frame.body] <;> cases a.fixed <;> intros <;> rfl

end Branch

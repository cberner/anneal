-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawStep
import NarrowLimits

namespace BranchCast
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawContext RawState RawPlace RawMir BranchBuild
open Narrow (branchEnd)

-- Use the same Result layout and error variant as the narrowing plan.
-- The compiler assigns the two layout identities in each capture.
private theorem rejected {site : Narrow.Site} {n : Nat} (m : MemoryState)
    (form : Narrow.Form site)
    (pair : intTryFromPairAdmitted .isize false site.width false = true)
    (wide : n < 2 ^ 64) (large : intWidthModulus site.width ≤ n) :
    ∃ v, site.cast m n = .ok v m ∧ checkValV2 v site.result = true ∧
      ∀ mem, site.unwrap mem v = .panicked := by
  let ⟨_, _, _, c, eid, cause, ty⟩ := form
  refine ⟨.adtVal 1 (.tuple [Narrow.bad eid]), ?_, ?_,
    fun _ => Narrow.panic cause ty⟩
  · rw [Narrow.convert wide pair ty,
      Anneal.MirSymExec.V2.ProgramExec.narrowResult,
      decide_eq_false (Nat.not_lt_of_ge large)]
    rfl
  · rw [ty]
    change (checkValV2 (Narrow.bad eid) (Narrow.failure c eid) && true) = true
    rw [Narrow.failed]
    rfl

private theorem overflows {n : Nat} (s : StateTb) (wide : n < 2 ^ 64)
    (large : 4294967296 ≤ n) :
    ∃ v, execCoreCallTb {} 127 {} s branchEnd.convert
        [(SharedUse.usize, word n)] [.none] ty_9 [] = (.ok v s.mem, .none, s) ∧
      checkValV2 v ty_9 = true ∧
      ∀ st, execCoreCallTb {} 126 {} st branchEnd.extract
        [(ty_9, v)] [.none] (.int .i32 false) [] = (.panicked, .none, st) := by
  let ⟨v, cast, ok, panic⟩ := rejected (site := branchEnd) s.mem
    ⟨_, _, _, _, _, rfl, rfl⟩ rfl wide large
  refine ⟨v, ?_, ok, ?_⟩
  · change execCoreCallOpWithMemOutcome s.mem
      (.intTryFrom .isize false .i32 false) [(SharedUse.usize, word n)] ty_9 =
        .ok v s.mem at cast
    dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
      Narrow.Site.convert, branchEnd]
    rw [cast]
    rfl
  · intro st
    have failed : execCoreCallOpWithMemOutcome st.mem
        (.resultUnwrap (.int .i32 false) ty_1) [(ty_9, v)] (.int .i32 false) =
          .panicked := panic st.mem
    dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
      Narrow.Site.extract, Narrow.Site.dst, branchEnd]
    rw [failed]
    rfl

-- The captured program aborts on panic. An unwrap that receives Err
-- reports the live caller allocations before any stack cleanup.
private theorem abortUnwrap {s : StateTb} {f : FrameTb} {rest : List FrameTb}
    {b : Body} {bb : BasicBlock} {xs : Slots} {ts : Tags} {v : Val}
    {post : TerminalOut → Prop}
    (head : s.frames = f :: rest)
    (body : activeFrameBody (api 2) f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (last : f.frame.stmtIdx = bb.statements.length)
    (term : bb.terminator = .coreCall (.resultUnwrap (.int .i32 false) ty_1)
      [.move ⟨127, []⟩] ⟨126, []⟩ (some 51) .unreachable)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals
      (.resultUnwrap (.int .i32 false) ty_1) [.move ⟨127, []⟩] ⟨126, []⟩ = true)
    (place : (!moveDefinitelyDisjoint [.move ⟨127, []⟩] ⟨126, []⟩ ||
      callInPlaceArgsV2 f.frame.locals [.move ⟨127, []⟩] ||
      localIsIndirectV2 f.frame.locals 126) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals 126 = some (.int .i32 false))
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags s
      [.move ⟨127, []⟩] = .ok ([(ty_9, v)], [.none], xs, ts, s))
    (live : Trusted.MirSemantics.getElem? xs 126 = some blank)
    (recv : tbCoreRecvFacts (facts tbProgramMeta f b)
      [.move ⟨127, []⟩] [(ty_9, v)] = .ok {})
    (call : execCoreCallTb (facts tbProgramMeta f b) 126 {} s
      (.resultUnwrap (.int .i32 false) ty_1) [(ty_9, v)] [.none]
      (.int .i32 false) b.vtables = (.panicked, .none, s))
    (result : post (.aborted (extractCallerMemory s.callerMem s.mem))) :
    Runs (api 2) tbProgramMeta post s := by
  refine .done ?_ result
  have atEnd : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx =
      none := by
    rw [last]
    induction bb.statements with
    | nil => rfl
    | cons _ _ ih => exact ih
  have len : Nat.beq f.frame.stmtIdx bb.statements.length = true := by
    rw [last]
    exact Nat.beq_refl _
  unfold facts at call recv
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, atEnd,
    len, ite_prop_true True.intro, term, evalTerminatorTb, List.isEmpty,
    admitted, Bool.not_true, Bool.or_self, place,
    ite_bool_false (b := false) rfl, dest, actual, live, recv, call, blank]
  rfl

variable {s : StateTb} {x : WriterHeap.Heap} {d : Data} {ls : List Allocation}
  {page key : Bytes} {t u : Nat}

private def aborted (d : Data) (page key : Bytes) (o : TerminalOut) :=
  o = .aborted (RawInput.caller page d.bs (some key))

private theorem abort (a : Args) (h : Running d (some a.key) page s x ls)
    (wide : a.stop < 2 ^ 64) (large : 4294967296 ≤ a.stop) :
    run .offset (aborted d page a.key) s x 49 3
      (RawMark.summed a d) (RawDest.both .offset t u) := by
  let st := atFrame s {id := 1} x 2 49 3 (RawMark.summed a d)
    (RawDest.both .offset t u)
  let ⟨v, cast, ok, panic⟩ := overflows st wide large
  refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
    (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl
    cast rfl ok (LeafSlice.putLive rfl rfl) ?_
  refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
  refine abortUnwrap rfl rfl rfl rfl rfl rfl rfl rfl
    (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl (panic _) ?_
  change TerminalOut.aborted (extractCallerMemory s.callerMem s.mem) = _
  rw [h.caller]
  dsimp only [extractCallerMemory, extractCallerAllocations, RawInput.caller,
    LeafInput.memory, RawInput.extra]
  rw [h.receiver, h.backing, h.keyAlloc]
  rfl

private theorem failAfterChild (a : Args)
    (h : Running d (some a.key) page s x ls)
    (k : RawFlow.Kept (some a.row) ls s x)
    (eq : d.kind = .branch a.width a.n (a.i + 1))
    (tip : (x.path 1).tip = 2) (width : a.width = none)
    (lt : a.i < a.n) (start : a.start = keyOffset a.width a.n page a.i)
    (space : dataStart a.width a.n ≤ d.page.length)
    (table : endAt a.n a.i + 4 ≤ d.page.length)
    (bound : a.stop ≤ d.page.length) (large : 4294967296 ≤ a.stop) :
    after .nthPage a d (aborted d page a.key) s x := by
  have fit := Nat.lt_of_le_of_lt bound h.stored.small
  have small := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) fit
  refine RawCursor.place a h k eq tip ?_
    (RawProof.prior a h eq lt start space bound) ?_
  · intro zero
    rw [start, zero, keyOffset]
  intro y hy ky tipY
  refine RawJoin.checkWidth a hy ky eq tipY ?_
  intro z hz kz tipZ
  rw [width]
  refine steps 1 (t := atFrame s {id := 1} z 2 35 0 (RawOffset.start a d)
    RawCursor.tableTags) rfl ?_
  refine RawOffset.run a hz kz eq tipZ ?_
  intro q hq kq tipQ
  refine RawDest.prepare .offset a hq kq eq tipQ (hq.length.symm ▸ table) ?_
  intro r t u hr kr dest
  have wide : a.stop < 2 ^ 64 := Nat.lt_trans fit (by decide)
  refine RawMark.measure a hr kr dest wide small ?_
  intro w hw _ _
  exact abort a hw wide large

-- On abort the receiver records the increment and the page contains both
-- child writes. Neither the new table slot nor the key has been copied.
def Overflow (n i : Nat) (page key : Bytes) (child : Page) (sum : BitVec 128) :=
  let mid := writeChild page n (i + 1) child sum
  ∃ bs next, RawExec.Encoded (.branch none n i) page bs ∧
    RawExec.Encoded (.branch none n (i + 1)) mid next ∧
    RawStart.Completes 2 RawExec.nthName (RawInput.nth page bs key child sum i)
      (.aborted (RawInput.caller mid next (some key)))

theorem overflow {n i : Nat} {child : Page} (narrow : n < 65536)
    (small : page.length < 2 ^ 63) (lt : i < n) (ok : child.valid)
    (sum : BitVec 128) (space : dataStart none n ≤ page.length)
    (pos : Nat) (val : pos = keyOffset none n
      (writeChild page n (i + 1) child sum) i)
    (bound : pos + key.length ≤ page.length)
    (table : endAt n i + 4 ≤ page.length)
    (large : 4294967296 ≤ pos + key.length) :
    Overflow n i page key child sum := by
  have fits : PageInput.fits none := fun _ eq => nomatch eq
  let ⟨bs, stored⟩ := RawRecord.branch page none n i fits narrow
    (Nat.le_of_lt lt) small
  have size := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left _ _) bound) small
  have last : endAt n 0 ≤ page.length :=
    Nat.le_trans (Nat.le_add_right _ _) space
  have len := (child_lengths lt last child sum).2
  refine ⟨bs, _, stored.encoded, RawRecord.frame stored _ (i + 1) len lt, ?_⟩
  refine RawStart.nthResult stored key size child ok sum ?_
  intro s x h tip
  refine RawProof.children lt ok sum space pos h tip ?_
  intro id root st y rest a d hy ky tipY
  exact failAfterChild a hy ky rfl tipY rfl lt val space table bound large

end BranchCast

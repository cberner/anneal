-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafAppend
import NarrowLimits

namespace LeafCast
open Trusted.MirAst Trusted.MirSemantics Spec TbTrace
open LeafMir LeafCall LeafContext LeafState LeafPlan LeafOffset WriterHeap
open LeafWidth (Field)
open Anneal.MirSymExec.V2.ProgramExec (unsigned try_unsigned)
open Anneal.InitLemmas (bv_toNat_ofNat_of_lt)
open Anneal.MirWp

-- Obtain the Err payload with the exact enum and struct identities
-- selected by the captured Result type at the destination.
private theorem reject {l : AdtEnumLayout} {ok err : StructLayout}
    {c eid n : Nat} (s : StateTb) (dst : Nat)
    (wide : n < 2 ^ 64) (large : 4294967296 ≤ n) :
    execCoreCallTb {} dst {} s (.intTryFrom .isize false .i32 false)
      [(.int .isize false, word n)] [.none]
      (Narrow.returned l ok err .i32 c eid) [] =
      (.ok (.adtVal 1 (.tuple [Narrow.bad eid])) s.mem, .none, s) := by
  have bits := bv_toNat_ofNat_of_lt
    (Nat.lt_trans wide (by decide : 2^64 < 2^128))
  have fits : (BitVec.ofNat 128 n).toNat < intWidthModulus .isize := by
    rw [bits]; exact wide
  have fails : decide ((BitVec.ofNat 128 n).toNat < intWidthModulus .i32) =
      false := by
    rw [bits]; exact decide_eq_false (Nat.not_lt_of_ge large)
  have valid : enumAdmitted (Narrow.reason eid) = true := by
    change enumAdmitted (Narrow.reason 0) = true
    rfl
  dsimp only [execCoreCallTb, execCoreCallOpWithVTablesOutcome,
    Narrow.returned, Narrow.failure]
  rw [show word n = unsigned .isize (BitVec.ofNat 128 n) from rfl,
    try_unsigned fits rfl valid rfl fails]
  rfl

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap} {t u : Nat}

private theorem caller {pg : Bytes} (h : Running d (some a) pg s x) :
    extractCallerMemory s.callerMem s.mem = cm (some a) pg d.bs := by
  rw [h.caller]
  dsimp only [extractCallerMemory, extractCallerAllocations, cm,
    LeafInput.memory, args, LeafInput.inputs]
  rw [h.receiver, h.backing, h.keyAlloc, h.valueAlloc]
  rfl

-- Keep the already computed frame and heap abstract while checking
-- dispatch. The captured program aborts on a panicking core call.
private theorem unwrap {st : StateTb} {f : FrameTb} {b : Body} {bb : BasicBlock}
    {i j target : Nat} {vals : List (MirTy × Val)} {tags ts : TbTrace.Tags}
    {xs : Slots} {r : MiriTypeFacts} {old : Option Val}
    (head : st.frames = [f])
    (body : activeFrameBody (api 1) f.frame = some b)
    (block : Trusted.MirSemantics.getElem? b.basicBlocks f.frame.blockIdx =
      some bb)
    (last : Trusted.MirSemantics.getElem? bb.statements f.frame.stmtIdx = none)
    (len : Nat.beq f.frame.stmtIdx bb.statements.length = true)
    (term : bb.terminator = .coreCall (.resultUnwrap (.int .i32 false) ty_1)
      [.move ⟨j, []⟩] ⟨i, []⟩ (some target) .unreachable)
    (admitted : coreCallOperandsAdmittedV2 f.frame.locals
      (.resultUnwrap (.int .i32 false) ty_1) [.move ⟨j, []⟩] ⟨i, []⟩ = true)
    (place : (!moveDefinitelyDisjoint [.move ⟨j, []⟩] ⟨i, []⟩ ||
      callInPlaceArgsV2 f.frame.locals [.move ⟨j, []⟩] ||
      localIsIndirectV2 f.frame.locals i) = false)
    (dest : Trusted.MirSemantics.getElem? b.locals i = some (.int .i32 false))
    (actual : evalArgOperandsTb b.locals f.frame.locals f.localTags st
      [.move ⟨j, []⟩] = .ok (vals, tags, xs, ts, st))
    (live : Trusted.MirSemantics.getElem? xs i = some (.immediate old))
    (recv : tbCoreRecvFacts (facts tbProgramMeta f b) [.move ⟨j, []⟩] vals =
      .ok r)
    (call : execCoreCallTb (facts tbProgramMeta f b) i r st
      (.resultUnwrap (.int .i32 false) ty_1) vals tags (.int .i32 false)
      b.vtables = (.panicked, .none, st)) :
    evalStepTbWith (api 1) tbProgramMeta 0 st =
      .done (.aborted (extractCallerMemory st.callerMem st.mem)) := by
  unfold facts at call recv
  simp only [evalStepTbWith, evalStepTbWithState, head, body, block, last,
    len, ite_prop_true True.intro, term, evalTerminatorTb, List.isEmpty,
    admitted, Bool.not_true, Bool.or_self, place,
    ite_bool_false (b := false) rfl, dest, actual, live, recv, call]
  rfl

-- The checked usize sum is in local 95 or 159. Move it into TryFrom,
-- retire the operand, then execute the captured unwrap with Err.
private theorem abortSum (f : Field)
    (h : Running d (some a) (page f d a) s x)
    (wide : stop f d a < 2 ^ 64) (large : 4294967296 ≤ stop f d a)
    (out : LeafPlan.outcome d a = .aborted (cm (some a) (page f d a) d.bs)) :
    LeafLength.summed f d a s x t u := by
  have halted : TerminalOut.aborted (extractCallerMemory s.callerMem s.mem) =
      LeafPlan.outcome d a := by rw [caller h, out]
  cases f <;> (
    refine TbTrace.core rfl rfl rfl rfl rfl rfl rfl rfl
      (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl
      (reject _ _ wide large) rfl rfl (LeafSlice.putLive rfl rfl) ?_
    refine TbTrace.discard rfl rfl rfl rfl rfl rfl rfl ?_
    refine .done ?_ halted
    exact unwrap rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (TbTrace.argument rfl rfl rfl rfl rfl) rfl rfl rfl
  )

private theorem abortEnd (f : Field) (p : Attempt d a)
    (h : Running d (some a) (page f d a) s x) (tip : (x.path 1).tip = 2)
    (var : f.width d = none) (large : 4294967296 ≤ stop f d a)
    (out : LeafPlan.outcome d a = .aborted (cm (some a) (page f d a) d.bs)) :
    loaded f d a s x := by
  refine LeafTable.index f h tip p var ?_
  intro y t u hy owner
  refine LeafLength.measure f hy owner p ?_
  intro z hz _
  exact abortSum f hz (wide f p) large out

-- Observe the caller allocations at panic. No cleanup or panic handler
-- after the terminal observation is part of the claim.
def Aborts (q : Query) (mem : CallerMemory) :=
  let prog := api 1
  let result := TerminalOut.aborted mem
  BodyStaticAdmittedTb program body_1 = true ∧ ValidEntryArgsTb body_1 q ∧
    WellFormedTbWith prog tbProgramMeta q ∧
    ¬DivergesTbWith prog tbProgramMeta q ∧
    BehaviorTbWith prog tbProgramMeta q result ∧
    ∀ o, BehaviorTbWith prog tbProgramMeta q o → o = result

private theorem abort {mem : CallerMemory} (p : Attempt d a)
    (out : LeafPlan.outcome d a = .aborted mem)
    (next : ∀ u y, Running d (some a) d.page u y → (y.path 1).tip = 2 →
      LeafPlan.run d a u y 25 1 (LeafMarkSlot.placed a (k d) (v d))) :
    Aborts (LeafInput.append d.page d.bs a) mem := by
  let ⟨valid, s, x, init, h, tip⟩ :=
    LeafStart.enterAppend (d := d) (a := a) p.stored p.keySmall p.valueSmall
  have path := LeafAppend.positions p h tip next
  rw [out] at path
  exact ⟨LeafTypes.append, valid, TbTrace.outcome init path⟩

theorem abortKey (p : Attempt d a) (var : d.c.keyWidth = none)
    (large : 4294967296 ≤ k d + a.1.length) :
    Aborts (LeafInput.append d.page d.bs a) (cm (some a) d.page d.bs) := by
  have out : LeafPlan.outcome d a = .aborted (cm (some a) d.page d.bs) := by
    unfold LeafPlan.outcome
    rw [ite_eq_left (And.intro var large)]
  refine abort p out ?_
  intro s x h tip
  refine LeafMarkSlot.key h tip p ?_ ?_
  · intro y hy root width
    exact abortEnd .key p hy root width large out
  · intro _ _ _ _ fixed
    rw [var] at fixed
    cases fixed

theorem abortValue (p : Attempt d a)
    (fit : d.c.keyWidth = none → k d + a.1.length < 4294967296)
    (var : d.c.valueWidth = none) (large : 4294967296 ≤ v d + a.2.length) :
    Aborts (LeafInput.append d.page d.bs a) (cm (some a) (mid d a) d.bs) := by
  have out : LeafPlan.outcome d a = .aborted (cm (some a) (mid d a) d.bs) := by
    unfold LeafPlan.outcome
    rw [ite_eq_right (fun h => Nat.not_le_of_gt (fit h.1) h.2),
      ite_eq_left (And.intro var large)]
  refine abort p out ?_
  intro s x h tip
  refine LeafAppend.throughKey p fit h tip ?_
  intro st z hz root
  refine LeafMarkSlot.value hz root p ?_ ?_
  · intro y hy ty width
    exact abortEnd .value p hy ty width large out
  · intro _ _ _ _ fixed
    rw [var] at fixed
    cases fixed

end LeafCast

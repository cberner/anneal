-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Init.NotationExtra
public import Init.Data.List.Basic
public import Trusted.Concurrency
public import Anneal.ClassicalEm
public import Anneal.InitLemmas
public import Anneal.MirWp.TbStack
public import Anneal.MiriTreeBorrows.Claims

public section

/-!
# Canaries for what a run leaves to its caller under Tree Borrows

The functions below are safe, and their runs have no undefined behavior on the
machine. But a safe caller has some when it goes on with what they leave it, or
even before that. So a claim about them must be false, whether they return,
unwind, abort, or never end.

Each theorem fails if the claims about such a program are about runs that are
not watched (`Trusted.Framework.ofRunsTb`), or if one of the ends asks nothing
(`Trusted.MirSemantics.tbEndRun`).
-/

namespace Anneal.MiriTreeBorrows.RunEnd

open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp
open Anneal.InitLemmas

@[expose] def byte : MirTy := .int .i8 false

/-- A function with one parameter that does `stmts` and then returns or, if
`unwinds` holds, panics. -/
@[expose] def function (locals : List MirTy) (stmts : List StatementKind)
    (unwinds : Bool) : Body :=
  { argumentCount := 1
    identity := "anneal::run_end"
    locals := .unit :: locals
    basicBlocks := [{
      statements := stmts
      terminator := match unwinds with
        | false => .return_
        | true => .assert (.constant ⟨.bool, .scalar 0⟩) true .boundsCheck 0
            .continue_ }] }

/-- The program with `body`. A panic aborts it if `aborts` holds. -/
@[expose] def program (body : Body) (aborts : Bool := false) : Program :=
  { scope := .unit
    panicStrategy := match aborts with
      | false => .unwind
      | true => .abort
    pointerWidthBits := 64
    mirProfileVersion := 3
    hasLocalPanicHandler := false
    bodies := [body] }

/-- `|p: &mut &u8| { let x = 7; *p = unsafe { &*&raw const x } }` -/
@[expose] def storeLocal : Bool → Body :=
  function [.ref .mut (.ref .shared byte), byte, .rawPtr .shared byte] [
    .storageLive 2,
    .assign ⟨2, []⟩ (.use (.constant ⟨byte, .scalar 7⟩)),
    .assign ⟨3, []⟩ (.addressOf .shared ⟨2, []⟩),
    .assign ⟨1, [.deref]⟩ (.ref .shared ⟨3, [.deref]⟩),
    .storageDead 2]

/-- `|p: &mut bool| unsafe { *(&raw mut *p as *mut u8) = 2 }` -/
@[expose] def storeTwo : Bool → Body :=
  function [.ref .mut .bool, .rawPtr .mut .bool, .rawPtr .mut byte] [
    .storageLive 2,
    .assign ⟨2, []⟩ (.addressOf .mut ⟨1, [.deref]⟩),
    .assign ⟨3, []⟩ (.cast .ptrToPtr (.copy ⟨2, []⟩) (.rawPtr .mut byte)),
    .assign ⟨3, [.deref]⟩ (.use (.constant ⟨byte, .scalar 2⟩)),
    .storageDead 2]

/-- `|p: &mut bool| unsafe { (*(&raw mut *p as *mut [u8; 2]))[1] = 2 }` -/
@[expose] def storeBeside : Bool → Body :=
  function [.ref .mut .bool, .rawPtr .mut .bool,
      .rawPtr .mut (.array byte 2)] [
    .assign ⟨2, []⟩ (.addressOf .mut ⟨1, [.deref]⟩),
    .assign ⟨3, []⟩ (.cast .ptrToPtr (.copy ⟨2, []⟩)
      (.rawPtr .mut (.array byte 2))),
    .assign ⟨3, [.deref, .constantIndex 1 2 false]⟩
      (.use (.constant ⟨byte, .scalar 2⟩))]

/-- `body` with `loop {}` in place of its end. -/
@[expose] def thenLoops (body : Body) : Body :=
  { body with
    basicBlocks := body.basicBlocks.map
      (fun block => { block with terminator := .goto 1 }) ++
        [{ statements := [], terminator := .goto 1 }] }

/-- `|p: &mut bool| unsafe {
  (*(&raw mut *p as *mut [u8; 2]))[1] = 2;
  loop {}
}` -/
@[expose] def storeBesideLoop : Body := thenLoops (storeBeside false)

/-- `|p: &mut bool| unsafe {
  *(&raw mut *p) = true;
  loop {}
}` -/
@[expose] def storeOwnLoop : Body :=
  thenLoops (function [.ref .mut .bool, .rawPtr .mut .bool] [
    .assign ⟨2, []⟩ (.addressOf .mut ⟨1, [.deref]⟩),
    .assign ⟨2, [.deref]⟩ (.use (.constant ⟨.bool, .scalar 1⟩))] false)

/-- `|p: &mut &mut bool| unsafe {
  (*(&raw mut **p as *mut [u8; 2]))[1] = 2
}` -/
@[expose] def storeBehind : Bool → Body :=
  function [.ref .mut (.ref .mut .bool), .rawPtr .mut .bool,
      .rawPtr .mut (.array byte 2), .ref .mut .bool] [
    .assign ⟨4, []⟩ (.use (.copy ⟨1, [.deref]⟩)),
    .assign ⟨2, []⟩ (.addressOf .mut ⟨4, [.deref]⟩),
    .assign ⟨3, []⟩ (.cast .ptrToPtr (.copy ⟨2, []⟩)
      (.rawPtr .mut (.array byte 2))),
    .assign ⟨3, [.deref, .constantIndex 1 2 false]⟩
      (.use (.constant ⟨byte, .scalar 2⟩))]

/-- `|p: &mut &u8| unsafe { *(&raw const **p as *mut u8) = 7 }` -/
@[expose] def storeShared : Bool → Body :=
  function [.ref .mut (.ref .shared byte), .ref .shared byte,
      .rawPtr .shared byte, .rawPtr .mut byte] [
    .assign ⟨2, []⟩ (.use (.copy ⟨1, [.deref]⟩)),
    .assign ⟨3, []⟩ (.addressOf .shared ⟨2, [.deref]⟩),
    .assign ⟨4, []⟩ (.cast .ptrToPtr (.copy ⟨3, []⟩) (.rawPtr .mut byte)),
    .assign ⟨4, [.deref]⟩ (.use (.constant ⟨byte, .scalar 7⟩))]

/-- `unsafe fn(p: *mut bool) { (*(p as *mut [u8; 2]))[1] = 2 }`, or the same
function without the first `unsafe`. -/
@[expose] def storeBesideRaw (isUnsafe : Bool) : Body :=
  { function [.rawPtr .mut .bool, .rawPtr .mut (.array byte 2)] [
      .assign ⟨2, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩)
        (.rawPtr .mut (.array byte 2))),
      .assign ⟨2, [.deref, .constantIndex 1 2 false]⟩
        (.use (.constant ⟨byte, .scalar 2⟩))] false with
    isUnsafe := isUnsafe }

/-- A caller that passes a reference to allocation 1. -/
@[expose] def caller (first : List AllocByte)
    (second : List AllocByte := [.init 5 none]) : Query :=
  { args := [.ptr ⟨some 1, 0, .isize⟩]
    callerMem := ⟨[
      { allocId := 1, alignLog2 := 3, mutability := .mut, bytes := first
        live := true },
      { allocId := 2, alignLog2 := 0, mutability := .mut, bytes := second
        live := true }]⟩ }

/-- Allocation 1 has a reference to allocation 2. -/
@[expose] def refCaller : Query := caller (List.replicate 8 (.init 0 (some 2)))

/-- Allocation 1 has the `bool` `false`. -/
@[expose] def boolCaller : Query := caller [.init 0 none]

/-- The `bool` `false` and the byte `other`. -/
@[expose] def pair (other : UInt8) : List AllocByte :=
  [.init 0 none, .init other none]

/-- Allocation 1 has a `bool` and another byte, to which the caller can have a
mutable reference. -/
@[expose] def pairCaller : Query := caller (pair 5)

/-- Allocation 1 has a reference to the `bool` in allocation 2, which also has
another byte. -/
@[expose] def pairRefCaller : Query :=
  caller (List.replicate 8 (.init 0 (some 2))) (pair 5)

/-- The claims about `body` cover the caller `q`. From there a watched run gets
to a state in which a run that is not watched ends. But the claims are false. -/
@[expose] def RefusedAtEnd (body : Body) (q : Query) (aborts : Bool := false) :
    Prop :=
  let p := program body aborts
  MirProfileV3Tb.programAdmitted p = true ∧
    MirProfileV3Tb.bodyAdmitted p body = true ∧
    MirProfileV3Tb.entryDom body q ∧
    (∃ s₀ s out,
      initStateTbWith (runs := watchedRuns) p { bodyMeta := [] } q = .ok s₀ ∧
      ReachesTbWith (runs := watchedRuns) p { bodyMeta := [] } s₀ s ∧
      evalStepTbWith (runs := unwatchedRuns) p { bodyMeta := [] } 0 s =
        .done out) ∧
    ¬ MirProfileV3Tb.wellFormed p q ∧
    ¬ (MirProfileV3WithStubs []).wellFormed p q

/-! ## The steps of the runs -/

/-- The borrow tree of an allocation with `size` bytes and the root tag `tag`,
from which the tags in `others` come. -/
private def treeOf (aid tag size : Nat) (others : List MiriTagEntry := []) :
    MiriAllocTree :=
  ⟨aid, ⟨tag, none, others.map (·.tag)⟩ ::
      others.map (fun other => ⟨other.tag, some tag, []⟩),
    [⟨0, size, ⟨tag, ⟨.unique, true, .none⟩⟩ :: others⟩]⟩

/-- The tag of a mutable reference through which the last write went. -/
private def active (tag : Nat) : MiriTagEntry := ⟨tag, ⟨.unique, true, .none⟩⟩

/-- A tag that a write through another one has disabled. -/
private def disabled (tag : Nat) : MiriTagEntry :=
  ⟨tag, ⟨.disabled, true, .write⟩⟩

/-- A tag from `tbTrackTag` that no access went through. -/
private def unused (tag : Nat) : MiriTagEntry := ⟨tag, ⟨.cell, false, .write⟩⟩

/-- A tag from `tbTrackTag` through which the last write went. -/
private def used (tag : Nat) : MiriTagEntry := ⟨tag, ⟨.cell, true, .none⟩⟩

/-- A tag from `tbWitness`. -/
private def witness (tag : Nat) : MiriTagEntry :=
  ⟨tag, ⟨.frozen, false, .read⟩⟩

/-- A tag from `tbWitness` that a write has disabled. -/
private def lost (tag : Nat) : MiriTagEntry :=
  ⟨tag, ⟨.disabled, false, .write⟩⟩

/-- A watched run of `body` from `q` before statement `n`. `others` are the
locals after the parameter, which has the tag 3. `tags` is the number of tags
that the statements have created, and `mem` is the memory after them. `slot` is
the tag of the reference in allocation 1, if there is one. At the start, that is
the tag 4 from `tbTrackPointers`, and the caller has the witnesses 5 and 6. If
the statements have stored another one, they have disabled the witness 5.
`target` are the tags of allocation 2 then, without the root. `trees` are the
borrow trees of the local allocations with their roots. -/
private noncomputable def before (n : Nat) (body : Body) (q : Query)
    (others : List (LocalSlot × TbTagVal)) (tags : Nat) (mem : List Allocation)
    (slot : Option Nat) (trees : List (Nat × MiriAllocTree) := [])
    (target : List MiriTagEntry := [unused 4, witness 6]) : StateTb :=
  let size := match q.callerMem.allocations with
    | [_, other] => other.bytes.length
    | _ => 0
  { frames := [{
      frameId := 1
      frame := {
        defId := 0, blockIdx := 0, stmtIdx := n
        locals := .immediate (some .unit) ::
          .immediate (some (.ptr ⟨some 1, 0, .isize⟩)) :: others.map (·.1) }
      localTags := .none :: .ptrTag (some 3) :: others.map (·.2) }]
    nextFrameId := 2
    nextTag := (match slot with | none => 4 | some _ => 7) + tags
    tbState := {
      frames := [⟨1, [(1, 3)]⟩]
      allocTrees :=
        (match slot with
          | none => [treeOf 1 1 1 [active 3], treeOf 2 2 1]
          | some tag =>
            let first := if Nat.beq tag 4 then witness 5 else lost 5
            [treeOf 1 1 8 [active 3, first], treeOf 2 2 size target]) ++
        trees.map (·.2) }
    memTags := match slot with | none => [] | some tag => [⟨1, 0, tag⟩]
    allocRootTags := trees.map (fun t => (t.2.allocId, t.1)) ++ [(2, 2), (1, 1)]
    callerMem := q.callerMem
    mem := { nextAllocId := 3 + trees.length, allocations := mem }
    run := {
      argTys := (body.locals.drop 1).take 1, args := q.args
      argTags := [.ptrTag (some 3)], mayBreakRefs := true
      memTags := match slot with | none => [] | some _ => [⟨1, 0, 4⟩]
      tracked := match slot with | none => [] | some _ => [(2, 4)]
      rawPtrsUsed := true
      witnesses := match slot with | none => [] | some _ => [(2, 6), (1, 5)] } }

/-- A local without a value. -/
private abbrev empty : LocalSlot × TbTagVal := (.immediate none, .none)

/-- A local with a pointer to allocation `aid`. -/
private abbrev pointer (aid : AllocId) (tag : Nat) : LocalSlot × TbTagVal :=
  (.immediate (some (.ptr ⟨some aid, 0, .isize⟩)), .ptrTag (some tag))

/-- The run that begins in the state `s 0` goes through `s 1` and so on to
`s n`. -/
private def Steps (p : Program) (s : Nat → StateTb) : Nat → Prop
  | 0 => True
  | n + 1 => Steps p s n ∧
    evalStepTbWith (runs := watchedRuns) p { bodyMeta := [] } 0 (s n) =
      .step (s (n + 1))

/-- The memory after the store of the reference. Allocation 3 is the local. -/
private def localEnd (live : Bool) : List Allocation := [
  { allocId := 1, alignLog2 := 3, mutability := .mut
    bytes := List.replicate 8 (.init 0 (some 3)), live := true },
  { allocId := 2, alignLog2 := 0, mutability := .mut, bytes := [.init 5 none]
    live := true },
  { allocId := 3, alignLog2 := 0, mutability := .mut, bytes := [.init 7 none]
    live := live }]

private noncomputable def localState (unwinds : Bool) : Nat → StateTb
  | 0 => before 0 (storeLocal unwinds) refCaller [(.dead, .none), empty] 0
      refCaller.callerMem.allocations (some 4)
  | 1 => before 1 (storeLocal unwinds) refCaller [empty, empty] 0
      refCaller.callerMem.allocations (some 4)
  | 2 => before 2 (storeLocal unwinds) refCaller
      [(.immediate (some (.scalar ⟨.i8, false, 7⟩)), .none), empty] 0
      refCaller.callerMem.allocations (some 4)
  | 3 => before 3 (storeLocal unwinds) refCaller
      [(.indirect ⟨3, 0⟩, .none), pointer 3 7] 1
      (refCaller.callerMem.allocations ++ [
        { allocId := 3, alignLog2 := 0, mutability := .mut
          bytes := [.init 7 none], live := true }])
      (some 4) [(7, treeOf 3 7 1)]
  | 4 => before 4 (storeLocal unwinds) refCaller
      [(.indirect ⟨3, 0⟩, .none), pointer 3 7] 2 (localEnd true) (some 8)
      [(7, treeOf 3 7 1 [⟨8, ⟨.frozen, true, .read⟩⟩])]
  | _ => before 5 (storeLocal unwinds) refCaller [(.dead, .none), pointer 3 7] 2
      (localEnd false) (some 8) [(7, treeOf 3 7 1 [disabled 8])]

private noncomputable def boolState (unwinds : Bool) : Nat → StateTb
  | 0 => before 0 (storeTwo unwinds) boolCaller [(.dead, .none), empty] 0
      boolCaller.callerMem.allocations none
  | 1 => before 1 (storeTwo unwinds) boolCaller [empty, empty] 0
      boolCaller.callerMem.allocations none
  | 2 => before 2 (storeTwo unwinds) boolCaller [pointer 1 3, empty] 0
      boolCaller.callerMem.allocations none
  | 3 => before 3 (storeTwo unwinds) boolCaller [pointer 1 3, pointer 1 3] 0
      boolCaller.callerMem.allocations none
  | 4 => before 4 (storeTwo unwinds) boolCaller [pointer 1 3, pointer 1 3] 0
      (caller [.init 2 none]).callerMem.allocations none
  | _ => before 5 (storeTwo unwinds) boolCaller [(.dead, .none), pointer 1 3] 0
      (caller [.init 2 none]).callerMem.allocations none

/-- `st` with a tree for allocation `aid` that has the root tag `aid` and other
tags. Its two bytes have the states `first` and `second` of these. -/
private noncomputable def withPair (st : StateTb) (aid : AllocId)
    (first second : List MiriTagEntry) : StateTb :=
  { st with tbState := { st.tbState with
      allocTrees := miriReplaceAllocTree
        { treeOf aid aid 2 first with
          segments := [⟨0, 1, active aid :: first⟩,
            ⟨1, 1, active aid :: second⟩] }
        st.tbState.allocTrees } }

/-- The parameter has the tag 3. Only the last statement uses it for the second
byte. -/
private noncomputable def besideState (unwinds : Bool) (n : Nat) : StateTb :=
  let state (others : List (LocalSlot × TbTagVal)) (byte : UInt8)
      (second : MiriTagEntry) :=
    withPair (before n (storeBeside unwinds) pairCaller others 0
      (caller (pair byte)).callerMem.allocations none) 1 [active 3] [second]
  let unused : MiriTagEntry := ⟨3, ⟨.reservedFrz false, false, .none⟩⟩
  match n with
  | 0 => state [empty, empty] 5 unused
  | 1 => state [pointer 1 3, empty] 5 unused
  | 2 => state [pointer 1 3, pointer 1 3] 5 unused
  | _ => state [pointer 1 3, pointer 1 3] 2 (active 3)

/-- `st` in the loop of `thenLoops`. -/
private noncomputable def looping (st : StateTb) : StateTb :=
  { st with frames := st.frames.map fun f =>
      { f with frame := { f.frame with blockIdx := 1, stmtIdx := 0 } } }

/-- The states of `storeBesideLoop`. They are those of `storeBeside`, but at the
end the run stays in the second block. -/
private noncomputable def loopState : Nat → StateTb
  | 0 => besideState false 0
  | 1 => besideState false 1
  | 2 => besideState false 2
  | 3 => besideState false 3
  | _ => looping (besideState false 3)

/-- The states of `storeOwnLoop`. -/
private noncomputable def ownLoopState : Nat → StateTb
  | 0 => before 0 storeOwnLoop boolCaller [empty] 0
      boolCaller.callerMem.allocations none
  | 1 => before 1 storeOwnLoop boolCaller [pointer 1 3] 0
      boolCaller.callerMem.allocations none
  | 2 => before 2 storeOwnLoop boolCaller [pointer 1 3] 0
      (caller [.init 1 none]).callerMem.allocations none
  | _ => looping (before 2 storeOwnLoop boolCaller [pointer 1 3] 0
      (caller [.init 1 none]).callerMem.allocations none)

/-- The pointers have the tag 4, as the reference that they come from. Only the
last statement uses it, and only for the second byte. -/
private noncomputable def behindState (unwinds : Bool) (n : Nat) : StateTb :=
  let state (others : List (LocalSlot × TbTagVal)) (byte : UInt8) :=
    before n (storeBehind unwinds) pairRefCaller others 0
      (caller (List.replicate 8 (.init 0 (some 2)))
        (pair byte)).callerMem.allocations (some 4)
  match n with
  | 0 => state [empty, empty, empty] 5
  | 1 => state [empty, empty, pointer 2 4] 5
  | 2 => state [pointer 2 4, empty, pointer 2 4] 5
  | 3 => state [pointer 2 4, pointer 2 4, pointer 2 4] 5
  | _ => withPair (state [pointer 2 4, pointer 2 4, pointer 2 4] 2) 2
      [unused 4, witness 6] [used 4, lost 6]

/-- The pointers have the tag 4. The last statement writes through it, which
ends the reference that the caller has to the same byte. -/
private noncomputable def sharedState (unwinds : Bool) (n : Nat) : StateTb :=
  let state (others : List (LocalSlot × TbTagVal)) :=
    before n (storeShared unwinds) refCaller others 0
      refCaller.callerMem.allocations (some 4)
  match n with
  | 0 => state [empty, empty, empty]
  | 1 => state [pointer 2 4, empty, empty]
  | 2 => state [pointer 2 4, pointer 2 4, empty]
  | 3 => state [pointer 2 4, pointer 2 4, pointer 2 4]
  | _ => before 4 (storeShared unwinds) refCaller
      [pointer 2 4, pointer 2 4, pointer 2 4] 0
      (caller (List.replicate 8 (.init 0 (some 2)))
        [.init 7 none]).callerMem.allocations (some 4)
      (target := [used 4, lost 6])

private theorem reaches_queries [runs : RunWatch] {p : Program} {s t : StateTb}
    (h : ReachesTbWith p { bodyMeta := [] } s t) :
    ReachesWithQueriesTb [] p s t := by
  induction h with
  | refl => exact .refl _
  | @tail t _ _ e ih =>
    refine .tail ih ?_
    unfold StepWithQueriesTb
    cases h : evalStepTbWith p { bodyMeta := [] } 0 t with
    | step _ | done _ => exact e
    | fault k => cases k with
      | undefined => exact e
      | unsupported =>
        cases hfixed : alignOffsetStepTb p t with
        | true => exact e
        | false => exact nomatch h.symm.trans ((TbChoice.step_iff hfixed).mp e)

private theorem reaches {p : Program} {s : Nat → StateTb} :
    ∀ {n : Nat}, Steps p s n →
      ReachesTbWith (runs := watchedRuns) p { bodyMeta := [] } (s 0) (s n)
  | 0, _ => .refl (runs := watchedRuns) _
  | _ + 1, ⟨h, hstep⟩ =>
    .tail (runs := watchedRuns) (reaches h)
      (TbChoice.step_of_eval (runs := watchedRuns) hstep)

private theorem refused {body : Body} {q : Query} {aborts : Bool}
    (s : Nat → StateTb) (n : Nat) {out : TerminalOut}
    (hprogram : MirProfileV3Tb.programAdmitted (program body aborts) = true)
    (hbody : MirProfileV3Tb.bodyAdmitted (program body aborts) body = true)
    (hentry : MirProfileV3Tb.entryDom body q)
    (hbreaks : programMayBreakRefsTb (program body aborts) = true)
    (hinit : initStateTbWith (runs := watchedRuns) (program body aborts)
      { bodyMeta := [] } q = .ok (s 0))
    (hsteps : Steps (program body aborts) s n)
    (hdone : evalStepTbWith (runs := unwatchedRuns) (program body aborts)
      { bodyMeta := [] } 0 (s n) = .done out)
    (hend : evalStepTbWith (runs := watchedRuns) (program body aborts)
      { bodyMeta := [] } 0 (s n) = .fault .unsupported)
    (hquery : startQueryTb (runs := watchedRuns) (program body aborts) (s n) =
      none)
    (hfixed : alignOffsetStepTb (program body aborts) (s n) = false := by
      rfl) :
    RefusedAtEnd body q aborts := by
  have hreach := reaches hsteps
  refine ⟨hprogram, hbody, hentry, ⟨_, _, _, hinit, hreach, hdone⟩, ?_, ?_⟩
  · intro hwf
    have hwf := ((Claims.of_well_formed (runs := watchedRuns) hbreaks
      (fun runs => WellFormedTbWith (runs := runs) (program body aborts)
        { bodyMeta := [] } q)
      fun runs => StepTbWith (runs := runs) (program body aborts)
        { bodyMeta := [] }).mp hwf).1
    refine hwf.2 .unsupported ?_
    unfold ReachesResultTbWith
    rw [hinit]
    exact ⟨_, hreach, (TbChoice.step_iff (runs := watchedRuns) hfixed).mpr hend⟩
  · intro hwf
    have hwf := ((Claims.of_well_formed (runs := watchedRuns) hbreaks
      (fun runs => WellFormedWithQueriesTb (runs := runs) []
        (program body aborts) q)
      fun runs => StepWithQueriesTb (runs := runs) []
        (program body aborts)).mp hwf).1
    refine hwf.2 .unsupported ?_
    unfold ReachesQueryResultTb
    rw [hinit]
    refine ⟨_, reaches_queries (runs := watchedRuns) hreach, ?_⟩
    unfold StepWithQueriesTb
    rw [hend]
    dsimp only
    rw [hfixed]
    change resolveQueryTb (runs := watchedRuns) [] _ _ _
    unfold resolveQueryTb
    rw [hquery]

/-! ## The canaries -/

/-- All claims of both models about a program are about watched runs if one of
its bodies can break references, and else about runs that are not watched. The
claim that no run reaches a fault asks more of a watched run that never ends. -/
theorem canary_run_end_claims [runs : RunWatch] {p : Program}
    (h : programMayBreakRefsTb p = runs.watched) (q : Query)
    (stubs : List MirAssumedStub) :
    ((MirProfileV3Tb.wellFormed p q ↔
        WellFormedTbWith p { bodyMeta := [] } q ∧ (runs.watched = true →
          EndlessRunsKeptTb (StepTbWith p { bodyMeta := [] }) p
            { bodyMeta := [] } q)) ∧
      MirProfileV3Tb.diverges p q = DivergesTbWith p { bodyMeta := [] } q ∧
      MirProfileV3Tb.faultsUB p q = (programChoicesExactV2 p = true ∧
        ReachesResultTbWith p { bodyMeta := [] } q (.fault .undefined)) ∧
      (∀ result, MirProfileV3Tb.produces p q result ↔
        ∃ out, BehaviorTbWith p { bodyMeta := [] } q out ∧
          mapMirTerminalOut out = result) ∧
      ∀ safety, MirProfileV3Tb.callSafetyAt p safety q =
        CallSiteSafetyTbWith p { bodyMeta := [] } safety q) ∧
    ((MirProfileV3WithStubs stubs).wellFormed p q ↔
        WellFormedWithQueriesTb stubs p q ∧ (runs.watched = true →
          EndlessRunsKeptTb (StepWithQueriesTb stubs p) p { bodyMeta := [] }
            q)) ∧
      (MirProfileV3WithStubs stubs).diverges p q =
        DivergesWithQueriesTb stubs p q ∧
      (MirProfileV3WithStubs stubs).faultsUB p q =
        (programChoicesExactV2 p = true ∧
          ReachesQueryResultTb stubs p q (.fault .undefined)) ∧
      (∀ result, (MirProfileV3WithStubs stubs).produces p q result ↔
        ∃ out, ReachesQueryResultTb stubs p q (.done out) ∧
          mapMirTerminalOut out = result) ∧
      ∀ safety, (MirProfileV3WithStubs stubs).callSafetyAt p safety q =
        callSiteSafetyForTb (ReachesWithQueriesTb stubs p)
          (StepWithQueriesTb stubs p) p { bodyMeta := [] } safety q := by
  have of (claim : RunWatch → Prop) : ofRunsTb p claim = claim runs :=
    Claims.of_runs h claim
  exact ⟨⟨Claims.of_well_formed h
        (fun runs => WellFormedTbWith (runs := runs) p { bodyMeta := [] } q)
        fun runs => StepTbWith (runs := runs) p { bodyMeta := [] },
      of fun runs => DivergesTbWith (runs := runs) p { bodyMeta := [] } q,
      congrArg (programChoicesExactV2 p = true ∧ ·) <| of fun runs =>
        ReachesResultTbWith (runs := runs) p { bodyMeta := [] } q
          (.fault .undefined),
      fun _ => ⟨fun ⟨out, h, e⟩ => ⟨out, (of _).mp h, e⟩,
        fun ⟨out, h, e⟩ => ⟨out, (of _).mpr h, e⟩⟩,
      fun safety => of fun runs => CallSiteSafetyTbWith (runs := runs) p
        { bodyMeta := [] } safety q⟩,
    Claims.of_well_formed h
      (fun runs => WellFormedWithQueriesTb (runs := runs) stubs p q)
      fun runs => StepWithQueriesTb (runs := runs) stubs p,
    of fun runs => DivergesWithQueriesTb (runs := runs) stubs p q,
    congrArg (programChoicesExactV2 p = true ∧ ·) <| of fun runs =>
      ReachesQueryResultTb (runs := runs) stubs p q (.fault .undefined),
    fun _ => ⟨fun ⟨out, h, e⟩ => ⟨out, (of _).mp h, e⟩,
      fun ⟨out, h, e⟩ => ⟨out, (of _).mpr h, e⟩⟩,
    fun safety => of fun runs => callSiteSafetyForTb (runs := runs)
      (ReachesWithQueriesTb (runs := runs) stubs p)
      (StepWithQueriesTb (runs := runs) stubs p) p { bodyMeta := [] } safety q⟩

/-- Without a machine that a claim chooses, no run is watched. Such a run enters
a body and ends without what a watched one does. -/
theorem canary_run_end_default (p : Program) (body : Body)
    (s final : StateTb) (frames : List FrameTb)
    (ret : Option (MirTy × Val × TbTagVal)) (out : TerminalOut) :
    tbPushBody body s frames = .step { s with frames := frames } ∧
      tbEndRun p s ret out final = .done (out, final) :=
  ⟨rfl, rfl⟩

/-- `MaybeUninit<ty>`, which is a union. -/
@[expose] def maybeUninit (size alignLog2 : Nat) (ty : MirTy) : MirTy :=
  .union_
    { id := 1, size := size, alignLog2 := alignLog2, fieldOffsets := [0, 0] }
    [.unit, .struct_
      { id := 2, size := size, alignLog2 := alignLog2, fieldOffsets := [0] }
      [ty]]

/-- No union has a reference in it. So a body needs a raw pointer or a
`transmute` to read a reference that it did not write, or to read a mutable one
twice (`bodyMayBreakRefsTb`). For `get_unchecked`, `assume_init`, and `zeroed`,
the other unsafe functions of the library that the model has, that is so too:
the first gives a part of the slice, the second needs such a union, and the last
gives no references. -/
theorem canary_run_end_unions :
    isSupportedTbLocalTy (maybeUninit 8 3 (.int .i64 false)) = true ∧
      isSupportedTbLocalTy (maybeUninit 8 3 (.ref .mut .bool)) = false ∧
      isMaybeUninitTyV2 (.int .i64 false)
        (maybeUninit 8 3 (.int .i64 false)) = true ∧
      isMaybeUninitTyV2 (.ref .mut .bool)
        (maybeUninit 8 3 (.ref .mut .bool)) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Whether a call of `op` can make a reference that the borrow checker has not
checked, if no operand is or has a raw pointer. All operations of the library
that the model has are listed by name, so that a new one needs an answer here.
Capture refuses every other function of the library that can do it. The test
`tests/rustc-capture/tests/ops/unchecked_references.rs` lists 17 ways. -/
def makesUnchecked : CoreCallOp → Bool
  | .sliceFromRawParts _ | .sliceFromRawPartsMut _ => true
  | .sliceIndexRange _ _ | .sliceIndexRangeFrom _ _ | .sliceIndexRangeTo _ _
  | .sliceLast _ | .sliceGet _ | .sliceGetRange _ | .sliceCopyFromSlice _
  | .sliceCopyWithin _ | .sliceSortByKey _ | .sliceAsChunksMut _ _
  | .sliceIsEmpty _ | .sliceSplitAt _ _ | .slice _ | .sliceAsPtr _
  | .sliceAsMutPtr _ | .numIsMultipleOf _ _ | .numNextMultipleOf _ _
  | .numDivCeil _ _ | .numMidpoint _ _ | .numCheckedAdd _ _ | .numCheckedMul _ _
  | .numCheckedSub _ _ | .numCheckedShl _ _ | .numSaturatingAdd _ _
  | .numSaturatingSub _ _ | .numSaturatingMul _ _ | .numWrappingShl _ _
  | .numWrappingShr _ _ | .numRotateLeft _ _ | .numRotateRight _ _
  | .numLeadingZeros _ _ | .numCountOnes _ _ | .numTrailingZeros _ _
  | .numCountZeros _ _ | .numSwapBytes _ _ | .numReverseBits _ _ | .numToLe _ _
  | .numFromLe _ _ | .numToBe _ _ | .numFromBe _ _ | .numNextPowerOfTwo _ _
  | .numIsPowerOfTwo _ | .numOverflowingAdd _ _ | .numOverflowingSub _ _
  | .numOverflowingMul _ _ | .nonZeroGet _ _ | .nonZeroNew _ _
  | .nonZeroNewUnchecked _ _ | .cmpMin _ _ | .cmpMax _ _ | .cmpClamp _ _
  | .memReplace _ | .memSwap _ | .manuallyDropNew _ | .manuallyDropIntoInner _
  | .manuallyDropDeref _ _ | .maybeUninitUninit _ | .maybeUninitNew _
  | .maybeUninitZeroed _ | .maybeUninitWrite _ | .maybeUninitAsPtr _
  | .maybeUninitAsMutPtr _ | .maybeUninitAssumeInit _
  | .maybeUninitAssumeInitRead _ | .maybeUninitAssumeInitRef _
  | .maybeUninitAssumeInitMut _ | .memSizeOf _ | .memZeroed _ | .memSizeOfVal _
  | .memAlignOfVal _ | .x86Detect _ _ | .ptrCast _ | .optionIsSome _
  | .optionIsNone _ | .optionTake _ | .optionUnwrap _ | .optionBorrow _ _
  | .optionExpect _ | .optionFallback _ | .tryBranchResult _ _
  | .tryBranchOption _ | .fromResidualResult _ _ | .fromResidualOption _
  | .defaultVal _ | .refIntPartialEq _ _ _ | .refIntOrdCmp _ _
  | .byteSliceCmp _ _ | .orderingTest _ | .orderingEq _ | .unitPartialEq _
  | .ptrAdd _ _ | .ptrOffset _ _ | .ptrSub _ _ | .ptrWrappingOffset _ _
  | .ptrWrappingAdd _ _ | .ptrWrappingSub _ _ | .ptrByteOffset _ _
  | .ptrByteAdd _ _ | .ptrByteSub _ _ | .ptrWrappingByteOffset _ _
  | .ptrWrappingByteAdd _ _ | .ptrWrappingByteSub _ _ | .ptrIsNull _ _
  | .ptrNull _ _ | .ptrSliceFromRawParts _ _ | .ptrIsAligned _ _
  | .ptrReadUnaligned _ _ | .ptrWriteUnaligned _ | .ptrCopyNonoverlapping _ _
  | .ptrCopyFromNonoverlapping _ | .ptrRead _ _ | .ptrWrite _ | .ptrCopy _ _
  | .ptrCopyFrom _ | .ptrSwap _ | .nonNullNewUnchecked _ | .iterator _
  | .intToLeBytes _ _ | .intFromLeBytes _ _ | .intToBeBytes _ _
  | .intFromBeBytes _ _ | .intToNeBytes _ _ | .intFromNeBytes _ _
  | .intFrom _ _ _ _ | .intTryFrom _ _ _ _ | .arrayEq _ _ | .sliceFirstChunk _ _
  | .sliceLastChunk _ _ | .sliceAsChunks _ _ | .arrayRefTryFromSlice _ _
  | .arrayTryFromSlice _ _ | .vecNew _ | .vecWithCapacity _ | .vec _
  | .vecAsPtr _ _
  | .structural _ | .boxNew _ | .btreeSet _ | .partialEqNe _ | .scalarClone _
  | .unsafeCellNew _ | .unsafeCellGet _ | .unsafeCellRawGet _
  | .unsafeCellGetMut _ | .unsafeCellIntoInner _ | .cellNew _ | .cellAsPtr _
  | .cellGet _ | .cellSet _ | .cellReplace _ | .cellGetMut _ | .cellIntoInner _
  | .simdSplat _ | .simdFromArray _ | .simdToArray _ | .x86MulEpu32 _
  | .x86Set1Epi32 _ | .x86SetEpi64 _ | .x86SrliEpi64 _ _ | .x86SlliEpi64 _ _
  | .x86ShuffleEpi32 _ _ | .x86 _ | .neonLd1 _ | .neonSt1 _ | .neonShrnU64 _
  | .neonExtU64 _ | .neonShrU64 _ | .neonShlU64 _ | .simdAdd _ | .simdSub _
  | .simdMul _ | .simdDiv _ | .simdRem _ | .simdShl _ | .simdShr _ | .simdAnd _
  | .simdOr _ | .simdXor _ | .simdEq _ | .simdNe _ | .simdLt _ | .simdLe _
  | .simdGt _ | .simdGe _ | .atomicNew _ | .atomicLoad _ | .atomicStore _
  | .atomicSwap _ | .atomicCompareExchange _ | .atomicCompareExchangeWeak _
  | .atomicFetchAdd _ | .atomicFetchSub _ | .atomicFetchAnd _ | .atomicFetchOr _
  | .atomicFetchXor _ | .atomicFetchMax _ | .atomicFetchMin _ | .atomicAsPtr _
  | .atomicGetMut _ | .atomicIntoInner _ | .resultIsOk _ _ | .resultIsErr _ _
  | .resultUnwrap _ _ | .sliceLen | .sliceGetUncheckedRangeTo
  | .sliceGetUncheckedRangeFrom | .sliceGetUncheckedRange
  | .sliceGetUncheckedIndex | .strAsBytes | .fmtWriteStr
  | .ptrAlignOffset _ _ | .neonDetect
  | .usizeUncheckedSub | .sliceIter | .sliceIntoIter | .sliceEnumerate
  | .sliceZip | .sliceChunksExact | .sliceNext | .rangeInclusiveNew | .rangeRev
  | .rangeIntoIter | .rangeNext | .cowAsBytes | .cowClone | .vecIntoIter
  | .vecIntoIterNext | .sliceTake | .sliceMap | .rangeLen | .rangeClone
  | .sliceWindows | .panicAbort | .vecLen | .vecPush | .vecResize
  | .vecExtendFromSlice | .vecIndex | .vecIndexMut | .vecDeref | .vecDerefMut
  | .vecReserve | .boxFromVec | .boxDeref | .boxDerefMut | .boxClone
  | .neonReinterpretU64U8 | .neonMovnU64 | .neonMullU32 | .neonMlalU32
  | .neonReinterpretU32U8 | .neonUzp1U32 | .neonUzp2U32 | .neonGetLowU32
  | .neonMlalHighU32 | .atomicFence | .atomicCompilerFence | .spinLoop
  | .borrowKey | .rangeFullBound | .rangeKeyBound _
  | .arrayAsSlice | .cowFromSlice | .cowFromVec | .cowIntoOwned | .boundAsRef
  | .vecIndexFull | .strToString | .stringAsStr | .sliceTakeWhile | .arcAsBytes
  | .arcCloneBytes | .boundMapBytes | .sliceToVecBytes | .vecCollectOwned
  | .vecIndexRange | .sliceAsRefBytes | .cowIdentity | .arcServiceRef
  | .iterChain | .rangeIsEmpty | .optionOrRange | .optionEqWordRef
  | .dequeExtend | .dequePushFront | .dequeReserve | .dequeLen | .vecExtendMove
  | .optionMapToVec | .vecIntoIterNextBack | .vecIntoIterRev | .optionVecAsDeref
  | .optionCloneVec | .sliceLastMut | .vecPop | .sliceToVecUsize
  | .resultMapSome | .boolThenSome | .vecPushPath
  | .vecIsEmpty | .vecClearWord | .vecTakeWord | .sliceFirstWord
  | .sliceReverseWord | .optionGtWordRef => false

/-- The end of a run takes into account every operation of the library that can
make an unchecked reference, and no other one (`bodyMayBreakRefsTb`). -/
theorem canary_run_end_operations (op : CoreCallOp) :
    bodyMayBreakRefsTb { function [] [] false with basicBlocks := [{
      statements := []
      terminator := .coreCall op [] ⟨0, []⟩ none .continue_ }] } =
        makesUnchecked op := by
  cases op <;> rfl

/-- Whether `ty` is a struct that begins with a reference or an opaque
handle and contains a store handle, as in a transaction or a table. That handle
is a closed owner. -/
private def HasStore (ty : MirTy) : Prop :=
  (tyHasHeapHandleTb ty = true ∧ tyHasBoxTb ty = true) ∧
    ∃ l field fields, ty = .struct_ l (field :: fields) ∧
      ((∃ m pt, field = .ref m pt) ∨ ∃ a, field = .opaqueHandle a)

private theorem closed_second {l : StructLayout} {ty : MirTy} {h : StructLayout}
    {rest : List MirTy} :
    tyHasBoxTb (.struct_ l (ty :: .ref .shared (.opaqueHandle h) :: rest)) =
      true := by
  change (isClosedOwnerTb _ || (tyReachesTb isClosedOwnerTb ty || true)) = true
  rw [Bool.or_true, Bool.or_true]

private theorem closed_first {l : StructLayout} {ty : MirTy}
    {rest : List MirTy} (h : tyHasBoxTb ty = true) :
    tyHasBoxTb (.struct_ l (ty :: rest)) = true := by
  change (isClosedOwnerTb _ || (tyHasBoxTb ty || _)) = true
  rw [h, Bool.true_or, Bool.or_true]

private theorem store_field {ty : MirTy} (h : isServiceFieldV2 ty = true) :
    ∃ l, ty = .ref .shared (.opaqueHandle l) := by
  induction ty using isServiceFieldV2.fun_cases with
  | case1 => exact ⟨_, rfl⟩
  | case2 t other => rw [isServiceFieldV2.eq_2 t other] at h; cases h

private theorem record_store {ty : MirTy} (h : isTxnRecord ty = true) :
    HasStore ty := by
  induction ty using isTxnRecord.fun_cases with
  | case1 l root store elem tracker rest =>
    unfold isTxnRecord at h
    cases store_field (bool_and_right (bool_and_left (bool_and_left
      (bool_and_left (bool_and_left h))))) with
    | intro l' e =>
      subst e
      exact ⟨⟨Bool.or_true (tyHasHeapHandleTb root), closed_second⟩, l, _, _,
        rfl, .inl ⟨_, _, rfl⟩⟩
  | case2 t other => rw [isTxnRecord.eq_4 t other] at h; cases h

private theorem factory_store {ty : MirTy} (h : isLeafFactory ty = true) :
    HasStore ty := by
  induction ty using isLeafFactory.fun_cases with
  | case1 =>
    cases store_field (bool_and_right (bool_and_left (bool_and_left h))) with
    | intro l e =>
      subst e
      exact ⟨⟨rfl, closed_first rfl⟩, _, _, _, rfl, .inl ⟨_, _, rfl⟩⟩
  | case2 t other => rw [isLeafFactory.eq_2 t other] at h; cases h

private theorem table_store {ty : MirTy} (h : isTableOwner ty = true) :
    HasStore ty := by
  induction ty using isTableOwner.fun_cases with
  | case1 => exact ⟨⟨rfl, closed_first rfl⟩, _, _, _, rfl, .inr ⟨_, rfl⟩⟩
  | case2 t other => rw [isTableOwner.eq_3 t other] at h; cases h

/-- Neither of the raw-pointer exceptions allows a receiver that begins with a
reference or an opaque handle. Arc copying needs a page record. Bound queries
need an owner or an inert value. -/
private theorem no_exception {ret field : MirTy} {m : Mutability}
    {l : StructLayout} {fs rest : List MirTy}
    (shape : (∃ m pt, field = .ref m pt) ∨ ∃ a, field = .opaqueHandle a) :
    tbArcCopyLocals (ret :: .ref m (.struct_ l (field :: fs)) :: rest) =
        false ∧
      tbBoundQueryTypes
        (ret :: .ref m (.struct_ l (field :: fs)) :: rest) = false := by
  have hfield : (tbBoundOwner field ||
      (!tyHasRawPtrTb field && !tyHasHeapHandleTb field &&
        !tyHasRefV2 field && !tyContainsUnsafeCellOrAtomic field)) =
        false := by
    cases shape with
    | inr opaqueHead =>
      exact match opaqueHead with
      | ⟨_, e⟩ => by subst e; rfl
    | inl refHead =>
      exact match refHead with
      | ⟨_, _, e⟩ => by
        subst e
        change (false || (_ && false && _)) = false
        rw [Bool.false_or, Bool.and_false, Bool.false_and]
  constructor
  · refine tbArcCopyLocals.fun_cases (fun ts =>
      ts = ret :: .ref m (.struct_ l (field :: fs)) :: rest →
        tbArcCopyLocals ts = false) ?_ ?_ ?_ _ rfl
    · intro _ _ _ _ _ _ _ _ _ _ eq
      cases eq
      cases shape with
      | inl h => exact match h with | ⟨_, _, e⟩ => by cases e
      | inr h => exact match h with | ⟨_, e⟩ => by cases e
    · exact fun _ _ _ _ _ _ _ _ h _ => tbArcCopyLocals.eq_2 _ _ _ _ _ _ _ _ h
    · exact fun _ h _ => tbArcCopyLocals.eq_3 _ h
  · refine tbBoundQueryTypes.fun_cases (fun ts =>
      ts = ret :: .ref m (.struct_ l (field :: fs)) :: rest →
        tbBoundQueryTypes ts = false) ?_ ?_ ?_ _ rfl
    · intro _ _ _ _ _ _ _ _ _ eq
      cases eq
      rw [tbBoundQueryTypes.eq_1]
      dsimp only
      rw [List.all_cons, hfield, Bool.false_and, Bool.and_false,
        Bool.false_and]
    · exact fun _ _ _ _ _ h _ => tbBoundQueryTypes.eq_2 _ _ _ _ _ h
    · exact fun _ h _ => tbBoundQueryTypes.eq_3 _ h

/-- A local contains a closed heap handle, and neither raw-pointer exception
applies. -/
private def StoreLocals (tys : List MirTy) : Prop :=
  (tys.any tyHasHeapHandleTb = true ∧ tys.any tyHasBoxTb = true) ∧
    tbArcCopyLocals tys = false ∧ tbBoundQueryTypes tys = false

private theorem receiver_store {ret ty : MirTy} {m : Mutability}
    {rest : List MirTy} (h : HasStore ty) :
    StoreLocals (ret :: .ref m ty :: rest) := by
  exact match h with
  | ⟨⟨hhandle, hbox⟩, _, _, _, e, shape⟩ => by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.any_cons, List.any_cons]
      change (_ || (tyHasHeapHandleTb ty || _)) = true
      rw [hhandle, Bool.true_or, Bool.or_true]
    · rw [List.any_cons, List.any_cons]
      change (_ || (tyHasBoxTb ty || _)) = true
      rw [hbox, Bool.true_or, Bool.or_true]
    · subst e
      exact no_exception shape

private theorem transaction_receiver {m : Mutability} {ty : MirTy}
    (h : isTxnRef (.ref m ty) = true) : HasStore ty := by
  cases (bool_or_eq_true_iff (isTxnRecord ty) (isTableOwner ty)).mp h with
  | inl h => exact record_store h
  | inr h => exact table_store h

private theorem transaction_store {ret first : MirTy} {rest : List MirTy}
    (h : isTxnRef first = true) : StoreLocals (ret :: first :: rest) := by
  cases first with
  | ref m ty => exact receiver_store (transaction_receiver h)
  | _ => cases h

private theorem edit_store {first : MirTy} (h : isEditReceiver first = true) :
    isTxnRef first = true := by
  induction first using isEditReceiver.fun_cases with
  | case1 => exact (bool_or_eq_true_iff _ _).mpr (.inl h)
  | case2 m t other => rw [isEditReceiver.eq_2 m t other] at h; cases h
  | case3 t other => rw [isEditReceiver.eq_3 t other] at h; cases h

/-- A callback takes the transaction loan by value inside its environment. -/
private theorem callback_store {ret first : MirTy} {rest : List MirTy}
    (h : isEditEnv first = true) : StoreLocals (ret :: first :: rest) := by
  induction first using isEditEnv.fun_cases with
  | case1 id t =>
    have loan := bool_and_right h
    induction t using isEditLoan.fun_cases with
    | case1 ty =>
      have handle := (transaction_receiver (m := .mut) (edit_store loan)).1
      refine ⟨⟨?_, ?_⟩,
        tbArcCopyLocals.eq_3 _ (fun _ _ _ _ _ _ _ _ e => nomatch e),
        tbBoundQueryTypes.eq_3 _ (fun _ _ _ _ _ e => nomatch e)⟩
      · rw [List.any_cons, List.any_cons]
        change (_ || ((tyHasHeapHandleTb ty || false) || _)) = true
        rw [handle.1, Bool.true_or, Bool.true_or, Bool.or_true]
      · rw [List.any_cons, List.any_cons,
          closed_first (ty := .ref .mut ty) handle.2, Bool.true_or,
          Bool.or_true]
    | case2 t other => rw [isEditLoan.eq_2 t other] at loan; cases loan
  | case2 t other => rw [isEditEnv.eq_2 t other] at h; cases h

private theorem check_or_run {check yes run : Bool} {P : Prop}
    (h : (if check then yes else run) = true)
    (hit : check = true → P) (next : run = true → P) : P := by
  cases check with
  | false => exact next h
  | true => exact hit rfl

/-- A status inspection takes a mutable cursor with a vector of path entries.
Both exceptions require a shared receiver. -/
private theorem inspection_store {ret cursor : MirTy} {rest : List MirTy}
    (h : isReadCursor cursor = true) :
    StoreLocals (ret :: .ref .mut cursor :: rest) := by
  induction cursor using isReadCursor.fun_cases with
  | case1 l root e i l₁ l₂ leaf a hint =>
    refine ⟨⟨?_, ?_⟩,
      tbArcCopyLocals.eq_3 _ (fun _ _ _ _ _ _ _ _ e => nomatch e),
      tbBoundQueryTypes.eq_3 _ (fun _ _ _ _ _ e => nomatch e)⟩
    · rw [List.any_cons, List.any_cons]
      change (_ || ((tyHasHeapHandleTb root || true) || _)) = true
      rw [Bool.or_true, Bool.true_or, Bool.or_true]
    · rw [List.any_cons, List.any_cons]
      change (_ || ((isClosedOwnerTb _ || (_ || (_ || (_ || (true || _))))) ||
        _)) = true
      rw [Bool.true_or, Bool.or_true, Bool.or_true, Bool.or_true, Bool.or_true,
        Bool.true_or, Bool.or_true]
  | case2 t other => rw [isReadCursor.eq_2 t other] at h; cases h

/-- Transaction constructors return a store. Readers and writers borrow it
through the first argument. -/
private theorem locals_store {buffer : MirTy → Bool} {count : Nat}
    {tys : List MirTy} (h : transactionLocalsWith buffer count tys = true) :
    StoreLocals tys := by
  cases tys with
  | nil => cases h
  | cons ret tys =>
    cases tys with
    | nil => cases h
    | cons first rest =>
      unfold transactionLocalsWith at h
      dsimp only at h
      refine check_or_run h ?_ ?_
      · intro inspection
        cases first with
        | ref m cursor =>
          cases m with
          | shared => cases inspection
          | «mut» =>
            cases rest with
            | nil => cases inspection
            | cons arg rest =>
              cases rest with
              | nil => cases inspection
              | cons x rest =>
                cases x with
                | unit =>
                  cases rest with
                  | nil => cases inspection
                  | cons y rest =>
                    cases y with
                    | bool =>
                      cases rest with
                      | nil => cases inspection
                      | cons z rest =>
                        cases z with
                        | ref m _ =>
                          cases m with
                          | shared =>
                            cases rest with
                            | nil =>
                              exact inspection_store (bool_and_left
                                (bool_and_left (bool_and_left
                                  (bool_and_left inspection))))
                            | cons => cases inspection
                          | _ => cases inspection
                        | _ => cases inspection
                    | _ => cases inspection
                | _ => cases inspection
        | _ => cases inspection
      intro h
      refine check_or_run h callback_store ?_
      intro h
      refine check_or_run h (fun edit => transaction_store (edit_store edit)) ?_
      intro h
      refine check_or_run h ?_ ?_
      · intro record
        exact match record_store record with
        | ⟨⟨hhandle, hbox⟩, _, _, _, e, _⟩ => by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [List.any_cons, hhandle, Bool.true_or]
          · rw [List.any_cons, hbox, Bool.true_or]
          · subst e
            exact ⟨rfl, rfl⟩
      intro h
      refine check_or_run h ?_ ?_
      · intro factory
        cases first with
        | ref m ty =>
          cases m with
          | shared => exact receiver_store (factory_store factory)
          | _ => cases factory
        | _ => cases factory
      intro h
      refine check_or_run h ?_ ?_
      · intro test
        have query := bool_and_left test
        cases first with
        | ref m ty =>
          cases m with
          | shared => exact receiver_store (record_store query)
          | _ => cases query
        | _ => cases query
      intro h
      exact transaction_store (bool_and_right (bool_and_left
        (bool_and_left (bool_and_left h))))

/-- A body with a transaction (`isTxnLocal`) has the handle of a store, which is
a closed owner (`isClosedOwnerTb`). So the model does not run it if it has a raw
pointer besides the one in the `Arc` of the transaction. Nor does it call a body
with a raw pointer from there, or this body from one that has a raw pointer.
That is why `bodyUsesRawPtrTb` need not count the pointer in that `Arc`. -/
theorem canary_run_end_transaction {buffer : MirTy → Bool} {body : Body}
    (h : transactionLocalsWith buffer body.argumentCount body.locals = true) :
    (body.locals.any tyHasHeapHandleTb = true ∧
        ∀ user, handlesClosedTb body user = true) ∧
      bodyMixesHeapHandleAndRawPtrTb body = bodyHasRawPtrLocalTb body ∧
      ∀ callee direct, tbArcViewConflict body callee direct = true := by
  have hlocals := locals_store h
  have hcopy : tbArcCopyResult body = false := by
    unfold tbArcCopyResult
    rw [hlocals.2.1, Bool.and_false, Bool.false_and]
  have hquery : tbBoundQuery body = false := by
    unfold tbBoundQuery
    rw [hlocals.2.2, Bool.and_false, Bool.false_and]
  have hclosed : ∀ user, handlesClosedTb body user = true := by
    intro user
    unfold handlesClosedTb
    rw [hlocals.1.2, Bool.true_or]
  refine ⟨⟨hlocals.1.1, hclosed⟩, ?_, fun callee direct => ?_⟩
  · unfold bodyMixesHeapHandleAndRawPtrTb
    rw [hlocals.1.1, hclosed body, hcopy, hquery, Bool.true_or, Bool.true_or,
      Bool.true_and, Bool.and_true]
    exact (Bool.and_true _).trans (Bool.and_true _)
  · unfold tbArcViewConflict
    rw [hlocals.1.1, hclosed callee, hcopy, hquery, Bool.or_false,
      Bool.and_false, Bool.false_and]
    rfl

mutual
  /-- A type has a byte `Arc` if it has a raw pointer, but none outside of
  one. -/
  private theorem arc_of_hidden : ∀ {ty : MirTy}, tyHasRawPtrTb ty = true →
      tyHasRawPtrOutsideArcTb ty = false → tyReachesTb byteArcSlotTb ty = true
    | .ref m t, h, ho => by
      change (byteArcSlotTb (.ref m t) || tyReachesTb byteArcSlotTb t) = true
      rw [arc_of_hidden (ty := t) h ho, Bool.or_true]
    | .struct_ l fs, h, ho => by
      change (byteArcSlotTb (.struct_ l fs) ||
        tyListReachesTb byteArcSlotTb fs) = true
      change (!byteArcSlotTb (.struct_ l fs) &&
        tyListHasRawPtrOutsideArcTb fs) = false at ho
      cases harc : byteArcSlotTb (.struct_ l fs) with
      | true => rfl
      | false =>
        rw [harc] at ho
        exact list_arc_of_hidden h ho
    | .adtEnum l vs, h, ho => by
      change (byteArcSlotTb (.adtEnum l vs) ||
        tyListReachesTb byteArcSlotTb vs) = true
      rw [list_arc_of_hidden h ho, Bool.or_true]
    | .rawPtr _ _, h, ho | .slice _, h, ho | .array _ _, h, ho
    | .option _, h, ho | .rangeTo _, h, ho | .rangeFrom _, h, ho
    | .range _, h, ho | .tuple _, h, ho | .union_ _ _, h, ho | .vec _, h, ho
    | .box _, h, ho | .recAdt _ _, h, ho | .unsafeCell _, h, ho
    | .atomic _, h, ho => nomatch h.symm.trans ho

  private theorem list_arc_of_hidden : ∀ {tys : List MirTy},
      tyListHasRawPtrTb tys = true → tyListHasRawPtrOutsideArcTb tys = false →
        tyListReachesTb byteArcSlotTb tys = true
    | ty :: tys, h, ho => by
      change (tyHasRawPtrTb ty || tyListHasRawPtrTb tys) = true at h
      change (tyHasRawPtrOutsideArcTb ty || tyListHasRawPtrOutsideArcTb tys) =
        false at ho
      change (tyReachesTb byteArcSlotTb ty ||
        tyListReachesTb byteArcSlotTb tys) = true
      cases hty : tyHasRawPtrOutsideArcTb ty with
      | true => rw [hty] at ho; cases ho
      | false =>
        rw [hty] at ho
        cases hraw : tyHasRawPtrTb ty with
        | true => rw [arc_of_hidden hraw hty, Bool.true_or]
        | false =>
          rw [hraw] at h
          rw [list_arc_of_hidden h ho, Bool.or_true]
end

private theorem arc_in_locals {body : Body} : ∀ {tys : List MirTy} {i : Nat},
    bodyHasRawPtrLocalLoopTb body i tys = true →
      tys.any tyHasRawPtrOutsideArcTb = false →
        tys.any (tyReachesTb byteArcSlotTb) = true
  | ty :: tys, i, h, ho => by
    change (tyHasRawPtrTb ty && !isTxnLocal ty &&
      !isFakePtrMetadataLocalV2 body i ||
        bodyHasRawPtrLocalLoopTb body (i + 1) tys) = true at h
    rw [List.any_cons] at ho
    rw [List.any_cons]
    cases hty : tyHasRawPtrOutsideArcTb ty with
    | true => rw [hty] at ho; cases ho
    | false =>
      rw [hty] at ho
      cases hraw : tyHasRawPtrTb ty with
      | true => rw [arc_of_hidden hraw hty, Bool.true_or]
      | false =>
        rw [hraw] at h
        rw [arc_in_locals h ho, Bool.or_true]

/-- If all raw pointers that a body has are in byte `Arc`s, it may not be next
to any `Vec` or `Box` (`handlesClosedTb`). So the rules for calls keep the two
apart, as they do for a `Box`. That is why the machine for threads, which
follows these rules too, need not look for such a body in
`framesMixHeapHandleAndRawPtrTb`. -/
theorem canary_run_end_arc_closes {user : Body}
    (h : bodyHasRawPtrLocalTb user = true)
    (huses : bodyUsesRawPtrTb user = false) (owner : Body) :
    handlesClosedTb owner user = true := by
  unfold bodyUsesRawPtrTb at huses
  rw [h] at huses
  unfold handlesClosedTb
  rw [arc_in_locals h huses, Bool.or_true]

/-- The state of a thread has no record of a run. So the machine for threads
checks no end of a thread, whichever machine does its steps. -/
theorem canary_run_end_threads [runs : RunWatch] (p : Program)
    (s : Trusted.Concurrency.ConcurrentStateTb)
    (th : Trusted.Concurrency.ConcThreadStateTb) (frames : List FrameTb)
    (ret : Option (MirTy × Val × TbTagVal)) (out : TerminalOut)
    (final : StateTb) :
    tbEndRun p { s.toStateTb th with frames := frames } ret out final =
      .done (out, final) := by
  cases runs with
  | mk watched => cases watched <;> cases out <;> rfl

/-- The permission `Cell`, which `tbTrackTag` gives a new tag, lets every access
through, whether it is through this tag or another one, and stays as it is. So
no access is refused because of such a tag. -/
theorem canary_run_end_track_permission (tag : Nat) (accessed : Bool)
    (sifa : MiriSifa) (kind : MiriAccessKind) (rel : MiriRelatedness) :
    ∃ sifa', miriPerformLocAccess tag ⟨.cell, accessed, sifa⟩ kind rel false =
      .ok ⟨.cell, accessed || !miriRelIsForeign rel, sifa'⟩ := by
  cases kind <;> cases rel <;> exact ⟨_, rfl⟩

private theorem weaken_nothing (path : List Nat) (seg : MiriSegment) :
    miriWeakenSegmentAncestors path .write seg = seg := by
  have h : ∀ entries : List MiriTagEntry, entries.map (fun e =>
      if miriNatListMem e.tag path then
        { e with loc := { e.loc with
            sifa := miriSifaEnsureNoStrongerThan e.loc.sifa .write } }
      else e) = entries := by
    intro entries
    induction entries with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, ih]
      cases e with
      | mk tag loc =>
        cases loc with
        | mk perm accessed sifa =>
          cases miriNatListMem tag path <;> cases sifa <;> rfl
  cases seg with
  | mk offset size entries =>
    unfold miriWeakenSegmentAncestors
    dsimp only
    rw [h]

/-- What `tbTrackTag` does to the borrow tree of live memory: it adds a new tag,
which comes from the root tag. No segment gets split, and no other tag changes
in any of them. So there always is a new tag. -/
theorem canary_run_end_track_tag {st : StateTb} {aid : AllocId} {root : Nat}
    {a : Allocation} {tree : MiriAllocTree} {node : MiriTopoNode}
    (hroot : st.allocRootTags.filter (fun x => Nat.beq x.2 root) =
      [(aid, root)])
    (hlive : miriIsAllocLiveIn aid st.mem.allocations = true)
    (hfind : miriFindAllocation aid st.mem.allocations = some a)
    (htree : miriFindAllocTree? aid st.tbState.allocTrees = some tree)
    (hnode : miriFindTopoNode? root tree.tree = some node)
    (hnew : miriFindTopoNode? st.nextTag tree.tree = none) :
    let unused : MiriTagEntry := ⟨st.nextTag, ⟨.cell, false, .write⟩⟩
    let new : MiriAllocTree :=
      ⟨aid, miriInsertChildTopo tree.tree root st.nextTag,
        tree.segments.map fun seg =>
          ⟨seg.offset, seg.size, seg.entries ++ [unused]⟩⟩
    tbTrackTag st root =
      ({ st with
          nextTag := st.nextTag + 1
          tbState := ⟨st.tbState.frames,
            miriReplaceAllocTree new st.tbState.allocTrees⟩
          run := { st.run with
            tracked := (aid, st.nextTag) :: st.run.tracked } },
        st.nextTag) := by
  intro unused new
  have hborrow : miriReborrowTagRanged st.mem st.tbState none aid st.nextTag
      root .shared false .default_ false { isFreeze := false } 0 0 =
        .ok (⟨st.tbState.frames,
          miriReplaceAllocTree new st.tbState.allocTrees⟩, st.nextTag) := by
    change (match miriReborrowPrepared st.mem st.tbState none aid st.nextTag
        root [] unused.loc 0 with
      | .ok st' => .ok (st', st.nextTag)
      | .err partialSt err => .err (partialSt, st.nextTag) err :
        MiriTbResult (MiriTbState × Nat)) = _
    unfold miriReborrowPrepared
    dsimp only [miriCheckFrameOpt, miriRegisterProtectorOpt]
    rw [hlive]
    dsimp only
    rw [hfind]
    dsimp only
    rw [htree]
    dsimp only
    rw [hnew]
    dsimp only
    rw [hnode]
    dsimp only [miriRunInsideParentAccesses]
    rw [htree]
    dsimp only
    have hsegs : (fun seg : MiriSegment =>
        (⟨(miriWeakenSegmentAncestors (miriAncestorPath tree.tree root) .write
            seg).offset,
          (miriWeakenSegmentAncestors (miriAncestorPath tree.tree root) .write
            seg).size,
          (miriWeakenSegmentAncestors (miriAncestorPath tree.tree root) .write
            seg).entries ++ [unused]⟩ : MiriSegment)) =
        fun seg => ⟨seg.offset, seg.size, seg.entries ++ [unused]⟩ := by
      funext seg
      rw [weaken_nothing]
    exact congrArg (fun f : MiriSegment → MiriSegment => (.ok
      (⟨st.tbState.frames, miriReplaceAllocTree
        ⟨aid, miriInsertChildTopo tree.tree root st.nextTag,
          tree.segments.map f⟩ st.tbState.allocTrees⟩, st.nextTag) :
        MiriTbResult (MiriTbState × Nat))) hsegs
  unfold tbTrackTag
  rw [hroot]
  dsimp only
  rw [hlive]
  unfold tbReborrowOnePtr
  dsimp only [tbExtractPtrTag?]
  change (let (st, new) :=
      match (match miriReborrowTagRanged st.mem st.tbState none aid
          st.nextTag root .shared false .default_ false { isFreeze := false } 0
          0 with
        | .err _ _ => .error .undefined
        | .ok (tb', actualTag) =>
          .ok ({ st with
            tbState := tb'
            nextTag := if Nat.beq actualTag st.nextTag then st.nextTag + 1
              else st.nextTag }, .ptrTag (some actualTag)) :
            Except FaultKind (StateTb × TbTagVal)) with
      | .ok (st, .ptrTag (some new)) => (st, new)
      | _ => (st, root)
    ({ st with run := { st.run with
        tracked := (aid, new) :: st.run.tracked } }, new) :
      StateTb × Nat) = _
  rw [hborrow]
  dsimp only
  rw [Anneal.InitLemmas.nat_beq_refl]
  rfl

/-- Each allocation of the caller that is live gets a witness (`tbWitness`).
Besides, only the borrow trees change. `tbReadOnlyKept` is false for a place
that it covers in an allocation without a witness. -/
theorem canary_run_end_witness {st : StateTb} {a a' : Allocation} {root : Nat}
    {tree : MiriAllocTree} {node : MiriTopoNode}
    (hroot : tbLookupRootTag a.allocId st.allocRootTags = some root)
    (hlive : miriIsAllocLiveIn a.allocId st.mem.allocations = true)
    (hfind : miriFindAllocation a.allocId st.mem.allocations = some a')
    (htree : miriFindAllocTree? a.allocId st.tbState.allocTrees = some tree)
    (hnode : miriFindTopoNode? root tree.tree = some node)
    (hnew : miriFindTopoNode? st.nextTag tree.tree = none) :
    ∃ trees, tbWitness st a = { st with
      nextTag := st.nextTag + 1, tbState := trees
      run := { st.run with
        witnesses := (a.allocId, st.nextTag) :: st.run.witnesses } } := by
  have hborrow : ∃ trees, miriReborrowTagRanged st.mem st.tbState none
      a.allocId st.nextTag root .shared false .default_ false
      { isFreeze := true } 0 0 = .ok (trees, st.nextTag) := by
    have hprepared : ∃ loc, miriReborrowTagRanged st.mem st.tbState none
        a.allocId st.nextTag root .shared false .default_ false
        { isFreeze := true } 0 0 =
          match miriReborrowPrepared st.mem st.tbState none a.allocId
              st.nextTag root [] loc 0 with
          | .ok trees => .ok (trees, st.nextTag)
          | .err trees err => .err (trees, st.nextTag) err := ⟨_, rfl⟩
    cases hprepared with
    | intro loc h =>
      rw [h]
      unfold miriReborrowPrepared
      dsimp only [miriCheckFrameOpt, miriRegisterProtectorOpt]
      rw [hlive]
      dsimp only
      rw [hfind]
      dsimp only
      rw [htree]
      dsimp only
      rw [hnew]
      dsimp only
      rw [hnode]
      dsimp only [miriRunInsideParentAccesses]
      rw [htree]
      exact ⟨_, rfl⟩
  cases hborrow with
  | intro trees h =>
    refine ⟨trees, ?_⟩
    unfold tbWitness tbReborrowOnePtr
    dsimp only [tbExtractPtrTag?]
    rw [hroot]
    dsimp only
    change (match (match miriReborrowTagRanged st.mem st.tbState none a.allocId
        st.nextTag root .shared false .default_ false { isFreeze := true } 0 0
        with
      | .err _ _ => .error .undefined
      | .ok (tb', actualTag) =>
        .ok ({ st with
          tbState := tb'
          nextTag := if Nat.beq actualTag st.nextTag then st.nextTag + 1
            else st.nextTag }, .ptrTag (some actualTag)) :
          Except FaultKind (StateTb × TbTagVal)) with
      | .ok (st, .ptrTag (some tag)) =>
        { st with run := { st.run with
            witnesses := (a.allocId, tag) :: st.run.witnesses } }
      | _ => st) = _
    rw [h]
    dsimp only
    rw [Anneal.InitLemmas.nat_beq_refl]
    rfl

/-- The root tag of an allocation counts as used for every byte from the start.
So `tbPointersKept` refuses a run in which the pointer of a `Vec` without a
buffer keeps it. -/
theorem canary_run_end_root_used {st : StateTb} {aid root size : Nat} :
    ∀ off, tbOnlyUsed { st with
      tbState := miriInitAllocTree st.tbState aid root (size + 1) } aid off 0
        root = false := by
  intro off
  let tree : MiriAllocTree :=
    ⟨aid, [⟨root, none, []⟩],
      [⟨0, size + 1, [⟨root, miriNewAccessed .unique .none⟩]⟩]⟩
  have hfind : miriFindAllocTree? aid
      (miriUpsertAllocTree tree st.tbState.allocTrees) = some tree :=
    Anneal.MirWp.ReadState.upsert_found tree _
  unfold tbOnlyUsed
  change (match miriFindAllocTree? aid
      (miriUpsertAllocTree tree st.tbState.allocTrees) with
    | some tree => _
    | none => false) = false
  rw [hfind]
  dsimp only [tree, List.all_cons, List.all_nil, miriFindTagEntry?, List.foldl]
  rw [Anneal.InitLemmas.nat_beq_refl]
  cases off with
  | zero => rfl
  | succ off => rfl

/-- A body with raw pointers can always break references. So a run that has
entered one is always checked (`tbEnterBody`). -/
theorem canary_run_end_raw_ptrs_break {body : Body}
    (h : bodyUsesRawPtrTb body = true) : bodyMayBreakRefsTb body = true := by
  unfold bodyMayBreakRefsTb
  rw [h]
  rfl

private theorem sized_owns_nothing : ∀ {ty : MirTy},
    tyHasHeapHandleV2 ty = true → isSizedNoRefV2Ty ty = false
  | .option t, h => by
    change (isSizedNoRefV2Ty t && isOptionPayloadSupportedV2 t) = false
    rw [sized_owns_nothing (ty := t) h, Bool.false_and]
  | .vec _, _ | .box _, _ | .array _ _, _ | .struct_ _ _, _ | .tuple _, _
  | .union_ _ _, _ | .adtEnum _ _, _ | .recAdt _ _, _ | .unsafeCell _, _
  | .opaqueBoxedError, _ | .opaqueHandle _, _ => rfl

mutual
  private theorem data_owns_nothing : ∀ {ty : MirTy},
      tyHasHeapHandleV2 ty = true → isTransmuteDataTyV2 ty = false
    | .array t _, h => data_owns_nothing (ty := t) h
    | .option t, h => sized_owns_nothing (ty := .option t) h
    | .struct_ l fs, h => by
      change isTransmuteDataTyListV2 fs = false
      change (isBytePairV2 (.struct_ l fs) || tyListHasHeapHandleV2 fs) = true
        at h
      cases hfs : tyListHasHeapHandleV2 fs with
      | true => exact list_owns_nothing hfs
      | false =>
        rw [hfs, Bool.or_false] at h
        cases ClassicalEm.prop_em (∃ id offsets, MirTy.struct_ l fs =
            .struct_ ⟨id, 32, 3, offsets⟩
              [.ref .shared (.slice (.int .i8 false)),
                .ref .shared (.slice (.int .i8 false))]) with
        | inl hx =>
          exact match hx with
          | ⟨_, _, e⟩ => by
            cases e
            rfl
        | inr hx =>
          rw [isBytePairV2.eq_2 _ fun id offsets e => hx ⟨id, offsets, e⟩] at h
          cases h
    | .union_ l fs, h => by
      change (isSupportedV2DataTy (.union_ l fs) &&
        isTransmuteDataTyListV2 fs) = false
      rw [list_owns_nothing (tys := fs) h, Bool.and_false]
    | .adtEnum _ vs, h => list_owns_nothing (tys := vs) h
    | .vec _, _ | .box _, _ | .tuple _, _ | .recAdt _ _, _ | .unsafeCell _, _
    | .opaqueBoxedError, _ | .opaqueHandle _, _ => rfl

  private theorem list_owns_nothing : ∀ {tys : List MirTy},
      tyListHasHeapHandleV2 tys = true → isTransmuteDataTyListV2 tys = false
    | ty :: tys, h => by
      change (isTransmuteDataTyV2 ty && isTransmuteDataTyListV2 tys) = false
      change (tyHasHeapHandleV2 ty || tyListHasHeapHandleV2 tys) = true at h
      cases hty : tyHasHeapHandleV2 ty with
      | true => rw [data_owns_nothing hty, Bool.false_and]
      | false =>
        rw [hty] at h
        rw [list_owns_nothing h, Bool.and_false]
end

/-- No `transmute` makes an owner of a heap buffer. So a run without raw
pointers cannot give a buffer to two owners like that. `tbHandlesUsable`, which
looks for such owners at the end of a run, only does so if the run used raw
pointers. -/
theorem canary_run_end_transmute_no_owner {mem : MemoryState}
    {source target : MirTy} {v : Val} (h : tyHasHeapHandleV2 target = true) :
    evalTransmuteV2 mem source v target = .error .unsupported := by
  have hshared : isSharedRefTransmutePairV2 source target = false :=
    isSharedRefTransmutePairV2.eq_5 source target fun _ _ _ e => by
      subst e
      cases h
  have hstruct : isCoerceSharedStructPairV2 source target = false := by
    cases ClassicalEm.prop_em (∃ l fs l' fs',
        source = .struct_ l fs ∧ target = .struct_ l' fs') with
    | inl hx =>
      exact match hx with
      | ⟨l, fs, l', fs', hs, ht⟩ => by
        subst hs
        subst ht
        unfold isCoerceSharedStructPairV2
        dsimp only
        rw [h, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_and,
          Bool.false_and, Bool.false_and, Bool.false_and, Bool.false_and]
    | inr hx =>
      exact isCoerceSharedStructPairV2.eq_2 source target
        fun l fs l' fs' hs ht => hx ⟨l, fs, l', fs', hs, ht⟩
  have hraw : isRawPtrTransmutePairV2 source target = false :=
    isRawPtrTransmutePairV2.eq_6 source target fun _ _ _ _ _ e => by
      subst e
      cases h
  have hbits : evalBitsTransmuteV2 source v target = .error .unsupported := by
    unfold evalBitsTransmuteV2 isBitsTransmutePairV2
    rw [data_owns_nothing h, Bool.and_false, hraw]
    cases transmuteMakesFnPtrV2 source target <;> rfl
  unfold evalTransmuteV2
  rw [hshared, hstruct, hbits]
  cases transmuteMakesBadStrV2 mem source v target <;> rfl

/-- The pointer of a `Box` without bytes can lead into other memory, like that
of a `Vec` without a buffer, but `tbPointersKept` does not look at it. No run
can use it: next to a `Box`, no function may have raw pointers, and no
`transmute` makes a reference to something else from one to a `Box`. -/
theorem canary_run_end_box_without_bytes :
    [MirTy.box .unit, .box (.slice byte)].all (fun ty =>
      let owner := function [.ref .shared ty] [] false
      handlesClosedTb owner owner &&
        [ty, .ref .shared byte, .ref .shared (.slice byte), byte].all (fun to =>
          !isSharedRefTransmutePairV2 (.ref .shared ty) (.ref .shared to))) =
      true :=
  rfl

/-- If no argument of a run leads to a pointer that keeps the root tag of its
allocation (`tbNeedsTracking`), or to a place that needs a witness
(`tyNeedsWitnessTb`), a watched run starts like one that is not watched. Only
the record differs. -/
theorem canary_run_end_track_nothing {p : Program} {progMeta : TbProgramMeta}
    {q : Query} {body : Body}
    (hbody : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hroots : tbNeedsTracking body
      (lookupBodyTbMeta p.entryDefId body.tbMeta progMeta.bodyMeta)
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hwitness : ((body.locals.drop 1).take body.argumentCount).any
      tyNeedsWitnessTb = false) :
    match initStateTbWith (runs := unwatchedRuns) p progMeta q with
    | .error k =>
      initStateTbWith (runs := watchedRuns) p progMeta q = .error k
    | .ok s => ∃ run, initStateTbWith (runs := watchedRuns) p progMeta q =
      .ok { s with run := run } := by
  have hite : ∀ {b : Bool} {k : FaultKind} {x y : Except FaultKind StateTb},
      (match y with
        | .error k => x = .error k
        | .ok s => ∃ run, x = .ok { s with run := run }) →
      match (if b then .error k else y : Except FaultKind StateTb) with
      | .error k' => (if b then .error k else x) = .error k'
      | .ok s => ∃ run, (if b then .error k else x) =
        .ok { s with run := run } := by
    intro b k x y h
    cases b with
    | true => rfl
    | false => exact h
  unfold initStateTbWith
  rw [hbody]
  dsimp only
  refine hite (hite (hite (hite (hite (hite (hite ?_))))))
  cases miriBeginFrame _ 1 with
  | err => rfl
  | ok tb =>
    dsimp only
    cases tbRetagParamsLoop _ _ _ _ _ _ _ _ with
    | error => rfl
    | ok r =>
      dsimp only
      rw [hroots, hwitness]
      unfold tbEnterBody
      cases bodyMayBreakRefsTb body <;> exact ⟨_, rfl⟩

/-- The reference that the run leaves points to a dead local. -/
theorem canary_run_end_dangling_reference (unwinds : Bool) :
    RefusedAtEnd (storeLocal unwinds) refCaller := by
  cases unwinds with
  | false =>
    exact refused (localState false) 5 rfl rfl
      ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩ rfl rfl
      ⟨⟨⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ rfl rfl rfl
  | true =>
    exact refused (localState true) 5 rfl rfl
      ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩ rfl rfl
      ⟨⟨⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ rfl rfl rfl

/-- The run leaves the byte 2 in a `bool`. -/
theorem canary_run_end_invalid_bool (unwinds : Bool) :
    RefusedAtEnd (storeTwo unwinds) boolCaller := by
  cases unwinds with
  | false =>
    exact refused (boolState false) 5 rfl rfl
      ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩ rfl rfl
      ⟨⟨⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ rfl rfl rfl
  | true =>
    exact refused (boolState true) 5 rfl rfl
      ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩ rfl rfl
      ⟨⟨⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ rfl rfl rfl

/-- The run writes to the byte next to the `bool` that it got. The caller can
have a mutable reference to that byte. If it has written through that before,
the write of the run is undefined behavior already. So it does not help if a
panic aborts the program. -/
theorem canary_run_end_write_beside (unwinds aborts : Bool) :
    RefusedAtEnd (storeBeside unwinds) pairCaller aborts := by
  cases unwinds with
  | false =>
    cases aborts <;> exact refused (besideState false) 3 rfl rfl
      ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩ rfl rfl
      ⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩ rfl rfl rfl
  | true =>
    cases aborts <;> exact refused (besideState true) 3 rfl rfl
      ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩ rfl rfl
      ⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩ rfl rfl rfl

/-- The same through a reference that is stored behind the argument. -/
theorem canary_run_end_write_beside_stored (unwinds aborts : Bool) :
    RefusedAtEnd (storeBehind unwinds) pairRefCaller aborts := by
  cases unwinds with
  | false =>
    cases aborts <;> exact refused (behindState false) 4 rfl rfl
      ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩ rfl rfl
      ⟨⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩ rfl rfl rfl
  | true =>
    cases aborts <;> exact refused (behindState true) 4 rfl rfl
      ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩ rfl rfl
      ⟨⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩ rfl rfl rfl

/-- The run writes to a place that the caller shares, through the `&u8` that is
stored behind the argument. A write through a `&u8` that is itself an argument
is undefined behavior for the machine. -/
theorem canary_run_end_write_shared (unwinds aborts : Bool) :
    RefusedAtEnd (storeShared unwinds) refCaller aborts := by
  cases unwinds with
  | false =>
    cases aborts <;> exact refused (sharedState false) 4 rfl rfl
      ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩ rfl rfl
      ⟨⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩ rfl rfl rfl
  | true =>
    cases aborts <;> exact refused (sharedState true) 4 rfl rfl
      ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩ rfl rfl
      ⟨⟨⟨⟨trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩ rfl rfl rfl

/-- Nor does it help if the run never ends after a write. No step of the
machine is a fault then, but the claims ask what the run has done
(`wellFormedRunsTb`). -/
theorem canary_run_end_write_beside_loop :
    let p := program storeBesideLoop
    MirProfileV3Tb.programAdmitted p = true ∧
      MirProfileV3Tb.bodyAdmitted p storeBesideLoop = true ∧
      MirProfileV3Tb.entryDom storeBesideLoop pairCaller ∧
      MirProfileV3Tb.diverges p pairCaller ∧
      ¬ MirProfileV3Tb.wellFormed p pairCaller ∧
      ¬ (MirProfileV3WithStubs []).wellFormed p pairCaller := by
  intro p
  have hbreaks : programMayBreakRefsTb p = watchedRuns.watched := rfl
  have hstep : ∀ n, evalStepTbWith (runs := watchedRuns) p { bodyMeta := [] } 0
      (loopState n) = .step (loopState (n + 1)) := fun n =>
    match n with
    | 0 | 1 | 2 | 3 => rfl
    | _ + 4 => rfl
  have hsteps : ∀ n, StepTbWith (runs := watchedRuns) p { bodyMeta := [] }
      (loopState n) (.step (loopState (n + 1))) := fun n =>
    TbChoice.step_of_eval (runs := watchedRuns) (hstep n)
  have hused : ¬ tbUsesKept p.vtables (loopState 4) = true := by
    rw [show tbUsesKept p.vtables (loopState 4) = false from rfl]
    exact fun h => nomatch h
  refine ⟨rfl, rfl, ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩, ?_, ?_, ?_⟩
  · exact (Claims.of_runs (runs := watchedRuns) hbreaks fun runs =>
      DivergesTbWith (runs := runs) p { bodyMeta := [] } pairCaller).mpr
        ⟨loopState 0, rfl, loopState, rfl, hsteps⟩
  · intro hwf
    exact hused (((Claims.of_well_formed (runs := watchedRuns) hbreaks
      (fun runs => WellFormedTbWith (runs := runs) p { bodyMeta := [] }
        pairCaller)
      fun runs => StepTbWith (runs := runs) p { bodyMeta := [] }).mp hwf).2 rfl
        loopState rfl hsteps 4)
  · intro hwf
    refine hused (((Claims.of_well_formed (runs := watchedRuns) hbreaks
      (fun runs => WellFormedWithQueriesTb (runs := runs) [] p pairCaller)
      fun runs => StepWithQueriesTb (runs := runs) [] p).mp hwf).2 rfl
        loopState rfl (fun n => ?_) 4)
    unfold StepWithQueriesTb
    rw [hstep n]
    exact hsteps n

/-- If `s` are the states of a run and no step from `s n` leads anywhere but to
`s (n + 1)`, there is no other run. -/
private theorem only_run {s trace : Nat → StateTb}
    {step : StateTb → StepResult StateTb TerminalOut → Prop}
    (honly : ∀ {n r}, step (s n) r → r = .step (s (n + 1)))
    (hstart : trace 0 = s 0)
    (hsteps : ∀ n, step (trace n) (.step (trace (n + 1)))) :
    ∀ n, trace n = s n
  | 0 => hstart
  | n + 1 => by
    have h := hsteps n
    rw [only_run (s := s) honly hstart hsteps n] at h
    exact StepResult.step.inj (honly h)

/-- A run that never ends can keep to the places of its arguments, and then the
claims hold. This shows how to prove what `wellFormed` asks of such a run
(`EndlessRunsKeptTb`): with an invariant of its states that implies
`tbUsesKept`. Here it says that they are those of `ownLoopState`. -/
theorem canary_run_end_write_own_loop :
    let p := program storeOwnLoop
    MirProfileV3Tb.programAdmitted p = true ∧
      MirProfileV3Tb.bodyAdmitted p storeOwnLoop = true ∧
      MirProfileV3Tb.entryDom storeOwnLoop boolCaller ∧
      (MirProfileV3Tb.diverges p boolCaller ∧
        MirProfileV3Tb.wellFormed p boolCaller) ∧
      (MirProfileV3WithStubs []).diverges p boolCaller ∧
        (MirProfileV3WithStubs []).wellFormed p boolCaller := by
  intro p
  have hbreaks : programMayBreakRefsTb p = watchedRuns.watched := rfl
  have hinit : initStateTbWith (runs := watchedRuns) p { bodyMeta := [] }
      boolCaller = .ok (ownLoopState 0) := rfl
  have hstep : ∀ n, evalStepTbWith (runs := watchedRuns) p { bodyMeta := [] } 0
      (ownLoopState n) = .step (ownLoopState (n + 1)) := fun n =>
    match n with
    | 0 | 1 | 2 => rfl
    | _ + 3 => rfl
  have hused : ∀ n, tbUsesKept p.vtables (ownLoopState n) = true := fun n =>
    match n with
    | 0 | 1 | 2 => rfl
    | _ + 3 => rfl
  have hsteps : ∀ n, StepTbWith (runs := watchedRuns) p { bodyMeta := [] }
      (ownLoopState n) (.step (ownLoopState (n + 1))) :=
    fun n => TbChoice.step_of_eval (runs := watchedRuns) (hstep n)
  have honly : ∀ {n r}, StepTbWith (runs := watchedRuns) p { bodyMeta := [] }
      (ownLoopState n) r → r = .step (ownLoopState (n + 1)) :=
    fun {n _} h => TbChoice.eq_of_step (runs := watchedRuns) (hstep n) h
  have hquery : ∀ n r, StepWithQueriesTb (runs := watchedRuns) [] p
      (ownLoopState n) r = StepTbWith (runs := watchedRuns) p { bodyMeta := [] }
        (ownLoopState n) r := by
    intro n r
    unfold StepWithQueriesTb
    rw [hstep n]
  have hfirst : ∀ {trace : Nat → StateTb},
      initStateTbWith (runs := watchedRuns) p { bodyMeta := [] } boolCaller =
        .ok (trace 0) → trace 0 = ownLoopState 0 :=
    fun h => (Except.ok.inj (hinit.symm.trans h)).symm
  refine ⟨rfl, rfl, ⟨⟨rfl, rfl, rfl, fun _ => rfl, rfl⟩, rfl⟩, ⟨?_, ?_⟩, ?_,
    ?_⟩
  · exact (Claims.of_runs (runs := watchedRuns) hbreaks fun runs =>
      DivergesTbWith (runs := runs) p { bodyMeta := [] } boolCaller).mpr
        ⟨ownLoopState 0, hinit, ownLoopState, rfl, hsteps⟩
  · have hreach : ∀ {s}, ReachesTbWith (runs := watchedRuns) p
        { bodyMeta := [] } (ownLoopState 0) s → ∃ n, s = ownLoopState n := by
      intro s h
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ h ih =>
        let ⟨n, hn⟩ := ih
        rw [hn] at h
        exact ⟨n + 1, StepResult.step.inj (honly h)⟩
    refine (Claims.of_well_formed (runs := watchedRuns) hbreaks
      (fun runs => WellFormedTbWith (runs := runs) p { bodyMeta := [] }
        boolCaller)
      fun runs => StepTbWith (runs := runs) p { bodyMeta := [] }).mpr
        ⟨⟨⟨ownLoopState 0, hinit, fun s _ => TbChoice.exists_valid p s⟩,
            fun k h => ?_⟩,
          fun _ trace hstart htrace n => ?_⟩
    · unfold ReachesResultTbWith at h
      rw [hinit] at h
      let ⟨_, hs, h⟩ := h
      let ⟨n, hn⟩ := hreach hs
      rw [hn] at h
      exact nomatch honly h
    · rw [only_run (s := ownLoopState) honly (hfirst hstart) htrace n]
      exact hused n
  · refine (Claims.of_runs (runs := watchedRuns) hbreaks fun runs =>
      DivergesWithQueriesTb (runs := runs) [] p boolCaller).mpr
        ⟨ownLoopState 0, hinit, ownLoopState, rfl, fun n => ?_⟩
    rw [hquery]
    exact hsteps n
  · have honly : ∀ {n r}, StepWithQueriesTb (runs := watchedRuns) [] p
        (ownLoopState n) r → r = .step (ownLoopState (n + 1)) := by
      intro n r h
      rw [hquery] at h
      exact honly h
    have hreach : ∀ {s}, ReachesWithQueriesTb (runs := watchedRuns) [] p
        (ownLoopState 0) s → ∃ n, s = ownLoopState n := by
      intro s h
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ h ih =>
        let ⟨n, hn⟩ := ih
        rw [hn] at h
        exact ⟨n + 1, StepResult.step.inj (honly h)⟩
    refine (Claims.of_well_formed (runs := watchedRuns) hbreaks
      (fun runs => WellFormedWithQueriesTb (runs := runs) [] p boolCaller)
      fun runs => StepWithQueriesTb (runs := runs) [] p).mpr
        ⟨⟨⟨ownLoopState 0, hinit, fun s h => ?_⟩, fun k h => ?_⟩,
          fun _ trace hstart htrace n => ?_⟩
    · let ⟨n, hn⟩ := hreach h
      refine ⟨.step (ownLoopState (n + 1)), ?_⟩
      rw [hn, hquery]
      exact hsteps n
    · unfold ReachesQueryResultTb at h
      rw [hinit] at h
      let ⟨_, hs, h⟩ := h
      let ⟨n, hn⟩ := hreach hs
      rw [hn] at h
      exact nomatch honly h
    · rw [only_run (s := ownLoopState) honly (hfirst hstart) htrace n]
      exact hused n

/-- The last step of a watched run of `p` from `s`, if it has at most `n` steps
before that. -/
@[expose] noncomputable def lastStep (p : Program) :
    Nat → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _ => none
  | n + 1, s =>
    match evalStepTbWith (runs := watchedRuns) p { bodyMeta := [] } 0 s with
    | .step s => lastStep p n s
    | last => some last

/-- A limit of the model. The contract of an unsafe function says which bytes it
may use through its raw pointers, and the machine does not know the contract. So
the end of a run accepts this write to the byte next to the `bool` that `p`
points to (`tbPointersKept`), also if the contract allows only the use of `*p`.
Then a caller that keeps the contract can have a mutable reference to the byte.
A safe function has no contract, so the same run of one is refused. -/
theorem canary_run_end_limit_contract :
    let last (isUnsafe : Bool) :=
      let p := program (storeBesideRaw isUnsafe)
      match initStateTbWith (runs := watchedRuns) p { bodyMeta := [] }
          pairCaller with
      | .error _ => none
      | .ok s => lastStep p 3 s
    (∃ out, last true = some (.done (.returned out))) ∧
      last false = some (.fault .unsupported) :=
  ⟨⟨_, rfl⟩, rfl⟩

/-- `String`, which has a layout id of its own (`isOwnedStringV2`). -/
@[expose] def string : MirTy :=
  .struct_
    { id := 8589934592, size := 24, alignLog2 := 3, fieldOffsets := [0] }
    [.vec byte]

/-- The rules for an owner in a `Cell` of the caller, next to raw pointers. A
function with a `Cell<Box<u8>>` or a `Cell<String>` may not call one with raw
pointers, because the end of a run does not check these owners
(`isClosedOwnerTb`). It checks a `Vec<u8>`, but the model does not know which of
them are in cells. So it refuses every run that used raw pointers if capture
marked its first function as one with such a `Vec` (`TbTypeMeta.cellVecs`). -/
theorem canary_run_end_owner_in_cell :
    let closed (owner : MirTy) :=
      handlesClosedTb (function [.ref .shared (.unsafeCell owner)] [] false)
        (function [.rawPtr .mut byte] [] false)
    closed (.box byte) = true ∧ closed string = true ∧
      closed (.vec byte) = false ∧
      ∀ (vtables : List VTableDesc) (st : StateTb),
        st.run.mayBreakRefs = true → st.run.rawPtrsUsed = true →
          st.run.tmeta.cellVecs = true → tbUsesKept vtables st = false := by
  refine ⟨rfl, rfl, rfl, fun vtables st hbreaks hraw hcells => ?_⟩
  unfold tbUsesKept
  rw [hbreaks, hraw, hcells]
  rfl

end Anneal.MiriTreeBorrows.RunEnd

end

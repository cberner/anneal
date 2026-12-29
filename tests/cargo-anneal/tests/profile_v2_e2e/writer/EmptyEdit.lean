-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditSteps
import CallerReplay
import ReturnShapeSpec
import RedbKernel
import Init.Data.List.Basic
import Init.RCases
import Init.NotationExtra

namespace EmptyEdit
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Update.Machine

variable {σ : Type}

-- The only service merges a release list. In the empty case redb
-- reads its length and never takes the lock. Check both arguments
-- against the captured signature and read the *current* queue.
private def lock : PtrVal := ⟨some 7, 16, .isize⟩
private def queue : PtrVal := ⟨some 9, 64, .isize⟩

private noncomputable def arguments (p : Program) (m : MemoryState)
    (f : FrameState) : Option MirTy :=
  match Trusted.MirSemantics.getElem? f.locals 15,
        Trusted.MirSemantics.getElem? f.locals 16,
        Trusted.MirSemantics.getElem? f.locals 20 with
  | some (.immediate (some .unit)),
    some (.immediate (some (.ptr ⟨some 7, 16, .isize⟩))),
    some (.immediate (some (.ptr ⟨some 9, 64, .isize⟩))) =>
    if f.defId != 10 && f.defId != 11 then none else
    match activeFrameBody p f, Trusted.MirSemantics.getElem? p.bodies 15 with
    | some caller, some callee =>
      match Trusted.MirSemantics.getElem? caller.locals 15,
            Trusted.MirSemantics.getElem? caller.locals 16,
            Trusted.MirSemantics.getElem? caller.locals 20,
            callee.argumentCount, callee.locals with
      | some .unit, some first, some second, 2,
        [.unit, .ref .shared ty, .ref .mut (.vec elem)] =>
        if !MirTy.beq first (.ref .shared ty) ||
           !MirTy.beq second (.ref .mut (.vec elem)) then none
        else
          match refValidInMem m .shared ty (.ptr lock), readVecFromRef m true elem queue with
          | .ok (), .ok v => if Nat.beq v.len.toNat 0 then some elem else none
          | _, _ => none
      | _, _, _, _, _ => none
    | _, _ => none
  | _, _, _ => none

private noncomputable def merged (f : FrameState) : FrameState :=
  let loc := ((f.locals.set 16 (.immediate none)).set 20 (.immediate none)).set 15
    (.immediate (some .unit))
  { f with blockIdx := 4, stmtIdx := 0, locals := loc }

noncomputable def resume (s : State) : Option State :=
  match s.frames with
  | [f] =>
    if (arguments WriteSeq.program s.mem f).isSome then
      some { s with frames := [merged f] }
    else none
  | _ => none

noncomputable def resumeTb (s : StateTb) : Option StateTb :=
  match s.frames with
  | [f] =>
    match arguments WriteMir.program s.mem f.frame, f.pending,
          Trusted.MirSemantics.getElem? f.localTags 15,
          Trusted.MirSemantics.getElem? f.localTags 16,
          Trusted.MirSemantics.getElem? f.localTags 20 with
    | some elem, none, some .none, some shared, some unique =>
      -- Require permission for the lock reference without acquiring
      -- it. Thread only the length read through the returned TB state.
      match tbAccessMem s lock.allocId (tbExtractPtrTag? shared) 16 32 .read,
            tbReadVector s elem queue unique vecLenOffsetV2 with
      | .ok _, .ok (t, _, _) =>
        let tags := ((f.localTags.set 16 .none).set 20 .none).set 15 .none
        let g := { f with frame := merged f.frame, localTags := tags }
        some { t with frames := [g] }
      | _, _ => none
    | _, _, _, _, _ => none
  | _ => none

-- Use the same strict external call checks as the receipt.
noncomputable def edge {σ : Type} (e : Engine σ) (x y : σ) (requested : Nat) :=
  EditCheck.edge e x y requested

theorem accepted {e : Engine σ} {x y : σ} {id : Nat}
    (h : edge e x y id = true) : Called e x y id :=
  Caller.called h

noncomputable def gate (e : Engine σ) (x y : σ) := edge e x y 15

abbrev Merge (σ : Type) := σ → Option σ

-- A deterministic service can resume only a real external call.
-- The empty and nonempty witnesses supply different interpreters.
abbrev Stub := Caller.Handler

noncomputable def serve (e : Engine σ) (f : Stub σ) : Service σ :=
  Caller.serve e f

noncomputable def mergeOnly (e : Engine σ) (f : Merge σ) : Stub σ :=
  fun x => do
    let y ← f x
    if gate e x y then some (15, y) else none

-- In addition to reaching a successful return, check every external
-- call in order. A repeated allocation or missing drop fails even if
-- the resulting bytes agree.
inductive Calls (e : Engine σ) (f : Stub σ) (out : Out) :
    List Nat → σ → Prop where
  | done {x} : e.tick x = .done (.returned out) → Calls e f out [] x
  | step {xs x y} : e.tick x = .step y → Calls e f out xs y → Calls e f out xs x
  | service {i xs x y} : Called e x y i → serve e f i x y → Calls e f out xs y →
    Calls e f out (i :: xs) x

variable {e : Engine σ} {f : Stub σ} {x : σ} {out : Out} {ids : List Nat}

theorem Calls.run (h : Calls e f out ids x) :
    Run e (serve e f) (.done (.returned out)) x := by
  induction h with
  | done last => exact .stop last
  | step tick _ ih => exact .more tick ih
  | service call ok _ ih => exact .leaf call ok ih

theorem Calls.agrees {v : Out} (h : Calls e f out ids x)
    (run : Run e (serve e f) (.done (.returned v)) x) : v = out := by
  induction h with
  | done tick =>
    cases run with
    | stop last => rw [tick] at last; cases last; rfl
    | more step => rw [tick] at step; cases step
    | leaf _ service => cases tick.symm.trans service.2
  | step tick _ ih =>
    cases run with
    | stop last => rw [tick] at last; cases last
    | more step next => rw [tick] at step; cases step; exact ih next
    | leaf _ service => cases tick.symm.trans service.2
  | service _ ok _ ih =>
    cases run with
    | stop last => cases last.symm.trans ok.2
    | more step => cases step.symm.trans ok.2
    | leaf _ service next =>
      cases Option.some.inj (ok.1.symm.trans service.1)
      exact ih next

noncomputable def execute (e : Engine σ) (f : Stub σ) : Nat → List Nat → σ → Option Out
  | 0, _, _ => none
  | n + 1, ids, x =>
    match e.tick x with
    | .done (.returned out) => if ids.isEmpty && Nat.beq (e.depth x) 1 then some out else none
    | .step y =>
      if decide (e.depth x ≤ e.depth y + 1) then execute e f n ids y else none
    | .fault .unsupported =>
      match ids, f x with
      | i :: tail, some (j, y) =>
        if Nat.beq i j && edge e x y i then execute e f n tail y else none
      | _, _ => none
    | _ => none

theorem inspect {n} (h : execute e f n ids x = some out) :
    Calls e f out ids x ∧ Caller.execute e f n x = some out ∧
    Caller.levels e f n x = true := by
  induction n generalizing ids x with
  | zero => cases h
  | succ _ ih =>
    rw [execute.eq_def] at h
    dsimp only at h
    split at h
    · rename_i last
      split at h
      · rename_i nil
        cases h
        obtain ⟨empty, depth⟩ := (Bool.and_eq_true _ _).mp nil
        rw [List.isEmpty_iff.mp empty]
        exact ⟨.done last, by rw [Caller.execute, last],
          by rw [Caller.levels, last]; exact depth⟩
      · cases h
    · rename_i step
      split at h
      · rename_i within
        obtain ⟨log, done, ok⟩ := ih h
        exact ⟨.step step log, by rw [Caller.execute, step]; exact done,
          by simp only [Caller.levels, step, within, Bool.true_and, ok]⟩
      · cases h
    · rename_i stuck
      split at h
      · rename_i next
        split at h
        · rename_i ok
          simp only [Bool.and_eq_true, Nat.beq_eq] at ok
          obtain ⟨rfl, good⟩ := ok
          obtain ⟨log, done, depth⟩ := ih h
          have yes := accepted good
          refine ⟨.service yes ⟨next, stuck⟩ log, ?_, ?_⟩
          · simp only [Caller.execute, stuck, next, Caller.accepts yes, ite_true, done]
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := yes
            simp only [Caller.levels, stuck, next, depth, Bool.and_true, decide_eq_true_eq]
            rw [eq]
            exact Nat.le_succ _
        · cases h
      · cases h
    · cases h

theorem executed {n} (h : execute e f n ids x = some out) : Calls e f out ids x :=
  (inspect h).1

noncomputable def record (e : Engine σ) (f : Stub σ) (q : Query) (ids : List Nat) :=
  match e.boot q with
  | .ok s => execute e f 3600 ids s
  | _ => none

theorem measured {q} (ok : (record e f q ids).isSome = true)
    (first : e.initial q x) (run : Run e (serve e f) (.done (.returned out)) x) :
    Caller.invoke e f q 3600 = some out ∧ Caller.heights e f q 3600 = true := by
  unfold record at ok
  rw [first] at ok
  obtain ⟨v, seen⟩ := Option.isSome_iff_exists.mp ok
  have trace := inspect (e := e) (f := f) (x := x) (ids := ids) (n := 3600) seen
  unfold Caller.invoke Caller.heights
  rw [first, trace.1.agrees run]
  exact trace.2

theorem recordedOut {q v} (ok : record e f q ids = some v)
    (first : e.initial q x) (run : Run e (serve e f) (.done (.returned out)) x) :
    Calls e f out ids x ∧ out = v := by
  unfold record at ok
  rw [first] at ok
  have trace : Calls e f v ids x := executed ok
  rw [trace.agrees run]
  exact ⟨trace, rfl⟩

theorem recorded {q} (ok : (record e f q ids).isSome = true)
    (first : e.initial q x) (run : Run e (serve e f) (.done (.returned out)) x) :
    Calls e f out ids x := by
  obtain ⟨_, seen⟩ := Option.isSome_iff_exists.mp ok
  exact (recordedOut seen first run).1

noncomputable def evaluate (e : Engine σ) (f : Merge σ) (q : Query) :=
  record e (mergeOnly e f) q [15]

noncomputable def service (e : Engine σ) (f : Merge σ) := serve e (mergeOnly e f)

theorem runs {e : Engine σ} {f : Merge σ} {q : Query} {out : Out}
    (h : evaluate e f q = some out) :
    ∃ s, e.initial q s ∧ Run e (service e f) (.done (.returned out)) s := by
  unfold evaluate record at h
  split at h
  · rename_i s initial
    exact ⟨s, initial, (executed h).run⟩
  · cases h

def ptr (i : Nat) : PtrVal := ⟨some i, 0, .isize⟩
noncomputable def encode (ty : MirTy) (v : Val) :=
  match encodeValV2 profileV2TargetEndian ty v with
  | .ok bs => bs
  | _ => []

def noneVal := Val.adtVal 0 (.tuple [])
def success := Val.adtVal 0 (.tuple [noneVal])

noncomputable def call (b : Body) (word : Bool) (root : Val := noneVal)
    (input : Nat := 1) : Query :=
  let count := encode (.int .isize false) (usizeScalarVal 1)
  let bytes := encode (.int .i64 false) (.scalar ⟨.i64, false, BitVec.ofNat 128 input⟩)
  let key := encode (.ref .shared (.slice (.int .i8 false))) (.slicePtr (ptr 10) 8)
  let arg := if word then Val.ptr (ptr 10) else Val.ptr (ptr 11)
  let release := Val.vec (danglingAligned 2) 0 0
  let table := Val.tuple [.bytes (List.replicate 24 (.init 8 none)),
    .bytes (List.replicate 8 (.init 6 none)), root, .tuple [.ptr (ptr 7)],
    release, .tuple [.ptr (ptr 8)], .unit, .unit]
  match Trusted.MirSemantics.getElem? b.locals 1 with
  | some (.ref _ ty) =>
    ⟨[.ptr (ptr 9), arg], ⟨[
      ⟨7, 3, .mut, count ++ count ++ List.replicate 32 (.init 3 none), true⟩,
      ⟨8, 3, .mut, count ++ count ++ List.replicate 48 (.init 1 none), true⟩,
      ⟨9, 4, .mut, encode ty table, true⟩,
      ⟨10, 3, .shared, bytes, true⟩,
      ⟨11, 3, .shared, key, true⟩]⟩⟩
  | _ => ⟨[], ⟨[]⟩⟩

-- Decode the arguments and header through the same interface used
-- by the receipt, including the second load for the byte-slice key.
def key (word : Bool) : Dispatch.Data :=
  if word then .word 1 else .bytes [1, 0, 0, 0, 0, 0, 0, 0]

def closed : Memory.Pages := ⟨fun _ _ => none, fun _ _ => none, fun _ _ => none⟩

def EmptyRun (e : Engine σ) (f : Merge σ) (q : Query) (word : Bool) : Prop :=
  Memory.inputs q word = some [key word] ∧
    Memory.root e.program e.program.entryDefId q q.callerMem = some none ∧
    ∃ s out, e.initial q s ∧ Run e (service e f) (.done (.returned out)) s ∧
      out.ret = success ∧ out.callerMem = q.callerMem ∧
      Memory.value closed (fun _ => none) out = some none ∧
      Memory.root e.program e.program.entryDefId q out.callerMem = some none

private theorem test {e : Engine σ} {f : Merge σ} {q : Query} {word : Bool}
    (arg : Memory.inputs q word = some [key word])
    (tree : Memory.root e.program e.program.entryDefId q q.callerMem = some none)
    (run : evaluate e f q = some ⟨success, q.callerMem⟩) :
    EmptyRun e f q word := by
  obtain ⟨s, first, steps⟩ := runs run
  exact ⟨arg, tree, s, _, first, steps, rfl, rfl, rfl, tree⟩

theorem wordRecord :
    evaluate (sequential 11) resume (call WriteSeq.body_11 true) =
      some ⟨success, (call WriteSeq.body_11 true).callerMem⟩ := by
  redb_kernel_refl

example : EmptyRun (sequential 11) resume (call WriteSeq.body_11 true) true := by
  exact test (by redb_kernel_refl) (by redb_kernel_refl) wordRecord

theorem sliceRecord :
    evaluate (sequential 10) resume (call WriteSeq.body_10 false) =
      some ⟨success, (call WriteSeq.body_10 false).callerMem⟩ := by
  redb_kernel_refl

example : EmptyRun (sequential 10) resume (call WriteSeq.body_10 false) false := by
  exact test (by redb_kernel_refl) (by redb_kernel_refl) sliceRecord

theorem wordTbRecord :
    evaluate (borrows 11) resumeTb (call WriteMir.body_11 true) =
      some ⟨success, (call WriteMir.body_11 true).callerMem⟩ := by
  redb_kernel_refl

example : EmptyRun (borrows 11) resumeTb (call WriteMir.body_11 true) true := by
  exact test (by redb_kernel_refl) (by redb_kernel_refl) wordTbRecord

theorem sliceTbRecord :
    evaluate (borrows 10) resumeTb (call WriteMir.body_10 false) =
      some ⟨success, (call WriteMir.body_10 false).callerMem⟩ := by
  redb_kernel_refl

example : EmptyRun (borrows 10) resumeTb (call WriteMir.body_10 false) false := by
  exact test (by redb_kernel_refl) (by redb_kernel_refl) sliceTbRecord

-- A displaced receiver and a present root test the relative field
-- offset and the width of the checksum and count.
private def number (w : IntWidth) (n : Nat) :=
  Val.scalar ⟨w, false, BitVec.ofNat 128 n⟩

private def present := Val.adtVal 1 (.tuple [.tuple [
  .tuple [number .i32 3, number .i32 4, number .i8 2],
  number .i128 (2 ^ 100 + 5), number .i64 (2 ^ 40 + 7)]])

private noncomputable def tableAt (root : Val) (b : Body) (word : Bool) : Query :=
  let q := call b word root
  let cm := q.callerMem.allocations.map fun x =>
    if Nat.beq x.allocId 9 then { x with bytes := List.replicate 16 .uninit ++ x.bytes }
    else x
  let v := encode (.int .isize false) (usizeScalarVal 42)
  let fat := encode (.ref .shared (.slice (.int .i8 false))) (.slicePtr (ptr 12) 2)
  let table := Val.ptr ⟨some 9, 16, .isize⟩
  let args := if word then [table, .ptr (ptr 10), .ptr (ptr 12)]
    else [table, .ptr (ptr 11), .ptr (ptr 13)]
  ⟨args, ⟨cm ++ [⟨12, 3, .shared, v, true⟩, ⟨13, 3, .shared, fat, true⟩]⟩⟩

private noncomputable def shifted := tableAt noneVal WriteSeq.body_7 true

-- Check the four loans against the same displaced receiver. Vary the
-- base offset, allocation identity and field order independently.
private noncomputable def checkLoans (root tracker queue : PtrVal) :=
  (Memory.receiver WriteSeq.program 7 shifted).any fun r =>
    r.loans (.ptr root) (.ptr ⟨some 9, 104, .isize⟩) (.ptr queue) (.ptr tracker)

private def atTable (off : UInt64) : PtrVal := ⟨some 9, off, .isize⟩

example : checkLoans (atTable 16) (atTable 144) (atTable 80) = true := by
  redb_kernel_refl
example : checkLoans (atTable 0) (atTable 144) (atTable 80) = false := by
  redb_kernel_refl
example : checkLoans (atTable 16) ⟨some 8, 144, .isize⟩ (atTable 80) = false := by
  redb_kernel_refl
example : checkLoans (atTable 16) (atTable 80) (atTable 144) = false := by
  redb_kernel_refl

example : Memory.root WriteSeq.program 7 shifted shifted.callerMem = some none := by
  redb_kernel_refl

example : Memory.root WriteSeq.program 7 shifted
    (tableAt present WriteSeq.body_7 true).callerMem =
    some (some ⟨⟨3, 4, 2⟩, BitVec.ofNat 128 (2 ^ 100 + 5), 2 ^ 40 + 7⟩) := by
  redb_kernel_refl

example : Memory.inputs shifted true = some [.word 1, .word 42] := by
  redb_kernel_refl

example : Memory.inputs (tableAt noneVal WriteMir.body_6 false) false =
    some [key false, .bytes [42, 0]] := by
  redb_kernel_refl

-- Hold each backing kind at a nonzero offset. The release must
-- agree with the backing, and the requested range must be in bounds.
private def page : Spec.Page := ⟨3, 4, 2⟩
private def images : Memory.Pages :=
  ⟨fun _ _ => some (page, [8, 5, 3]), fun _ _ => some (page, [6, 2, 4]),
    fun _ _ => some [6, 7, 4]⟩

private def heap : CallerMemory :=
  ⟨[⟨10, 0, .mut, [.init 4 none, .init 9 none, .init 1 none], true⟩]⟩

private def readAt (kind : Nat) (v drop : Val) (len : Nat) :=
  let g := Val.tuple [.adtVal kind (.tuple [v]), number .isize 1,
    number .isize len, drop, .unit]
  Out.mk (.adtVal 0 (.tuple [.adtVal 1 (.tuple [g])])) heap

private def release := Val.adtVal 1 (.tuple [number .isize 2, .optionVal none])
private def opaquePage (n : Nat) := Val.bytes (List.replicate n (.init 1 none))
private noncomputable def readOld (o : Out) :=
  Memory.value images (fun p => if Nat.beq p.index 4 then some [6, 2, 4] else none) o

example : readOld (readAt 0 (opaquePage 32) noneVal 1) = some (some [5]) := by
  redb_kernel_refl
example : readOld (readAt 1 (opaquePage 48) release 1) = some (some [2]) := by
  redb_kernel_refl
example : readOld (readAt 2 (.vec (ptr 10) 3 3) noneVal 1) = some (some [9]) := by
  redb_kernel_refl
example : readOld (readAt 3 (opaquePage 16) noneVal 1) = some (some [7]) := by
  redb_kernel_refl

example : readOld (readAt 1 (opaquePage 48) noneVal 1) = none := by
  redb_kernel_refl
example : readOld (readAt 2 (.vec (ptr 10) 3 3) noneVal 3) = none := by
  redb_kernel_refl
example : readOld (readAt 3 (opaquePage 16) release 1) = none := by
  redb_kernel_refl

-- Equal old bytes do not identify a deletion. Hold the backing and
-- value range fixed while changing only the row or fixed key width.
private def fixedRelease (i : Nat) :=
  Val.adtVal 1 (.tuple [number .isize i,
    .optionVal (some (number .isize 8))])

private def pendingAt (drop : Val) := readAt 1 (opaquePage 48) drop 1

example : readOld (pendingAt (fixedRelease 1)) = some (some [2]) := by
  redb_kernel_refl

example : readOld (pendingAt (fixedRelease 2)) = some (some [2]) := by
  redb_kernel_refl

example : Memory.owed images (pendingAt (fixedRelease 1)) =
    some (some ⟨page, 1, some 8⟩) := by
  redb_kernel_refl

example : Memory.owed images (pendingAt (fixedRelease 2)) =
    some (some ⟨page, 2, some 8⟩) := by
  redb_kernel_refl

example : Memory.owed images (pendingAt release) =
    some (some ⟨page, 2, none⟩) := by
  redb_kernel_refl

example : Memory.owed images (pendingAt noneVal) = none := by
  redb_kernel_refl

example : Memory.owed images (readAt 0 (opaquePage 32) release 1) = none := by
  redb_kernel_refl

example : Memory.owed images (readAt 3 (opaquePage 16) noneVal 1) =
    some none := by
  redb_kernel_refl

-- The two rows have identical values and consecutive slots.
private def writable (bs : Spec.Bytes) : Memory.Pages :=
  { images with writable := fun _ _ => some (page, bs) }
-- Change only the resolver bytes. Equal values at the selected span
-- do not excuse stale bytes elsewhere on the pending page.
private def borrowed := pendingAt (fixedRelease 1)
private noncomputable def current (bs : Spec.Bytes) :=
  Memory.agrees (writable bs) (fun _ => some [6, 2, 4]) borrowed

example : current [6, 2, 4] = true := by redb_kernel_refl
example : current [6, 2, 5] = false := by redb_kernel_refl
example : current [6, 9, 4] = false := by redb_kernel_refl
example : current [6] = false := by redb_kernel_refl
example : Memory.live (writable [6, 9, 4]) borrowed = some (some [9]) := by
  redb_kernel_refl
example : Memory.live (writable [6]) borrowed = none := by redb_kernel_refl

private def entries : Spec.Bytes := [1, 0, 2, 0, 7, 8, 2, 2]
private def twoRows := writable entries
private def changed (p : Spec.Page) : Memory.Pages :=
  { twoRows with writable := fun _ _ => some (p, entries) }
private def written : List PageLog.Request :=
  [⟨page, .buildLeaf [] [([7], [2]), ([8], [2])]⟩]
private def sized (n : Nat) : Spec.Config := ⟨8, some 1, some n, fun _ _ => False⟩

-- Hold the heap fixed. Vary the old slot, new bytes, handle and
-- extent independently. Neither old nor new is supplied by a local
-- register decoder.
private def livePair (lo span : Nat) :=
  let g := Val.tuple [.adtVal 2 (.tuple [.vec (ptr 10) 3 3]),
    number .isize lo, number .isize 1, noneVal, .unit]
  let handle := Val.tuple [opaquePage span, number .isize 7, number .isize 1, .unit]
  Val.adtVal 0 (.tuple [.tuple [.adtVal 1 (.tuple [g]), handle]])

private def reported :=
  let v := Memory.Loan.mk (.owned [4, 9, 1]) 1 1 TreeFlow.absent
  TreeFlow.success (.fields [TreeFlow.present v.data, TreeFlow.guard 0])

private noncomputable def checkAt (a : Memory.Pages) :=
  Memory.pairValue a heap (sized 1) written ([8], [2])
private noncomputable def checkedPair := checkAt twoRows

example : checkedPair (livePair 1 48) = some reported := by redb_kernel_refl
example : EditCheck.matchesData (checkedPair (livePair 0 48)) reported = false := by
  redb_kernel_refl
example : checkedPair (livePair 1 47) = none := by redb_kernel_refl
-- Keep the row, span and entire image fixed. Every component of the
-- page identity must match the issued write.
example : checkAt (changed ⟨4, 4, 2⟩) (livePair 1 48) = none := by redb_kernel_refl
example : checkAt (changed ⟨3, 5, 2⟩) (livePair 1 48) = none := by redb_kernel_refl
example : checkAt (changed ⟨3, 4, 1⟩) (livePair 1 48) = none := by redb_kernel_refl
example : Memory.destination (written ++ written) ([8], [2]) = none := by
  redb_kernel_refl
example : checkAt closed (livePair 1 48) = none := by
  redb_kernel_refl
example : Memory.pairValue twoRows heap (sized 1)
    [⟨page, .buildLeaf [] [([8], [4])]⟩] ([8], [4]) (livePair 1 48) = none := by
  redb_kernel_refl

private def span (start n : Nat) :=
  Val.tuple [opaquePage 48, number .isize start, number .isize n, .unit]

private def zero := writable [1, 0, 1, 0, 7]

private noncomputable def emptyValue :=
  Memory.exclusive zero heap (sized 0) [⟨page, .buildLeaf [] [([7], [])]⟩] ([7], [])

example : emptyValue (span 5 0) = true := by
  redb_kernel_refl
example : emptyValue (span 6 0) = false := by
  redb_kernel_refl

private noncomputable def second :=
  Memory.exclusive twoRows heap (sized 1) written ([8], [2])
example : second (span 7 1) = true := by redb_kernel_refl
example : second (span 6 1) = false := by redb_kernel_refl
example : second (span 7 2) = false := by redb_kernel_refl
example : second (span 6 2) = false := by redb_kernel_refl
example : second (span 8 1) = false := by redb_kernel_refl

-- A partial branch keeps the checksums and a separate key
-- allocation. A failed child read must not shorten the reply.
private def originalPage :=
  Val.tuple [number .i32 3, number .i32 4, number .i8 2]

private def detached (n : UInt64) :=
  Val.adtVal 3 (.tuple [.vec (ptr 14) 2 n, .vec (ptr 15) 1 1])

private noncomputable def partialMemory (last : Nat) : CallerMemory :=
  let pair := (Memory.Removal.pairType WriteSeq.program true).getD .unit
  let xs := [5, last].flatMap fun x =>
    encode pair (.tuple [originalPage, number .i128 x])
  let ks := encode (.vec (.int .i8 false)) (.vec (ptr 16) 3 3)
  ⟨[⟨14, 4, .mut, xs, true⟩, ⟨15, 3, .mut, ks, true⟩,
    ⟨16, 0, .mut, [.init 8 none, .init 4 none, .init 6 none], true⟩]⟩

private def children (s : Nat) :=
  TreeFlow.pendingBranch [.fields [TreeFlow.num page, .word 5],
    .fields [TreeFlow.num page, .word s]] [.bytes [8, 4, 6]]

private noncomputable def partialRead (m : CallerMemory) :=
  Memory.Removal.result WriteSeq.program true images m

example : partialRead (partialMemory (2 ^ 100)) (detached 2) =
    some (children (2 ^ 100)) := by redb_kernel_refl
example : Memory.Removal.result WriteMir.program false images (partialMemory 3)
    (detached 2) = some (children 3) := by redb_kernel_refl
example : EditCheck.matchesData (partialRead (partialMemory 1) (detached 2))
    (children 2) = false := by redb_kernel_refl
example : partialRead (partialMemory 3) (detached 3) = none := by redb_kernel_refl
example : partialRead heap (detached 2) = none := by redb_kernel_refl

private def dropped (i : Val) :=
  Val.adtVal 2 (.tuple [opaquePage 16, i])

private noncomputable def omitOne := dropped (.adtVal 0 (.tuple [usizeScalarVal 1]))
example : partialRead heap omitOne =
    some (TreeFlow.pendingLeaf [6, 7, 4] (TreeFlow.one 1)) := by redb_kernel_refl
example : Memory.Removal.result WriteSeq.program false closed heap omitOne = none := by
  redb_kernel_refl

private noncomputable def offsets : CallerMemory :=
  let ty := MirTy.int .isize false
  ⟨[⟨14, 3, .mut, [1, 5].flatMap (fun i => encode ty (usizeScalarVal i)), true⟩]⟩

example : partialRead offsets (dropped (.adtVal 1 (.tuple [.vec (ptr 14) 2 2]))) =
    some (TreeFlow.pendingLeaf [6, 7, 4] (TreeFlow.many [1, 5])) := by
  redb_kernel_refl
example : partialRead heap (.adtVal 4 (.tuple [originalPage, number .i128 47])) =
    some (TreeFlow.collapse page 47) := by redb_kernel_refl
example : partialRead heap (.adtVal 4 (.tuple [originalPage, number .i64 47])) =
    none := by redb_kernel_refl

end EmptyEdit

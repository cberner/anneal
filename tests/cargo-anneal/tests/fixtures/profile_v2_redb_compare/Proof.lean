-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import Trusted.Concurrency
import Captured
import Anneal.Redb.KeyOrder
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Anneal.InitLemmas Anneal.MirWp Anneal.Redb.KeyOrder

-- Concurrent shadow memory starts without writes or atomic accesses.
-- Non-atomic reads preserve this invariant even on overlapping slices.
def All {α : Type} (p : α → Prop) : List α → Prop
  | [] => True
  | x :: xs => p x ∧ All p xs

theorem all_filter {α : Type} {p : α → Prop} {xs : List α} (h : All p xs)
    (f : α → Bool) : All p (xs.filter f) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    let ⟨hx, tail⟩ := h
    rw [List.filter]
    cases f x
    · exact ih tail
    · exact ⟨hx, ih tail⟩

theorem all_find {α : Type} {p : α → Prop} {xs : List α} (h : All p xs)
    {f : α → Bool} {x : α} (e : xs.find? f = some x) : p x := by
  induction xs with
  | nil => cases e
  | cons y ys ih =>
    let ⟨hy, tail⟩ := h
    rw [List.find?] at e
    cases g : f y with
    | true => rw [g] at e; cases e; exact hy
    | false => rw [g] at e; exact ih tail e

def clean (c : MemoryCellClocks) : Prop :=
  c.naWrite = (0, 0) ∧ c.atomicOps = none

def quiet (ex : AllocConcExtra) : Prop :=
  clean ex.initCell ∧ All (fun v : Nat × MemoryCellClocks => clean v.2) ex.cellClocks

theorem clean_get {ex : AllocConcExtra} (h : quiet ex) (i : Nat) :
    clean (getCellClock ex i) := by
  unfold getCellClock
  cases e : ex.cellClocks.find? (fun s => Nat.beq s.1 i) with
  | none => exact h.1
  | some pair => exact all_find h.2 e

theorem clean_set {ex : AllocConcExtra} (h : quiet ex) (i : Nat)
    {c : MemoryCellClocks} (hc : clean c) : quiet (setCellClock ex i c) :=
  ⟨h.1, hc, all_filter h.2 _⟩

theorem quiet_range {ex : AllocConcExtra} (h : quiet ex) (hb : HbClock)
    (off n : Nat) : ∃ ex', applyNaReadRange 0 hb off n ex = .ok ex' ∧ quiet ex' := by
  induction n generalizing off ex with
  | zero => exact ⟨ex, rfl, h⟩
  | succ n ih =>
    let c := getCellClock ex off
    let next := { c with naRead := hbSet c.naRead 0 (hbGet hb 0) }
    have hc := clean_get h off
    have hn : clean next := hc
    let ⟨ex', run, rest⟩ := ih (clean_set h off hn) (off + 1)
    refine ⟨ex', ?_, rest⟩
    unfold applyNaReadRange
    rw [natLoop]
    dsimp only
    have write : hbPairLe (getCellClock ex off).naWrite hb = true := by
      rw [hc.1]
      exact Nat.ble_eq_true_of_le (Nat.zero_le _)
    rw [write, hc.2]
    dsimp only [next, c] at run
    rw [hc.2] at run
    exact run

theorem quiet_get {es : List AllocConcExtra} (h : All quiet es) (aid : AllocId) :
    quiet (getExtra es aid) := by
  unfold getExtra
  cases e : es.find? (fun s => Nat.beq s.allocId aid) with
  | none => exact ⟨⟨rfl, rfl⟩, True.intro⟩
  | some a => exact all_find h e

theorem quiet_sync {es : List AllocConcExtra} (h : All quiet es) (m : MemoryState) :
    All quiet (syncExtrasWithMem m es) := by
  unfold syncExtrasWithMem
  induction m.allocations with
  | nil => exact True.intro
  | cons a _ ih => exact ⟨quiet_get h a.allocId, ih⟩

def reads := All (fun a : MemAccess => a.kind = .read)

theorem quiet_reads {es : List AllocConcExtra} (h : All quiet es) (hb : HbClock)
    {as : List MemAccess} (hr : reads as) :
    ∃ es', applyMemAccesses 0 hb as es = .ok es' ∧ All quiet es' := by
  induction as generalizing es with
  | nil => exact ⟨es, rfl, h⟩
  | cons a as ih =>
    let ⟨read, tail⟩ := hr
    let ⟨x, hx, hq⟩ := quiet_range (quiet_get h a.allocId) hb a.offset a.size
    let ⟨ys, run, rest⟩ := ih (es := setExtra es x) ⟨hq, all_filter h _⟩ tail
    refine ⟨ys, ?_, rest⟩
    rw [applyMemAccesses]
    rw [read]
    dsimp only
    rw [hx]
    exact run

open Captured

-- With a single thread, every enabled ordinary step is forced. Stuck
-- active threads are still faults and must be ruled out explicitly.
theorem scheduled {s t : ConcurrentState} {th : ConcThreadState}
    (one : s.threads = [th])
    (run : tryConcStepV2 program s ⟨0, .stepNormal⟩ = some (.step t))
    (noAtomic : ∀ i a b f, tryConcStepV2 program s ⟨0, .atomicSelect i a b f⟩ = none)
    (r : StepResult ConcurrentState TerminalOut) :
    ConcStepV2 program s r ↔ r = .step t := by
  constructor
  · intro h
    let ⟨⟨tid, act⟩, valid, value⟩ := h
    cases tid with
    | zero =>
      cases act with
      | stepNormal =>
        unfold evalConcChoiceCore at value
        rw [run] at value
        exact value.symm
      | atomicSelect i a b f =>
        cases valid with
        | inl e => rw [noAtomic] at e; cases e
        | inr bad => let ⟨_, _, _, _, dead⟩ := bad; cases dead
    | succ n =>
      have none : listGet? s.threads (n+1) = Option.none := by rw [one]; rfl
      cases valid with
      | inl e =>
        unfold tryConcStepV2 at e
        dsimp only at e
        rw [none] at e
        cases e
      | inr bad =>
        let ⟨_, eq, _⟩ := bad
        change listGet? s.threads (n+1) = _ at eq
        rw [none] at eq
        cases eq
  · intro e
    subst r
    refine ⟨⟨0, .stepNormal⟩, Or.inl ?_, ?_⟩
    · rw [run]; rfl
    · unfold evalConcChoiceCore
      rw [run]

theorem finished {s : ConcurrentState} {th : ConcThreadState} {o : TerminalOut}
    (one : s.threads = [th]) (stop : th.status = .finished o) :
    Spec.Finishes program s o := by
  have noStep : ∀ r, ¬ ConcStepV2 program s r := by
    intro r h
    let ⟨⟨tid, act⟩, valid, _⟩ := h
    cases valid with
    | inl e =>
      unfold tryConcStepV2 at e
      rw [one] at e
      cases tid with
      | zero =>
        dsimp only [listGet?] at e
        rw [stop] at e
        cases e
      | succ _ => cases e
    | inr bad =>
      let ⟨x, hx, active, _⟩ := bad
      rw [one] at hx
      cases tid with
      | zero => change some th = some x at hx; cases hx; rw [stop] at active; cases active
      | succ _ => cases hx
  have reached : ∀ t, ConcReachesV2 program s t → t = s := by
    intro t h
    induction h with
    | refl => rfl
    | tail _ step ih => rw [ih] at step; exact False.elim (noStep _ step)
  refine ⟨?_, ⟨s, .refl s, ?_⟩, ?_⟩
  · intro t h
    rw [reached t h]
    exact fun k => noStep (.fault k)
  · unfold ConcAllFinished
    rw [one]
    dsimp only [List.map]
    rw [stop]
  · intro t outs h all
    rw [reached t h] at all
    unfold ConcAllFinished at all
    rw [one] at all
    dsimp only [List.map] at all
    rw [stop] at all
    change [some o] = outs.map some at all
    cases outs with
    | nil => cases all
    | cons a rest =>
      cases rest with
      | nil => injection all with first; injection first; subst a; rfl
      | cons _ _ => cases all

theorem earlier {s t : ConcurrentState} {th : ConcThreadState} {o : TerminalOut}
    (one : s.threads = [th]) (live : th.status = .active)
    (step : ∀ r, ConcStepV2 program s r ↔ r = .step t)
    (later : Spec.Finishes program t o) :
    Spec.Finishes program s o := by
  have casesReach : ∀ u, ConcReachesV2 program s u → u = s ∨ ConcReachesV2 program t u := by
    intro u h
    induction h with
    | refl => exact Or.inl rfl
    | tail prev next ih =>
      apply Or.inr
      cases ih with
      | inl e =>
        rw [e] at next
        have eq := (step _).mp next
        cases eq
        exact .refl _
      | inr reach => exact .tail reach next
  let ⟨safe, ⟨u, path, done⟩, only⟩ := later
  refine ⟨?_, ⟨u, ?_, done⟩, ?_⟩
  · intro v reach k bad
    cases casesReach v reach with
    | inl e => rw [e] at bad; cases (step _).mp bad
    | inr h => exact safe v h k bad
  · clear done
    induction path with
    | refl => exact .tail (.refl s) ((step _).mpr rfl)
    | tail _ e ih => exact .tail ih e
  · intro v outs reach all
    cases casesReach v reach with
    | inl e =>
      rw [e] at all
      unfold ConcAllFinished at all
      rw [one] at all
      dsimp only [List.map] at all
      rw [live] at all
      cases outs <;> cases all
    | inr h => exact only v outs h all

-- Specialize the ordinary concurrent transition to a single active
-- read-only frame. Each use checks the transition against tryConcStepV2,
-- including the scheduler branch and each memory-access calculation.
noncomputable def single (cm : CallerMemory) (frames : List FrameState) (hb : HbClock)
    (es : List AllocConcExtra) (status : ConcThreadStatus) : ConcurrentState :=
  ⟨entryMemoryWithCaller cm, cm, es,
    [{ initConcThreadState 0 frames with hbClocks := ⟨hb, [], []⟩, status := status }], [], []⟩

def Run (cm : CallerMemory) (f : FrameState) (o : TerminalOut) : Prop :=
  ∀ hb es, All quiet es → Spec.Finishes program (single cm [f] hb es .active) o

noncomputable def transition (cm : CallerMemory) (f : FrameState) (hb : HbClock)
    (es : List AllocConcExtra) : StepResult ConcurrentState TerminalOut :=
  let m := entryMemoryWithCaller cm
  match stepAccessesV2 program body_0 f [] m with
  | .error k => .fault k
  | .ok as =>
    match applyMemAccesses 0 hb as es with
    | .error k => .fault k
    | .ok next =>
      let extras := syncExtrasWithMem m next
      match evalStepV2 program (stateV2 f cm m) with
      | .fault k => .fault k
      | .done out => .step (single cm [] (hbTick hb 0) extras (.finished out))
      | .step s =>
        .step { single s.callerMem s.frames (hbTick hb 0)
          (syncExtrasWithMem s.mem next) .active with mem := s.mem }

def Ordinary (cm : CallerMemory) (f : FrameState) : Prop :=
  ∀ hb es, let s := single cm [f] hb es .active
    tryConcStepV2 program s ⟨0, .stepNormal⟩ = some (transition cm f hb es) ∧
    ∀ i a b flag, tryConcStepV2 program s ⟨0, .atomicSelect i a b flag⟩ = none

theorem step {cm : CallerMemory} {f g : FrameState} {o : TerminalOut} {as : List MemAccess}
    (run : evalStepV2 program (stateV2 f cm (entryMemoryWithCaller cm)) =
      .step (stateV2 g cm (entryMemoryWithCaller cm)))
    (ordinary : Ordinary cm f)
    (acc : stepAccessesV2 program body_0 f [] (entryMemoryWithCaller cm) = .ok as)
    (read : reads as) (k : Run cm g o) : Run cm f o := by
  intro hb es h
  let ⟨xs, access, clean⟩ := quiet_reads h hb read
  have next := k (hbTick hb 0) _ (quiet_sync clean (entryMemoryWithCaller cm))
  have ok := (ordinary hb es).1
  unfold transition at ok
  dsimp only at ok
  rw [acc] at ok
  dsimp only at ok
  rw [access] at ok
  dsimp only at ok
  rw [run] at ok
  exact earlier rfl rfl (scheduled rfl ok (ordinary hb es).2) next

theorem done {cm : CallerMemory} {f : FrameState} {o : TerminalOut}
    (run : evalStepV2 program (stateV2 f cm (entryMemoryWithCaller cm)) = .done o)
    (ordinary : Ordinary cm f)
    (acc : stepAccessesV2 program body_0 f [] (entryMemoryWithCaller cm) = .ok []) :
    Run cm f o := by
  intro hb es _
  have ok := (ordinary hb es).1
  unfold transition at ok
  dsimp only at ok
  rw [acc] at ok
  dsimp only [applyMemAccesses] at ok
  rw [run] at ok
  exact earlier rfl rfl (scheduled rfl ok (ordinary hb es).2) (finished rfl rfl)

abbrev sliceTy := MirTy.ref .shared (.slice (.int .i8 false))
abbrev key (s : PtrVal × UInt64) := Val.slicePtr s.1 s.2

theorem keyReads (m : MemoryState) (s : PtrVal × UInt64) :
    reads (refValAccesses m sliceTy (key s)) := by
  cases s with
  | mk p n =>
    cases p with
    | mk id off w =>
      cases id
      · exact True.intro
      · exact ⟨rfl, True.intro⟩

noncomputable def reborrow (f : FrameState) (m : MemoryState) (lid : Nat) : List MemAccess :=
  match evalRefRvalueV2 body_0.locals f.locals m sliceTy .shared ⟨lid, [.deref]⟩ with
  | .ok (v, _, m') => refValAccesses m' sliceTy v
  | .error _ => []

theorem loanReads {cm : CallerMemory} {f : FrameState} (lid : Nat)
    {s : PtrVal × UInt64}
    (valid : refValidInMem (entryMemoryWithCaller cm) .shared (.slice (.int .i8 false))
      (key s) = .ok ())
    (ty : Trusted.MirSemantics.getElem? body_0.locals lid = some sliceTy)
    (slot : Trusted.MirSemantics.getElem? f.locals lid = some (.immediate (some (key s))))
    (eq : stepAccessesV2 program body_0 f [] (entryMemoryWithCaller cm) =
      .ok (reborrow f (entryMemoryWithCaller cm) lid ++ [])) :
    ∃ as, stepAccessesV2 program body_0 f [] (entryMemoryWithCaller cm) = .ok as ∧ reads as := by
  refine ⟨_, eq, ?_⟩
  rw [List.append_nil]
  unfold reborrow
  rw [evalRefRvalueV2_deref_ok ty slot rfl valid]
  exact keyReads _ s

theorem reads_append {as bs : List MemAccess} (h : reads as) (k : reads bs) :
    reads (as ++ bs) := by
  induction as with
  | nil => exact k
  | cons a as ih => let ⟨x, y⟩ := h; exact ⟨x, ih y⟩

theorem loneStep {cm : CallerMemory} {f g : FrameState} {o : TerminalOut}
    (run : evalStepV2 program (stateV2 f cm (entryMemoryWithCaller cm)) =
      .step (stateV2 g cm (entryMemoryWithCaller cm)))
    (ordinary : Ordinary cm f)
    (acc : ∃ as, stepAccessesV2 program body_0 f [] (entryMemoryWithCaller cm) = .ok as ∧
      reads as) (k : Run cm g o) : Run cm f o := by
  let ⟨_, eq, read⟩ := acc
  exact step run ordinary eq read k

local macro "normal" : tactic =>
  `(tactic| exact fun _ _ => ⟨rfl, fun _ _ _ _ => rfl⟩)

local macro "storage" : tactic =>
  `(tactic| (refine step rfl (by normal) rfl True.intro ?_; try dsimp only))

-- Execute both reborrows, the comparator, the two storage releases,
-- and the return. The core comparison reads the common-length prefix.
theorem execute {cm : CallerMemory} {l r : PtrVal × UInt64} {xs ys : List UInt8}
    (hc : validCallerMemory cm = true)
    (vl : checkValV2 (key l) sliceTy = true) (vr : checkValV2 (key r) sliceTy = true)
    (hl : PlainSlice (entryMemoryWithCaller cm) l xs)
    (hr : PlainSlice (entryMemoryWithCaller cm) r ys) :
    Run cm (frameV2 0 0 0 (initLocalsLoop body_0 (Spec.pair l r) 0 body_0.locals))
      (Spec.result cm xs ys) := by
  storage
  refine loneStep (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hl.valid)
    (writePlaceDestV2_immediate_ok vl rfl rfl)) (by normal)
    (loanReads 1 hl.valid rfl rfl rfl) ?_
  storage
  refine loneStep (evalStepV2_assign_local rfl rfl rfl rfl
    (evalRvalueV2_ref_deref_ok rfl rfl rfl hr.valid)
    (writePlaceDestV2_immediate_ok vr rfl rfl)) (by normal)
    (loanReads 2 hr.valid rfl rfl rfl) ?_
  have pair := reads_append (keyReads (entryMemoryWithCaller cm) l)
    (reads_append (keyReads (entryMemoryWithCaller cm) r) (bs := []) True.intro)
  refine step (evalStepV2_coreCall_ok rfl rfl rfl rfl rfl rfl rfl rfl
    (exec_byte_slice_cmp hl hr) rfl) (by normal) rfl
    (reads_append pair (bs := []) True.intro) ?_
  storage
  storage
  have result : Spec.result cm xs ys = .returned ⟨.ordering (ordering (byteListCmp xs ys)), cm⟩ := by
    unfold Spec.result
    cases byteListCmp xs ys <;> rfl
  rw [result]
  exact done (evalStepV2_return_entry_ok hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (by normal) rfl

-- Entry validity supplies initialized bytes and bounds. Only the lack
-- of provenance inside the two slices is a client precondition.
theorem bytes_of_init {bs : List AllocByte} (init : isSliceAllInit bs = true)
    (plain : anyByteHasProv bs = false) :
    ∃ xs : List UInt8, bs.length = xs.length ∧ bs = xs.map (fun x => .init x none) := by
  induction bs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x bs ih =>
    cases x with
    | uninit => cases init
    | init b prov =>
      cases prov with
      | some _ => cases plain
      | none =>
        let ⟨xs, size, eq⟩ := ih init plain
        exact ⟨b :: xs, congrArg Nat.succ size, congrArg (AllocByte.init b none :: ·) eq⟩

theorem represent {cm : CallerMemory} {s : PtrVal × UInt64}
    (valid : refsValidInMem (entryMemoryWithCaller cm) sliceTy (key s) = true)
    (plain : Spec.plain cm s) :
    ∃ xs, PlainSlice (entryMemoryWithCaller cm) s xs := by
  change (match refValidInMem (entryMemoryWithCaller cm) .shared (.slice (.int .i8 false))
      (key s) with | .ok () => true | .error _ => false) = true at valid
  cases e : refValidInMem (entryMemoryWithCaller cm) .shared (.slice (.int .i8 false))
      (key s) with
  | error _ => rw [e] at valid; cases valid
  | ok u =>
    cases u
    let ⟨_, _, empty, backed⟩ := sliceFromRawPartsCheck_u8_inv (sliceCheck_of_refValidInMem e)
    cases a : s.1.allocId with
    | none =>
      refine ⟨[], e, (empty a).2, ?_⟩
      intro _ _ eq _
      rw [a] at eq
      cases eq
    | some aid =>
      let ⟨b, found, _, bound, _, init⟩ := backed aid a
      let ⟨xs, size, eq⟩ := bytes_of_init init (plain aid b a found)
      rw [list_drop_take_len _ _ _ bound] at size
      refine ⟨xs, e, size, ?_⟩
      intro i b' hi hb
      rw [a] at hi
      cases hi
      rw [found] at hb
      cases hb
      exact eq

theorem exact_compare : Spec.exactCompare program := by
  refine ⟨body_0, rfl, rfl, ?_⟩
  intro cm l r valid plainL plainR
  let ⟨_, hc, ha, _, _, hv, _, _⟩ := valid
  change ((checkValV2 (key l) sliceTy && (checkValV2 (key r) sliceTy && true)) &&
      true) = true at ha
  change (refsValidInMem (entryMemoryWithCaller cm) sliceTy (key l) &&
    (refsValidInMem (entryMemoryWithCaller cm) sliceTy (key r) && true)) = true at hv
  let ⟨xs, left⟩ := represent (bool_and_left hv) plainL
  let ⟨ys, right⟩ := represent (bool_and_left (bool_and_right hv)) plainR
  have run := execute hc (bool_and_left (bool_and_left ha))
    (bool_and_left (bool_and_right (bool_and_left ha))) left right
  have initial := run (initThreadClockSet 0).hbCur _
    (quiet_sync (es := []) True.intro (entryMemoryWithCaller cm))
  refine ⟨xs, ys, _, ⟨left.size, left.contents⟩, ⟨right.size, right.contents⟩, ?_, initial⟩
  unfold initConcStateV2 initConcStateCore
  rw [hc]
  rfl

-- The canonical concurrent root records all-prefix safety. Derive it
-- from the stronger output theorem so replay checks the full proof.
theorem safety_of_exact (exactRun : Spec.exactCompare program) : Expected.claim := by
  let ⟨b, bodies, _, results⟩ := exactRun
  change [body_0] = [b] at bodies
  injection bodies with eq
  subst b
  refine ⟨?_, rfl, ?_, ?_⟩
  · exact ⟨rfl, List.Mem.head _⟩
  · intro n hn cm argss _
    intro pre
    let ⟨size, l, r, args, lp, rp⟩ := pre
    subst n argss
    refine ⟨[⟨0, body_0, Spec.pair l r⟩], rfl, rfl, ?_⟩
    intro valid
    let ⟨_, _, s, _, _, start, finish⟩ := results cm l r valid lp rp
    exact ⟨s, start, finish.1⟩
  · let cm : CallerMemory := ⟨[⟨1, 0, .shared, [.init 1 none, .init 2 none], true⟩]⟩
    let l : PtrVal × UInt64 := (⟨some 1, 0, .isize⟩, 2)
    let r : PtrVal × UInt64 := (⟨some 1, 1, .isize⟩, 1)
    refine ⟨1, Nat.le_refl _, cm, [Spec.pair l r], ?_, rfl, l, r, rfl, ?_, ?_⟩
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · change refsValidInMemList (entryMemoryWithCaller cm) [sliceTy, sliceTy] (Spec.pair l r) = true
        unfold cm l r
        decide
      · rfl
      · rfl
    · intro aid a id find
      change some 1 = some aid at id
      cases id
      cases find
      rfl
    · intro aid a id find
      change some 1 = some aid at id
      cases id
      cases find
      rfl

theorem verify : Expected.claim := safety_of_exact exact_compare

end Proof

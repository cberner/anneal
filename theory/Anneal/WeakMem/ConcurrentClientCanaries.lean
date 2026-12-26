-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.Framework
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Trusted.Concurrency
public import Anneal.WeakMem.MirWpBridge

public section

namespace Anneal.WeakMem.ConcurrentClientCanaries

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Trusted.Framework
open Anneal.WeakMem.MirWpBridge

/-!
# `ConcurrentClientClaim` Canaries (`Anneal.WeakMem.ConcurrentClientCanaries`)

Positive and negative controls for the closed concurrent claim root
`Trusted.Concurrency.ConcurrentClientClaim`. Every program below is a
hand-written `Trusted.MirAst.Program`, and every execution fact is checked
on the real machine (`tryConcStepV2`, `ConcStepV2`, `ConcReachesV2`), not on
a model of it.

## Coverage

1. **Claim boundary.**
   - `retClient_claim`, `shareAtomicClient_claim`, `shareCellClient_claim`:
     the claim is inhabited by two-thread clients that disclose
     `.unbridgedSemantics "concurrent_mir_v2"`. These proofs cover every
     interleaving and every scheduler choice, for bodies that only return.
   - `retClientVacuous_rejected`: a contradictory precondition refutes the
     claim.
   - `claim_requires_unbridged_gap`, `retClientNoGap_rejected`,
     `retClientOtherGaps_rejected`: a gap ledger without
     `.unbridgedSemantics "concurrent_mir_v2"` refutes the claim.
   - `refHolders_rejected`: no function that a thread runs or calls has a
     reference to a place that holds references.
   - `alias_mut_*_rejected`, `disjoint_mut_mut_admitted`,
     `alias_atomic_atomic_admitted`, `alias_cell_cell_admitted`:
     `ValidConcurrentEntryArgsV2` rejects a `&mut` argument of one thread
     that aliases a reference argument of another thread, and admits
     shared `&Atomic` and `&UnsafeCell` references to one allocation.
   - `racyClient_refuted`: two threads writing one `UnsafeCell<u8>` without
     synchronization reach `FaultKind.undefined`, which refutes the claim.
   - `boundsCheckCallee_admission`: a callee may have the raw pointer of a
     bounds check only for a slice of plain data.
   - `ownedSliceCalls_fault`: the machine refuses `get_unchecked_mut` and
     `split_at_mut` on slices of owned data, which only the sequential machine
     models.
   - `wideBody_admission`: a pointer to a cell may be cast to a pointee of
     the same or a smaller size, but not to one that reaches beyond the cell.
   - `oddLocal_unverified`: no harness verifies a body that branches on the
     address of a local.
2. **Mutants of synchronization primitives** (models of
   `tests/corpora/weakmem/*_mutant.rs`). Each mutant is statically admitted
   and has a valid entry, and a replayed trace reaches `FaultKind.undefined`
   on a non-atomic access, which refutes the claim:
   - `lockMutant_refuted`, `lockAnyMutant_refuted`: `RawSpinLock` with the
     lock `compare_exchange` weakened from `Acquire` to `Relaxed`.
   - `onceMutant_refuted`: `AtomicOnceU64` with the publication weakened
     from `Release` to `Relaxed`.
   - `arcMutant_refuted`: `ArcCountCore` without `fence(Acquire)` before
     the final write.
   - `seqMutant_refuted`: `SeqLock` with a non-atomic payload read.
3. **Functions that only the sequential machine covers**
   (`bodyOnlySequentialV2`). The machines share an evaluator, but this one has
   no list of memory accesses for some of its steps. So it admits no program
   with a function that takes one:
   - `borrowed_optional_reference_rejected`,
     `size_of_optional_reference_rejected`: an `Option<&T>` in memory.
   - `bool_payload_in_memory_rejected`: the payload of an `Option<bool>` in
     memory.
   - `moved_variant_rejected`: a move of one of several fields of a variant, or
     out of a variant in memory.
   - `mutable_borrow_of_tag_rejected`: a mutable borrow of a wide reference
     whose data pointer is the tag of an enum.
   - `inequality_of_iterators_rejected`: a `!=` whose `==` takes a slice
     iterator.
4. **Reads through a variant of an enum.**
   - `variant_read_accesses`: such a read is an access to the bytes of the
     field and to no others.
   - `lateRead_refuted`: a field that a thread reads after it has published
     the enum races with a write by another thread, although the read of the
     tag does not. `early_read_completes` reads the field in time.
   - `variant_read_of_part`: the same if the other field of the variant has no
     value.
5. **Copies of unions.** `union_copy_leaves_padding`: a copy of a union from
   memory has no value in the bytes that no field covers, as in the other
   machines.

## What this module does not prove

- **No positive `ConcurrentClientClaim` proof for `RawSpinLock`,
  `AtomicOnceU64`, or `ArcCountCore`.** For the correctly synchronized
  variant of each primitive this module proves only that it is statically
  admitted, that its entry is valid, and that the one schedule on which its
  mutant faults instead runs to completion without a fault
  (`lock_schedule_completes`, `once_schedule_completes`,
  `arc_schedule_completes`), plus one contended schedule each for the lock
  and the once cell (`lock_contended_schedule_completes`,
  `once_contended_schedule_completes`). These are single schedules. A
  claim proof needs an invariant over all interleavings and all timestamp
  and message choices of the atomic accesses, which this module does not
  contain.
- The primitive models are hand-written, not captured from the fixtures.
  They use `u8` words, pass the atomic word and the payload cell as two
  separate references instead of one `&self`, and run each operation once
  without a retry loop. The `SeqLock` writer is specialized to one write
  from sequence number `0`.
- Every refuted client has exactly two threads and, except
  `lockAnyMutant_refuted`, a precondition pinned to one caller memory and
  one argument list (`pinnedSpec`). `not_claim_of_traceFault` refutes any
  other specification whose precondition admits the same entry.
-/

/-! ## 1. Trace Replay and Claim-Refutation Infrastructure -/

/-- A choice that `tryConcStepV2` accepts is a `ConcStepV2` step. -/
theorem concStepV2_of_try {p : Program} {s : ConcurrentState}
    {c : ConcChoice} {r : StepResult ConcurrentState TerminalOut}
    (h : tryConcStepV2 p s c = some r) : ConcStepV2 p s r := by
  refine ⟨c, Or.inl ?_, ?_⟩
  · rw [h]; rfl
  · change evalConcChoiceCore (tryConcStepV2 p) c s = r
    dsimp only [evalConcChoiceCore]
    rw [h]

/-- One replay step of `traceFault`: continue on `.step`, report `.fault`,
and give up on `.done` or a choice that is not enabled. -/
@[expose] noncomputable def traceFaultStep
    (next : ConcurrentState → Option FaultKind) :
    Option (StepResult ConcurrentState TerminalOut) → Option FaultKind
  | some (.step s') => next s'
  | some (.fault k) => some k
  | some (.done _) => none
  | none => none

/-- Replay the scheduler choices `tr` from `s` on the real machine
(`tryConcStepV2`) and return the fault kind of the first faulting step.
Returns `none` if a choice is not enabled or the trace ends without a
fault. -/
@[expose] noncomputable def traceFault (p : Program) :
    List ConcChoice → ConcurrentState → Option FaultKind
  | [], _ => none
  | c :: rest, s => traceFaultStep (traceFault p rest) (tryConcStepV2 p s c)

/-- Replay the scheduler choices `tr` from `s` and return the state they
reach, or `none` if any choice is not enabled, faults, or finishes. -/
@[expose] noncomputable def traceEnd (p : Program) :
    List ConcChoice → ConcurrentState → Option ConcurrentState
  | [], s => some s
  | c :: rest, s =>
    match tryConcStepV2 p s c with
    | some (.step s') => traceEnd p rest s'
    | some (.fault _) => none
    | some (.done _) => none
    | none => none

/-- A trace that `traceFault` replays to `some k` is a real execution: its
prefix is a `ConcReachesV2` path and its last choice is a `ConcStepV2` step
to `.fault k`. -/
theorem traceFault_sound (p : Program) (k : FaultKind) :
    ∀ (tr : List ConcChoice) (s : ConcurrentState),
      traceFault p tr s = some k →
      ∃ s', ConcReachesV2 p s s' ∧ ConcStepV2 p s' (.fault k)
  | [], _, h => nomatch h
  | c :: rest, s, h => by
    have h' : traceFaultStep (traceFault p rest) (tryConcStepV2 p s c) =
        some k := h
    cases hTry : tryConcStepV2 p s c with
    | none => rw [hTry] at h'; nomatch h'
    | some r =>
      rw [hTry] at h'
      cases r with
      | step s' =>
        let ⟨s'', hReach, hFault⟩ := traceFault_sound p k rest s' h'
        exact ⟨s'', concReachesCore_trans
          (.tail (.refl s) (concStepV2_of_try hTry)) hReach, hFault⟩
      | done o => nomatch h'
      | fault k' =>
        have hk : k' = k := Option.some.inj h'
        exact ⟨s, .refl s, hk ▸ concStepV2_of_try hTry⟩

/-- A trace that `traceEnd` replays to `some s'` is a `ConcReachesV2`
path. -/
theorem traceEnd_sound (p : Program) :
    ∀ (tr : List ConcChoice) (s s' : ConcurrentState),
      traceEnd p tr s = some s' → ConcReachesV2 p s s'
  | [], s, s', h => Option.some.inj h ▸ .refl s
  | c :: rest, s, s', h => by
    cases hTry : tryConcStepV2 p s c with
    | none => simp only [traceEnd, hTry] at h; nomatch h
    | some r =>
      cases r with
      | step s₁ =>
        simp only [traceEnd, hTry] at h
        exact concReachesCore_trans
          (.tail (.refl s) (concStepV2_of_try hTry))
          (traceEnd_sound p rest s₁ s' h)
      | done o => simp only [traceEnd, hTry] at h; nomatch h
      | fault k' => simp only [traceEnd, hTry] at h; nomatch h

/-- A replayed fault trace refutes all-prefix safety from its start state. -/
theorem not_wellFormed_of_traceFault {p : Program} {s₀ : ConcurrentState}
    {tr : List ConcChoice} {k : FaultKind}
    (h : traceFault p tr s₀ = some k) : ¬ ConcWellFormedFromV2 p s₀ :=
  fun hwf =>
    let ⟨s', hReach, hFault⟩ := traceFault_sound p k tr s₀ h
    hwf s' hReach k hFault

/-- Introduction rule for `ValidConcurrentEntryArgsV2` from the resolved
thread entries and its seven component checks. -/
theorem validConcArgs_intro {p : Program} {n : Nat}
    {h : ConcurrentHarnessSpec n} {cm : CallerMemory}
    {argss : List (List Val)} {entries : List ConcThreadEntry}
    (hlen : argss.length = n)
    (hres : resolveConcEntries p h.threadEntry 0 argss = some entries)
    (hcm : validCallerMemory cm = true)
    (hmatch : concEntriesArgsMatchV2 entries = true)
    (hdyn : tyListHasDynV2 (concEntriesParamTys entries) = false)
    (hraw : tyListHasRawPtrV2 (concEntriesParamTys entries) = false)
    (hrefs : refsValidInMemList (entryMemoryWithCaller cm)
      (concEntriesParamTys entries) (concEntriesArgs entries) = true)
    (hspans : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        (concEntriesParamTys entries) (concEntriesArgs entries)) = true)
    (hown : ownedTreeOkV2 (entryMemoryWithCaller cm)
      (concEntriesParamTys entries) (concEntriesArgs entries) = true) :
    ValidConcurrentEntryArgsV2 p h cm argss := by
  refine And.intro hlen ?_
  rw [hres]
  exact ⟨hcm, hmatch, hdyn, hraw, hrefs, hspans, hown⟩

/-- `ValidConcurrentEntryArgsV2` implies that the access spans of all
threads' arguments, concatenated in thread order, are pairwise disjoint. -/
theorem validConcArgs_spans {p : Program} {n : Nat}
    {h : ConcurrentHarnessSpec n} {cm : CallerMemory}
    {argss : List (List Val)} {entries : List ConcThreadEntry}
    (hres : resolveConcEntries p h.threadEntry 0 argss = some entries)
    (hv : ValidConcurrentEntryArgsV2 p h cm argss) :
    spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        (concEntriesParamTys entries) (concEntriesArgs entries)) = true := by
  have h2 := hv.2
  rw [hres] at h2
  exact h2.2.2.2.2.2.1

/-- Refutation rule for `ConcurrentClientClaim`: one valid entry that
satisfies the precondition and has a replayed trace to a fault refutes the
claim. -/
theorem not_claim_of_traceFault (c : ConcurrentClient) (n : Nat)
    (hn : c.spec.minThreads ≤ n) (cm : CallerMemory)
    (argss : List (List Val)) (entries : List ConcThreadEntry)
    (s₀ : ConcurrentState) (tr : List ConcChoice) (k : FaultKind)
    (hpre : (c.spec.harness n hn).pre cm argss)
    (hvalid : ValidConcurrentEntryArgsV2 c.program (c.spec.harness n hn)
      cm argss)
    (hres : resolveConcEntries c.program (c.spec.harness n hn).threadEntry
      0 argss = some entries)
    (hinit : initConcStateV2 cm entries = .ok s₀)
    (htrace : traceFault c.program tr s₀ = some k) :
    ¬ ConcurrentClientClaim c := by
  intro hclaim
  let ⟨entries', hres', _, hwf⟩ := hclaim.2.2.1 n hn cm argss hvalid.1 hpre
  have hE : entries' = entries := Option.some.inj (hres'.symm.trans hres)
  let ⟨s₀', hinit', hwf'⟩ := hwf hvalid
  rw [hE] at hinit'
  have hS : s₀' = s₀ := Except.ok.inj (hinit'.symm.trans hinit)
  rw [hS] at hwf'
  exact not_wellFormed_of_traceFault htrace hwf'

/-- The gap ledger every canary client discloses. -/
@[expose] def concGaps : List DisclosedGap :=
  [.unbridgedSemantics "concurrent_mir_v2"]

/-- Client specification pinned to one entry: at least two threads, thread
`tid` enters body `entry tid`, and the precondition admits exactly the
shared caller memory `cm₀` and the per-thread argument lists `argss₀`. The
harness is a fixed-`N` harness with `N = argss₀.length`.

Pinning the precondition makes a refutation as strong as possible (the
client is unsafe even on this one valid entry) and a proof as weak as
possible (it covers only this one entry). -/
@[expose] def pinnedSpec (entry : ThreadId → DefId) (cm₀ : CallerMemory)
    (argss₀ : List (List Val)) (gaps : List DisclosedGap) :
    ConcurrentClientSpec where
  minThreads := 2
  harness := fun _ _ =>
    { threadEntry := entry
      pre := fun cm argss => cm = cm₀ ∧ argss = argss₀ }
  gaps := gaps

/-- The two-thread harness instance of a `pinnedSpec` client. -/
@[expose] def pinnedHarness (entry : ThreadId → DefId) (cm₀ : CallerMemory)
    (argss₀ : List (List Val)) : ConcurrentHarnessSpec 2 :=
  (pinnedSpec entry cm₀ argss₀ concGaps).harness 2 (Nat.le_refl 2)

/-- Initial state of `entries` over `cm`, defaulting to `fallback` when
`initConcStateV2` rejects the entry. -/
@[expose] noncomputable def initOr (fallback : ConcurrentState)
    (cm : CallerMemory) (entries : List ConcThreadEntry) : ConcurrentState :=
  match initConcStateV2 cm entries with
  | .ok s => s
  | .error _ => fallback

/-- State reached by choice `c` from `s`, or `s` itself when `c` does not
take a `.step`. -/
@[expose] noncomputable def nextOf (p : Program) (s : ConcurrentState)
    (c : ConcChoice) : ConcurrentState :=
  match tryConcStepV2 p s c with
  | some (.step s') => s'
  | some (.done _) => s
  | some (.fault _) => s
  | none => s

/-- A state with no memory and no threads (the `initOr` fallback). -/
@[expose] noncomputable def emptyConcState : ConcurrentState :=
  { mem := entryMemoryWithCaller ⟨[]⟩, callerMem := ⟨[]⟩
    concExtras := [], threads := [], sGlobalSc := [], futexTable := [] }

/-- Refutation rule for `pinnedSpec` clients: a valid pinned entry with a
replayed fault trace from its initial state refutes the claim. -/
theorem pinned_refuted (prog : Program) (entry : ThreadId → DefId)
    (cm : CallerMemory) (argss : List (List Val))
    (gaps : List DisclosedGap) (entries : List ConcThreadEntry)
    (tr : List ConcChoice) (k : FaultKind)
    (hvalid : ValidConcurrentEntryArgsV2 prog
      (pinnedHarness entry cm argss) cm argss)
    (hres : resolveConcEntries prog entry 0 argss = some entries)
    (hinit : initConcStateV2 cm entries =
      .ok (initOr emptyConcState cm entries))
    (htrace : traceFault prog tr (initOr emptyConcState cm entries) =
      some k) :
    ¬ ConcurrentClientClaim ⟨prog, pinnedSpec entry cm argss gaps⟩ :=
  not_claim_of_traceFault ⟨prog, pinnedSpec entry cm argss gaps⟩ 2
    (Nat.le_refl 2) cm argss entries _ tr k (And.intro rfl rfl) hvalid
    hres hinit htrace

/-- Whether every thread of `s` is `.finished`. -/
@[expose] noncomputable def allFinishedB (s : ConcurrentState) : Bool :=
  s.threads.all (fun th =>
    match th.status with
    | .finished _ => true
    | .active => false
    | .waiting _ => false)

/-- Whether replaying `tr` from `s` takes every step without a fault and
ends with every thread `.finished`. -/
@[expose] noncomputable def traceCompletes (p : Program)
    (tr : List ConcChoice) (s : ConcurrentState) : Bool :=
  match traceEnd p tr s with
  | some s' => allFinishedB s'
  | none => false

/-- A schedule that `traceCompletes` is a fault-free `ConcReachesV2` path to
a state in which every thread is `.finished`. -/
theorem traceCompletes_sound {p : Program} {tr : List ConcChoice}
    {s : ConcurrentState} (h : traceCompletes p tr s = true) :
    ∃ s', ConcReachesV2 p s s' ∧ allFinishedB s' = true := by
  unfold traceCompletes at h
  cases hEnd : traceEnd p tr s with
  | none => rw [hEnd] at h; nomatch h
  | some s' =>
    rw [hEnd] at h
    exact ⟨s', traceEnd_sound p tr s s' hEnd, h⟩

/-! ## 2. Finite Two-Thread Transition Tables -/

/-- Whether thread `tid` of `s` exists and is `.active`. -/
@[expose] noncomputable def threadActiveB (s : ConcurrentState)
    (tid : ThreadId) : Bool :=
  match listGet? s.threads tid with
  | some th =>
    (match th.status with
     | .active => true
     | .waiting _ => false
     | .finished _ => false)
  | none => false

theorem threadActiveB_of_active {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} (hget : listGet? s.threads tid = some th)
    (hact : th.status = .active) : threadActiveB s tid = true := by
  unfold threadActiveB
  rw [hget]
  dsimp only
  rw [hact]

/-- Transition-table row of a two-thread state `s` whose threads sit at
non-atomic program points: `r0` and `r1` are the results of the `.stepNormal`
choice of threads `0` and `1`, every `.atomicSelect` choice and every choice
of a thread id `≥ 2` is not enabled, and each thread is either enabled or
not `.active`. -/
structure Row2 (p : Program) (s : ConcurrentState)
    (r0 r1 : Option (StepResult ConcurrentState TerminalOut)) : Prop where
  n0 : tryConcStepV2 p s ⟨0, .stepNormal⟩ = r0
  a0 : ∀ (m : Nat) (f t : DenseTime) (b : Bool),
    tryConcStepV2 p s ⟨0, .atomicSelect m f t b⟩ = none
  n1 : tryConcStepV2 p s ⟨1, .stepNormal⟩ = r1
  a1 : ∀ (m : Nat) (f t : DenseTime) (b : Bool),
    tryConcStepV2 p s ⟨1, .atomicSelect m f t b⟩ = none
  big : ∀ (n : Nat) (a : ConcThreadAction),
    tryConcStepV2 p s ⟨n + 2, a⟩ = none
  e0 : r0.isSome = true ∨ threadActiveB s 0 = false
  e1 : r1.isSome = true ∨ threadActiveB s 1 = false
  bigA : ∀ n : Nat, threadActiveB s (n + 2) = false

theorem Row2.try_elim {p : Program} {s : ConcurrentState}
    {r0 r1 : Option (StepResult ConcurrentState TerminalOut)}
    (row : Row2 p s r0 r1) :
    ∀ (c : ConcChoice) (r : StepResult ConcurrentState TerminalOut),
      tryConcStepV2 p s c = some r → r0 = some r ∨ r1 = some r
  | ⟨0, .stepNormal⟩, _, h => Or.inl (row.n0.symm.trans h)
  | ⟨0, .atomicSelect m f t b⟩, _, h =>
    nomatch (row.a0 m f t b).symm.trans h
  | ⟨1, .stepNormal⟩, _, h => Or.inr (row.n1.symm.trans h)
  | ⟨1, .atomicSelect m f t b⟩, _, h =>
    nomatch (row.a1 m f t b).symm.trans h
  | ⟨n + 2, a⟩, _, h => nomatch (row.big n a).symm.trans h

theorem Row2.enabled {p : Program} {s : ConcurrentState}
    {r0 r1 : Option (StepResult ConcurrentState TerminalOut)}
    (row : Row2 p s r0 r1) :
    ∀ (tid : ThreadId) (th : ConcThreadState),
      listGet? s.threads tid = some th → th.status = .active →
      HasEnabledConcAction (tryConcStepV2 p) s tid
  | 0, _, hget, hact =>
    match row.e0 with
    | .inl hs => ⟨.stepNormal, by rw [row.n0]; exact hs⟩
    | .inr hf => nomatch hf.symm.trans (threadActiveB_of_active hget hact)
  | 1, _, hget, hact =>
    match row.e1 with
    | .inl hs => ⟨.stepNormal, by rw [row.n1]; exact hs⟩
    | .inr hf => nomatch hf.symm.trans (threadActiveB_of_active hget hact)
  | n + 2, _, hget, hact =>
    nomatch (row.bigA n).symm.trans (threadActiveB_of_active hget hact)

/-- A row whose two results are not faults has no faulting `ConcStepV2`
step, including the fail-closed stuck-thread fault. -/
theorem Row2.no_fault {p : Program} {s : ConcurrentState}
    {r0 r1 : Option (StepResult ConcurrentState TerminalOut)}
    (row : Row2 p s r0 r1) (h0 : ∀ k, r0 ≠ some (.fault k))
    (h1 : ∀ k, r1 ≠ some (.fault k)) (k : FaultKind) :
    ¬ ConcStepV2 p s (.fault k) :=
  concStepCore_no_fault_of_invariant
    (fun c hc =>
      match row.try_elim c _ hc with
      | .inl h => h0 k h
      | .inr h => h1 k h)
    row.enabled

/-- Every `ConcStepV2` successor of a row's state is one of its two
results. -/
theorem Row2.step_elim {p : Program} {s s' : ConcurrentState}
    {r0 r1 : Option (StepResult ConcurrentState TerminalOut)}
    (row : Row2 p s r0 r1) (h : ConcStepV2 p s (.step s')) :
    r0 = some (.step s') ∨ r1 = some (.step s') := by
  let ⟨c, hc⟩ := concStepCore_elim h
  cases hc with
  | inl hTry => exact row.try_elim c _ hTry
  | inr hStuck => nomatch hStuck.1

/-- The `.stepNormal` choices of threads `0` and `1`. -/
@[expose] def stepT0 : ConcChoice := ⟨0, .stepNormal⟩
@[expose] def stepT1 : ConcChoice := ⟨1, .stepNormal⟩

/-- The five states of a two-thread harness in which each thread takes
exactly one `.stepNormal` step: the start state `s0`, the states after one
thread has stepped, and the states after both have stepped in either
order. -/
@[expose] def OneStepInv (p : Program) (s0 s : ConcurrentState) : Prop :=
  s = s0 ∨ s = nextOf p s0 stepT0 ∨ s = nextOf p s0 stepT1 ∨
    s = nextOf p (nextOf p s0 stepT0) stepT1 ∨
    s = nextOf p (nextOf p s0 stepT1) stepT0

/-- Transition tables of the five `OneStepInv` states: each thread steps
once and is then no longer `.active`. -/
structure OneStepRows (p : Program) (s0 : ConcurrentState) : Prop where
  r0 : Row2 p s0 (some (.step (nextOf p s0 stepT0)))
    (some (.step (nextOf p s0 stepT1)))
  rA : Row2 p (nextOf p s0 stepT0) none
    (some (.step (nextOf p (nextOf p s0 stepT0) stepT1)))
  rB : Row2 p (nextOf p s0 stepT1)
    (some (.step (nextOf p (nextOf p s0 stepT1) stepT0))) none
  rAB : Row2 p (nextOf p (nextOf p s0 stepT0) stepT1) none none
  rBA : Row2 p (nextOf p (nextOf p s0 stepT1) stepT0) none none

theorem OneStepRows.step {p : Program} {s0 : ConcurrentState}
    (rows : OneStepRows p s0) :
    ∀ (s s' : ConcurrentState), OneStepInv p s0 s →
      ConcStepV2 p s (.step s') → OneStepInv p s0 s'
  | _, _, .inl rfl, h =>
    match rows.r0.step_elim h with
    | .inl e => .inr (.inl (StepResult.step.inj (Option.some.inj e)).symm)
    | .inr e =>
      .inr (.inr (.inl (StepResult.step.inj (Option.some.inj e)).symm))
  | _, _, .inr (.inl rfl), h =>
    match rows.rA.step_elim h with
    | .inl e => nomatch e
    | .inr e =>
      .inr (.inr (.inr (.inl
        (StepResult.step.inj (Option.some.inj e)).symm)))
  | _, _, .inr (.inr (.inl rfl)), h =>
    match rows.rB.step_elim h with
    | .inl e =>
      .inr (.inr (.inr (.inr
        (StepResult.step.inj (Option.some.inj e)).symm)))
    | .inr e => nomatch e
  | _, _, .inr (.inr (.inr (.inl rfl))), h =>
    match rows.rAB.step_elim h with
    | .inl e => nomatch e
    | .inr e => nomatch e
  | _, _, .inr (.inr (.inr (.inr rfl))), h =>
    match rows.rBA.step_elim h with
    | .inl e => nomatch e
    | .inr e => nomatch e

theorem OneStepRows.no_fault {p : Program} {s0 : ConcurrentState}
    (rows : OneStepRows p s0) :
    ∀ (s : ConcurrentState), OneStepInv p s0 s →
      ∀ k : FaultKind, ¬ ConcStepV2 p s (.fault k)
  | _, .inl rfl, k =>
    rows.r0.no_fault (fun _ h => nomatch h) (fun _ h => nomatch h) k
  | _, .inr (.inl rfl), k =>
    rows.rA.no_fault (fun _ h => nomatch h) (fun _ h => nomatch h) k
  | _, .inr (.inr (.inl rfl)), k =>
    rows.rB.no_fault (fun _ h => nomatch h) (fun _ h => nomatch h) k
  | _, .inr (.inr (.inr (.inl rfl))), k =>
    rows.rAB.no_fault (fun _ h => nomatch h) (fun _ h => nomatch h) k
  | _, .inr (.inr (.inr (.inr rfl))), k =>
    rows.rBA.no_fault (fun _ h => nomatch h) (fun _ h => nomatch h) k

/-- All-prefix safety from `s0`, over every interleaving and every scheduler
choice, of a two-thread harness whose five states have `OneStepRows`. -/
theorem OneStepRows.wellFormed {p : Program} {s0 : ConcurrentState}
    (rows : OneStepRows p s0) : ConcWellFormedFromV2 p s0 :=
  fun s hReach =>
    rows.no_fault s
      (concReachesCore_invariant (OneStepInv p s0) (Or.inl rfl) rows.step s
        hReach)

/-! ## 3. Claim-Boundary Controls -/

/-- `u8` (`IntWidth.i8`, unsigned). -/
@[expose] noncomputable def byteTy : MirTy := .int .i8 false

/-- `fn entry() { return }`. -/
@[expose] noncomputable def retBody : Body where
  argumentCount := 0
  locals := [.unit]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "canary::ret_entry"

@[expose] noncomputable def retProg : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [retBody]

@[expose] noncomputable def retEntries : List ConcThreadEntry :=
  [⟨0, retBody, []⟩, ⟨0, retBody, []⟩]

@[expose] noncomputable def retS0 : ConcurrentState :=
  initOr emptyConcState ⟨[]⟩ retEntries

theorem retRows : OneStepRows retProg retS0 :=
  ⟨⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩⟩

/-- All-prefix safety of the two-thread `retProg` harness, over every
interleaving and every scheduler choice. -/
theorem retProg_wellFormed : ConcWellFormedFromV2 retProg retS0 :=
  retRows.wellFormed

/-- Two-thread client over `retProg` with the empty caller memory. -/
@[expose] noncomputable def retClient : ConcurrentClient :=
  ⟨retProg, pinnedSpec (fun _ => 0) ⟨[]⟩ [[], []] concGaps⟩

theorem retClient_valid_entry :
    ValidConcurrentEntryArgsV2 retProg
      (pinnedHarness (fun _ => 0) ⟨[]⟩ [[], []]) ⟨[]⟩ [[], []] :=
  validConcArgs_intro (entries := retEntries) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl

/-- Positive control: `ConcurrentClientClaim` is inhabited by a two-thread
client that discloses `.unbridgedSemantics "concurrent_mir_v2"`. -/
theorem retClient_claim : ConcurrentClientClaim retClient :=
  ⟨⟨rfl, List.Mem.head _⟩, rfl,
    fun _ _ cm argss _ hpre => by
      have hp : cm = ⟨[]⟩ ∧ argss = [[], []] := hpre
      cases hp with
      | intro h1 h2 =>
        subst h1; subst h2
        exact ⟨retEntries, rfl, rfl,
          fun _ => ⟨retS0, rfl, retProg_wellFormed⟩⟩,
    ⟨2, Nat.le_refl 2, ⟨[]⟩, [[], []], retClient_valid_entry, rfl,
      rfl⟩⟩

/-- Negative control: a specification that does not disclose
`.unbridgedSemantics "concurrent_mir_v2"` refutes the claim. -/
theorem claim_requires_unbridged_gap (c : ConcurrentClient)
    (h : ¬ DisclosedGap.unbridgedSemantics "concurrent_mir_v2" ∈
      c.spec.gaps) : ¬ ConcurrentClientClaim c :=
  fun hc =>
    have hg : "concurrent_mir_v2" = "concurrent_mir_v2" ∧
        DisclosedGap.unbridgedSemantics "concurrent_mir_v2" ∈ c.spec.gaps :=
      hc.1
    h hg.2

/-- `retClient` with an empty gap ledger. -/
@[expose] noncomputable def retClientNoGap : ConcurrentClient :=
  ⟨retProg, pinnedSpec (fun _ => 0) ⟨[]⟩ [[], []] []⟩

/-- `retClient` disclosing other gaps but not the unbridged semantics. -/
@[expose] noncomputable def retClientOtherGaps : ConcurrentClient :=
  ⟨retProg, pinnedSpec (fun _ => 0) ⟨[]⟩ [[], []]
    [.selectedUnitScope, .callerMemoryThreadIsolation "concurrent_mir_v2"]⟩

theorem retClientNoGap_rejected : ¬ ConcurrentClientClaim retClientNoGap :=
  claim_requires_unbridged_gap _ (fun h => nomatch h)

theorem retClientOtherGaps_rejected :
    ¬ ConcurrentClientClaim retClientOtherGaps :=
  claim_requires_unbridged_gap _ (fun h => by
    cases h with
    | tail _ h2 =>
      cases h2 with
      | tail _ h3 => nomatch h3)

/-- A function that only returns, with parameters of the types `args` and
variables of the types `vars`. -/
@[expose] noncomputable def typedBody (args vars : List MirTy) : Body where
  argumentCount := args.length
  locals := .unit :: (args ++ vars)
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "canary::typed_entry"

/-- The race check does not follow the references that a place holds
(`refValAccesses`), so no function that a thread runs or calls has a reference
to such a place. A `&&u8` may only be a variable, and a `&&[u8]` also the only
parameter. -/
theorem refHolders_rejected :
    let shared := MirTy.ref .shared
    let mutable := MirTy.ref .mut
    bodyCallConcurrentAdmittedV2
      (typedBody [shared byteTy] [shared (shared byteTy)]) = true ∧
    bodyCallConcurrentAdmittedV2
      (typedBody [shared (shared (.slice byteTy))] []) = true ∧
    bodyCallConcurrentAdmittedV2
      (typedBody [shared (shared byteTy)] []) = false ∧
    bodyCallConcurrentAdmittedV2
      (typedBody [shared (shared (.slice byteTy)), byteTy] []) = false ∧
    bodyCallConcurrentAdmittedV2
      (typedBody [] [shared (shared (shared byteTy))]) = false ∧
    bodyCallConcurrentAdmittedV2
      (typedBody [] [mutable (shared byteTy)]) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A thread must not run a program with such a function, even if no direct call
names it: a `!=` can call it (`TerminatorKind.callNe`). -/
theorem program_with_refHolders_rejected :
    let entry := typedBody [] []
    let program (bodies : List Body) : Program :=
      { retProg with bodies := bodies }
    concEntryBodyAdmittedV2 (program [entry, typedBody [] []]) entry = true ∧
    concEntryBodyAdmittedV2
      (program [entry, typedBody [.ref .shared (.ref .shared byteTy)] []])
      entry = false :=
  ⟨rfl, rfl⟩

/-- `retClient` with a contradictory precondition. -/
@[expose] noncomputable def retClientVacuous : ConcurrentClient :=
  ⟨retProg,
    { minThreads := 2
      harness := fun _ _ =>
        { threadEntry := fun _ => 0, pre := fun _ _ => False }
      gaps := concGaps }⟩

/-- Negative control: a contradictory precondition refutes the claim even
though the program, gap ledger, and license are those of `retClient`. -/
theorem retClientVacuous_rejected :
    ¬ ConcurrentClientClaim retClientVacuous :=
  concurrentClientClaim_rejects_vacuous_pre _ (fun _ _ _ _ h => h)

/-- A callee with the locals of a bounds check on a `&mut [elem]`, for which
`rustc` reads the length through a `*const [elem]`. -/
@[expose] noncomputable def boundsCheckCallee (elem : MirTy) : Body := {
  argumentCount := 1
  locals := [.unit, .ref .mut (.slice elem), .rawPtr .shared (.slice elem)]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "canary::bounds_check"
}

/-- Concurrent code may index a slice of `u8`, but not a slice of `Vec<u8>`:
nothing there confines the raw pointer to the length, as
`bodyFakeAddressOfValidV2` does elsewhere. -/
theorem boundsCheckCallee_admission :
    bodyCallConcurrentAdmittedV2 (boundsCheckCallee (.int .i8 false)) = true ∧
      bodyCallConcurrentAdmittedV2
        (boundsCheckCallee (.vec (.int .i8 false))) = false :=
  ⟨rfl, rfl⟩

/-- `usize`. -/
@[expose] noncomputable def wordTy : MirTy := .int .isize false

/-- `const n` of type `ty`. -/
@[expose] noncomputable def constOp (ty : MirTy) (n : Nat) : Operand :=
  .constant ⟨ty, .scalar (BitVec.ofNat 128 n)⟩

/-- The body that `anneal-rustc-capture` gives to `wide`, with the pointee of
the cast and the value written through it as parameters:
```text
#[repr(C)]
struct N { cell: UnsafeCell<usize>, other: usize }
unsafe fn wide(c: &N) {
    unsafe { c.cell.get().cast::<[usize; 2]>().write([1, 2]) }
}
``` -/
@[expose] noncomputable def wideBody (pointee : MirTy) (value : Rvalue) :
    Body where
  argumentCount := 1
  isUnsafe := true
  locals := [.unit,
    .ref .shared (.struct_
      { id := 7004, size := 16, alignLog2 := 3, fieldOffsets := [0, 8] }
      [.unsafeCell wordTy, wordTy]),
    .rawPtr .mut pointee, .rawPtr .mut wordTy,
    .ref .shared (.unsafeCell wordTy), pointee]
  basicBlocks := [
    { statements := [.storageLive 2, .storageLive 3, .storageLive 4,
        .assign ⟨4, []⟩
          (.ref .shared ⟨1, [.deref, .field 0 (.unsafeCell wordTy)]⟩)]
      terminator := .coreCall (.unsafeCellGet wordTy) [.move ⟨4, []⟩]
        ⟨3, []⟩ (some 1) .continue_ },
    { statements := [.storageDead 4]
      terminator := .coreCall (.ptrCast .mut) [.move ⟨3, []⟩]
        ⟨2, []⟩ (some 2) .continue_ },
    { statements := [.storageDead 3, .storageLive 5, .assign ⟨5, []⟩ value]
      terminator := .coreCall (.ptrWrite pointee)
        [.move ⟨2, []⟩, .move ⟨5, []⟩] ⟨0, []⟩ (some 3) .continue_ },
    { statements := [.storageDead 5, .storageDead 2]
      terminator := .return_ }]
  identity := "canary::wide"

/-- `wide` would write `other` next to the cell, which `c` borrows, so its cast
is refused. A pointee of the same or a smaller size stays inside the cell. -/
theorem wideBody_admission :
    rawPtrsConfinedToUnsafeCellV2 (wideBody (.array wordTy 2)
      (.aggregateArray wordTy [constOp wordTy 1, constOp wordTy 2])) = false ∧
    bodyCallConcurrentAdmittedV2 (wideBody (.int .isize true)
      (.use (constOp (.int .isize true) 1))) = true ∧
    bodyCallConcurrentAdmittedV2 (wideBody byteTy
      (.use (constOp byteTy 1))) = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## 4. Shared Fixtures for Memory-Sharing Clients -/

@[expose] noncomputable def mutByteTy : MirTy := .ref .mut byteTy
@[expose] noncomputable def shrByteTy : MirTy := .ref .shared byteTy
/-- `&Atomic<u8>`. -/
@[expose] noncomputable def atomTy : MirTy := .ref .shared (.atomic byteTy)
/-- `&UnsafeCell<u8>`. -/
@[expose] noncomputable def cellTy : MirTy :=
  .ref .shared (.unsafeCell byteTy)
/-- `*mut u8`. -/
@[expose] noncomputable def rawTy : MirTy := .rawPtr .mut byteTy

@[expose] noncomputable def mkProg (bodies : List Body) : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := bodies

/-- Caller memory with two one-byte allocations: allocation `1` (the
non-atomic payload, initially `0`) and allocation `2` (the atomic word,
initially `a`). -/
@[expose] noncomputable def syncCm (a : UInt8) : CallerMemory :=
  ⟨[{ allocId := 1, alignLog2 := 0, mutability := .mut
      bytes := [.init 0 none] },
    { allocId := 2, alignLog2 := 0, mutability := .mut
      bytes := [.init a none] }]⟩

/-- Pointer to offset `0` of allocation `a`. -/
@[expose] noncomputable def ptrTo (a : Nat) : Val :=
  .ptr ⟨some a, 0, .isize⟩

/-- Pointer to the payload byte (allocation `1`). -/
@[expose] noncomputable def cellPtr : Val := ptrTo 1
/-- Pointer to the atomic word (allocation `2`). -/
@[expose] noncomputable def atomPtr : Val := ptrTo 2

/-- `core::sync::atomic::Ordering` as a five-variant fieldless enum. -/
@[expose] noncomputable def ordTy : EnumTy :=
  { id := 900, discrWidth := .isize, discrSigned := true
    tagRepr := .scalar .i8 false, discriminants := [0, 1, 2, 3, 4] }

@[expose] noncomputable def ordOp (d : Nat) : Operand :=
  .constant ⟨.enum ordTy, .scalar (BitVec.ofNat 128 d)⟩

@[expose] noncomputable def ordRelaxed : Operand := ordOp 0
@[expose] noncomputable def ordRelease : Operand := ordOp 1
@[expose] noncomputable def ordAcquire : Operand := ordOp 2

/-- `const n_u8`. -/
@[expose] noncomputable def byteOp (n : Nat) : Operand :=
  .constant ⟨byteTy, .scalar (BitVec.ofNat 128 n)⟩

/-- `Result<u8, u8>` with a direct `u8` tag at offset `0` and the payload at
offset `1` (the layout shape of `Anneal.Stdlib.Result.resultUintTy`). -/
@[expose] noncomputable def resultByteTy : MirTy :=
  .adtEnum
    { id := 7001, size := 2, alignLog2 := 0, discrWidth := .isize
      discrSigned := true, discriminants := [0, 1], tagOffset := 0
      tagWidth := .i8, tagSigned := false, tagValidStart := 0
      tagValidEnd := 1, encoding := .direct }
    [.struct_
       { id := 7002, size := 2, alignLog2 := 0, fieldOffsets := [1] }
       [byteTy],
     .struct_
       { id := 7003, size := 2, alignLog2 := 0, fieldOffsets := [1] }
       [byteTy]]

/-- Timestamp of the seeded initial message of an atomic word, followed by
four later timestamps. -/
@[expose] def tsA : DenseTime := .pos .mid
@[expose] def tsB : DenseTime := .pos (.right .mid)
@[expose] def tsC : DenseTime := .pos (.right (.right .mid))
@[expose] def tsD : DenseTime := .pos (.right (.right (.right .mid)))
@[expose] def tsE : DenseTime :=
  .pos (.right (.right (.right (.right .mid))))

/-- Atomic choice of thread `tid`: read message `m`, write the interval
`(f, t]`, no spurious failure. -/
@[expose] def sel (tid m : Nat) (f t : DenseTime) : ConcChoice :=
  ⟨tid, .atomicSelect m f t false⟩

/-- Per-thread arguments `(&atomic, &cell)` shared by both threads. -/
@[expose] noncomputable def syncArgss : List (List Val) :=
  [[atomPtr, cellPtr], [atomPtr, cellPtr]]

/-! ## 5. Cross-Thread Entry-Argument Aliasing Controls -/

/-- `fn entry(_1: ty) { return }`. -/
@[expose] noncomputable def argBody (ty : MirTy) : Body where
  argumentCount := 1
  locals := [.unit, ty]
  basicBlocks := [{ statements := [], terminator := .return_ }]
  identity := "canary::arg_entry"

/-- Thread `0` enters `argBody t0` and thread `1` enters `argBody t1`. -/
@[expose] noncomputable def argProg (t0 t1 : MirTy) : Program :=
  mkProg [argBody t0, argBody t1]

@[expose] noncomputable def argEntries (t0 t1 : MirTy) (v0 v1 : Val) :
    List ConcThreadEntry :=
  [⟨0, argBody t0, [v0]⟩, ⟨1, argBody t1, [v1]⟩]

/-- Two-thread harness with `threadEntry tid = tid`. -/
@[expose] def argHarness : ConcurrentHarnessSpec 2 :=
  { threadEntry := fun tid => tid, pre := fun _ _ => True }

/-- Entry arguments whose concatenated access spans are not pairwise
disjoint are not valid. -/
theorem not_validConcArgs_of_spans {p : Program} {n : Nat}
    {h : ConcurrentHarnessSpec n} {cm : CallerMemory}
    {argss : List (List Val)} {entries : List ConcThreadEntry}
    (hres : resolveConcEntries p h.threadEntry 0 argss = some entries)
    (hspans : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm)
        (concEntriesParamTys entries) (concEntriesArgs entries)) = false) :
    ¬ ValidConcurrentEntryArgsV2 p h cm argss :=
  fun hv => nomatch hspans.symm.trans (validConcArgs_spans hres hv)

/-- Two threads holding `&mut u8` to the same byte are rejected. -/
theorem alias_mut_mut_rejected :
    ¬ ValidConcurrentEntryArgsV2 (argProg mutByteTy mutByteTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  not_validConcArgs_of_spans
    (entries := argEntries mutByteTy mutByteTy cellPtr cellPtr) rfl rfl

/-- The aliased `&mut u8` entry passes every check of
`ValidConcurrentEntryArgsV2` other than span disjointness, so
`alias_mut_mut_rejected` is caused by the aliasing alone. -/
theorem alias_mut_mut_other_checks_pass :
    validCallerMemory (syncCm 0) = true ∧
    concEntriesArgsMatchV2
      (argEntries mutByteTy mutByteTy cellPtr cellPtr) = true ∧
    refsValidInMemList (entryMemoryWithCaller (syncCm 0))
      (concEntriesParamTys (argEntries mutByteTy mutByteTy cellPtr cellPtr))
      (concEntriesArgs (argEntries mutByteTy mutByteTy cellPtr cellPtr)) =
      true ∧
    ownedTreeOkV2 (entryMemoryWithCaller (syncCm 0))
      (concEntriesParamTys (argEntries mutByteTy mutByteTy cellPtr cellPtr))
      (concEntriesArgs (argEntries mutByteTy mutByteTy cellPtr cellPtr)) =
      true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Two threads holding `&mut u8` to different bytes are admitted. -/
theorem disjoint_mut_mut_admitted :
    ValidConcurrentEntryArgsV2 (argProg mutByteTy mutByteTy) argHarness
      (syncCm 0) [[cellPtr], [atomPtr]] :=
  validConcArgs_intro
    (entries := argEntries mutByteTy mutByteTy cellPtr atomPtr)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- `&mut u8` in one thread aliasing `&u8` in another is rejected. -/
theorem alias_mut_shared_rejected :
    ¬ ValidConcurrentEntryArgsV2 (argProg mutByteTy shrByteTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  not_validConcArgs_of_spans
    (entries := argEntries mutByteTy shrByteTy cellPtr cellPtr) rfl rfl

/-- `&mut u8` in one thread aliasing `&Atomic<u8>` in another is
rejected. -/
theorem alias_mut_atomic_rejected :
    ¬ ValidConcurrentEntryArgsV2 (argProg mutByteTy atomTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  not_validConcArgs_of_spans
    (entries := argEntries mutByteTy atomTy cellPtr cellPtr) rfl rfl

/-- `&mut u8` in one thread aliasing `&UnsafeCell<u8>` in another is
rejected. -/
theorem alias_mut_cell_rejected :
    ¬ ValidConcurrentEntryArgsV2 (argProg mutByteTy cellTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  not_validConcArgs_of_spans
    (entries := argEntries mutByteTy cellTy cellPtr cellPtr) rfl rfl

/-- Two threads sharing one `&Atomic<u8>` are admitted. -/
theorem alias_atomic_atomic_admitted :
    ValidConcurrentEntryArgsV2 (argProg atomTy atomTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  validConcArgs_intro (entries := argEntries atomTy atomTy cellPtr cellPtr)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Two threads sharing one `&UnsafeCell<u8>` are admitted. -/
theorem alias_cell_cell_admitted :
    ValidConcurrentEntryArgsV2 (argProg cellTy cellTy) argHarness
      (syncCm 0) [[cellPtr], [cellPtr]] :=
  validConcArgs_intro (entries := argEntries cellTy cellTy cellPtr cellPtr)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Both threads enter `argBody ty`. -/
@[expose] noncomputable def shareProg (ty : MirTy) : Program :=
  mkProg [argBody ty]

@[expose] noncomputable def shareArgss : List (List Val) :=
  [[atomPtr], [atomPtr]]

@[expose] noncomputable def shareEntries (ty : MirTy) :
    List ConcThreadEntry :=
  [⟨0, argBody ty, [atomPtr]⟩, ⟨0, argBody ty, [atomPtr]⟩]

@[expose] noncomputable def shareS0 (ty : MirTy) (a : UInt8) :
    ConcurrentState :=
  initOr emptyConcState (syncCm a) (shareEntries ty)

/-- Two threads that receive the same shared reference of type `ty` to
allocation `2` and return, for every initial value `a` of that allocation's
byte in `syncCm a`. -/
@[expose] noncomputable def shareClient (ty : MirTy) : ConcurrentClient :=
  ⟨shareProg ty,
    { minThreads := 2
      harness := fun _ _ =>
        { threadEntry := fun _ => 0
          pre := fun cm argss =>
            (∃ a : UInt8, cm = syncCm a) ∧ argss = shareArgss }
      gaps := concGaps }⟩

theorem shareAtomic_rows (a : UInt8) :
    OneStepRows (shareProg atomTy) (shareS0 atomTy a) :=
  ⟨⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩⟩

theorem shareCell_rows (a : UInt8) :
    OneStepRows (shareProg cellTy) (shareS0 cellTy a) :=
  ⟨⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inl rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inl rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩,
    ⟨rfl, fun _ _ _ _ => rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl,
      Or.inr rfl, Or.inr rfl, fun _ => rfl⟩⟩

/-- Positive control: two threads sharing one `&Atomic<u8>` satisfy the
claim, for all `256` initial values of the shared byte. The bodies only
return, so this exercises entry validity and admission of shared atomic
references, not an atomic access. -/
theorem shareAtomicClient_claim :
    ConcurrentClientClaim (shareClient atomTy) :=
  ⟨⟨rfl, List.Mem.head _⟩, rfl,
    fun _ _ cm argss _ hpre => by
      have hp : (∃ a : UInt8, cm = syncCm a) ∧ argss = shareArgss := hpre
      cases hp with
      | intro h1 h2 =>
        cases h1 with
        | intro a ha =>
          subst ha; subst h2
          exact ⟨shareEntries atomTy, rfl, rfl,
            fun _ =>
              ⟨shareS0 atomTy a, rfl, (shareAtomic_rows a).wellFormed⟩⟩,
    ⟨2, Nat.le_refl 2, syncCm 0, shareArgss,
      validConcArgs_intro (entries := shareEntries atomTy) rfl rfl rfl rfl
        rfl rfl rfl rfl rfl,
      ⟨0, rfl⟩, rfl⟩⟩

/-- Positive control: two threads sharing one `&UnsafeCell<u8>` satisfy the
claim when neither accesses the cell (compare `racyClient_refuted`). -/
theorem shareCellClient_claim :
    ConcurrentClientClaim (shareClient cellTy) :=
  ⟨⟨rfl, List.Mem.head _⟩, rfl,
    fun _ _ cm argss _ hpre => by
      have hp : (∃ a : UInt8, cm = syncCm a) ∧ argss = shareArgss := hpre
      cases hp with
      | intro h1 h2 =>
        cases h1 with
        | intro a ha =>
          subst ha; subst h2
          exact ⟨shareEntries cellTy, rfl, rfl,
            fun _ =>
              ⟨shareS0 cellTy a, rfl, (shareCell_rows a).wellFormed⟩⟩,
    ⟨2, Nat.le_refl 2, syncCm 0, shareArgss,
      validConcArgs_intro (entries := shareEntries cellTy) rfl rfl rfl rfl
        rfl rfl rfl rfl rfl,
      ⟨0, rfl⟩, rfl⟩⟩

/-- `struct S(u8)`. -/
@[expose] noncomputable def structTy : MirTy :=
  .struct_ { id := 7005, size := 1, alignLog2 := 0, fieldOffsets := [0] }
    [byteTy]

/-- `fn call(_1: &mut [elem], _2: usize) { let _3: dst = op(_1, _2); }`. -/
@[expose] noncomputable def sliceCallBody (op : CoreCallOp)
    (elem dst : MirTy) : Body where
  argumentCount := 2
  locals := [.unit, .ref .mut (.slice elem), .int .isize false, dst]
  basicBlocks := [
    { statements := []
      terminator := .coreCall op [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨3, []⟩
        (some 1) .continue_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::slice_call"

/-- Whether a thread can call `op` on a slice of one `elem`, which is the
payload byte, with the index or the middle `0`: `.ok` if it takes the step, and
the fault otherwise. -/
@[expose] noncomputable def sliceCall (op : CoreCallOp) (elem dst : MirTy) :
    Option (Except FaultKind Unit) :=
  let body := sliceCallBody op elem dst
  let args := [.slicePtr ⟨some 1, 0, .isize⟩ 1, .scalar ⟨.isize, false, 0⟩]
  match tryConcStepV2 (mkProg [body])
      (initOr emptyConcState (syncCm 0) [⟨0, body, args⟩]) stepT0 with
  | some (.step _) => some (.ok ())
  | some (.fault k) => some (.error k)
  | _ => none

/-- `get_unchecked_mut`. -/
@[expose] noncomputable def getCall (elem : MirTy) :
    Option (Except FaultKind Unit) :=
  sliceCall .sliceGetUncheckedIndex elem (.ref .mut elem)

/-- `split_at_mut`. -/
@[expose] noncomputable def splitCall (elem : MirTy) :
    Option (Except FaultKind Unit) :=
  let half : MirTy := .ref .mut (.slice elem)
  sliceCall (.sliceSplitAt .mut elem) elem (.tuple [half, half])

/-- Both calls run on a slice of `u8`, and `split_at_mut` also on a slice of
integer arrays. On other elements they fault, also if the element is only a
struct around the same byte. -/
theorem ownedSliceCalls_fault :
    (getCall byteTy = some (.ok ()) ∧ splitCall byteTy = some (.ok ()) ∧
      splitCall (.array byteTy 1) = some (.ok ())) ∧
    getCall (.array byteTy 1) = some (.error .unsupported) ∧
    getCall structTy = some (.error .unsupported) ∧
    splitCall structTy = some (.error .unsupported) ∧
    getCall (.vec byteTy) = some (.error .unsupported) ∧
    splitCall (.vec byteTy) = some (.error .unsupported) :=
  ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The body that `anneal-rustc-capture` gives to `odd_local`, with the value of
`address` as a parameter:
```text
fn odd_local() {
    let local = 0u8;
    let address = &raw const local as usize;
    if address & 1 == 1 {
        unsafe { core::hint::unreachable_unchecked() }
    }
}
``` -/
@[expose] noncomputable def oddLocalBody (address : Rvalue) : Body where
  argumentCount := 0
  locals := [.unit, byteTy, wordTy, .rawPtr .shared byteTy, .bool, wordTy,
    wordTy, .never]
  basicBlocks := [
    { statements := [.storageLive 1, .assign ⟨1, []⟩ (.use (constOp byteTy 0)),
        .storageLive 2, .storageLive 3,
        .assign ⟨3, []⟩ (.addressOf .shared ⟨1, []⟩),
        .assign ⟨2, []⟩ address, .storageDead 3,
        .storageLive 4, .storageLive 5, .storageLive 6,
        .assign ⟨6, []⟩ (.use (.copy ⟨2, []⟩)),
        .assign ⟨5, []⟩
          (.binaryOp .bitAnd (.move ⟨6, []⟩) (constOp wordTy 1)),
        .storageDead 6,
        .assign ⟨4, []⟩ (.binaryOp .eq (.move ⟨5, []⟩) (constOp wordTy 1))]
      terminator := .switchInt (.move ⟨4, []⟩) ⟨[(BitVec.ofNat 128 0, 2)], 1⟩ },
    { statements := [.storageDead 5, .storageLive 7]
      terminator := .unreachable },
    { statements := [.storageDead 5,
        .assign ⟨0, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)),
        .storageDead 4, .storageDead 2, .storageDead 1]
      terminator := .return_ }]
  identity := "canary::odd_local"

/-- `odd_local` itself. In the model, no address is odd. -/
@[expose] noncomputable def oddLocalProg : Program :=
  mkProg [oddLocalBody (.cast .ptrToInt (.move ⟨3, []⟩) wordTy)]

/-- The same body is admitted if `address` is a constant, so only the cast is
refused. -/
theorem oddLocal_constant_admitted :
    bodyCallConcurrentAdmittedV2
      (oddLocalBody (.use (constOp wordTy 0))) = true :=
  rfl

/-- No harness with at least one thread verifies `odd_local`, if its
precondition can hold. -/
theorem oddLocal_unverified {n : Nat} (h : ConcurrentHarnessSpec (n + 1))
    (cm : CallerMemory) (argss : List (List Val))
    (hlen : argss.length = n + 1) (hpre : h.pre cm argss) :
    ¬ ConcurrentHarnessVerified oddLocalProg h := by
  intro hv
  let ⟨entries, hres, hadm, _⟩ := hv cm argss hlen hpre
  cases argss with
  | nil => cases hlen
  | cons args rest =>
    unfold resolveConcEntries at hres
    revert hres
    cases h.threadEntry 0 with
    | succ d => intro hres; cases hres
    | zero =>
      cases resolveConcEntries oddLocalProg h.threadEntry (0 + 1) rest with
      | none => intro hres; cases hres
      | some tl =>
        intro hres
        cases hres
        cases hadm

/-! ## 6. Racy Non-Atomic `UnsafeCell` Client -/

/-- ```text
fn racy_write(_1: &UnsafeCell<u8>) {
  bb0: _2 = UnsafeCell::get(copy _1) -> bb1
  bb1: (*_2) = const 1_u8; return
}
``` -/
@[expose] noncomputable def racyBody : Body where
  argumentCount := 1
  locals := [.unit, cellTy, rawTy]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨1, []⟩]
        ⟨2, []⟩ (some 1) .continue_ },
    { statements := [.assign ⟨2, [.deref]⟩ (.use (byteOp 1))]
      terminator := .return_ }]
  identity := "canary::racy_write"

@[expose] noncomputable def racyProg : Program := mkProg [racyBody]

@[expose] noncomputable def racyArgss : List (List Val) :=
  [[cellPtr], [cellPtr]]

@[expose] noncomputable def racyEntries : List ConcThreadEntry :=
  [⟨0, racyBody, [cellPtr]⟩, ⟨0, racyBody, [cellPtr]⟩]

@[expose] noncomputable def racyS0 : ConcurrentState :=
  initOr emptyConcState (syncCm 0) racyEntries

/-- Both threads take the cell pointer, thread `0` writes, and thread `1`
writes with no happens-before edge from thread `0`'s write. -/
@[expose] def racyTrace : List ConcChoice :=
  [stepT0, stepT0, stepT1, stepT1]

/-- Two threads that both write one `UnsafeCell<u8>` without
synchronization. -/
@[expose] noncomputable def racyClient : ConcurrentClient :=
  ⟨racyProg, pinnedSpec (fun _ => 0) (syncCm 0) racyArgss concGaps⟩

theorem racy_admitted : concEntriesAdmittedV2 racyProg racyEntries = true :=
  rfl

theorem racy_valid_entry :
    ValidConcurrentEntryArgsV2 racyProg
      (pinnedHarness (fun _ => 0) (syncCm 0) racyArgss) (syncCm 0)
      racyArgss :=
  validConcArgs_intro (entries := racyEntries) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl

theorem racy_fault_trace :
    traceFault racyProg racyTrace racyS0 = some .undefined := rfl

/-- The racy client reaches a `FaultKind.undefined` step. -/
theorem racy_reaches_undefined :
    ∃ s, ConcReachesV2 racyProg racyS0 s ∧
      ConcStepV2 racyProg s (.fault .undefined) :=
  traceFault_sound racyProg .undefined racyTrace racyS0 racy_fault_trace

/-- Negative control: the racy client is admitted and has a valid entry,
and its data race refutes the claim. -/
theorem racyClient_refuted : ¬ ConcurrentClientClaim racyClient :=
  pinned_refuted racyProg (fun _ => 0) (syncCm 0) racyArgss concGaps
    racyEntries racyTrace .undefined racy_valid_entry rfl rfl
    racy_fault_trace

/-- Paired control: the same body and schedule on two different cells take
every step without a fault and finish both threads. -/
theorem racy_disjoint_cells_complete :
    traceCompletes racyProg (racyTrace ++ [stepT0, stepT1])
      (initOr emptyConcState (syncCm 0)
        [⟨0, racyBody, [cellPtr]⟩, ⟨0, racyBody, [atomPtr]⟩]) = true :=
  rfl

/-! ## 7. `RawSpinLock` Model: `Acquire` Lock vs `Relaxed` Mutant -/

/-- Model of `RawSpinLock::try_write_guarded` with the lock ordering `acq`
(`try_lock` is `compare_exchange(false, true, acq, Relaxed).is_ok()`):

```text
fn try_write(_1: &Atomic<u8>, _2: &UnsafeCell<u8>) {
  bb0: _3 = Atomic::compare_exchange(copy _1, const 0_u8, const 1_u8,
              acq, Relaxed) -> bb1
  bb1: _6 = discriminant(_3);
       switchInt(copy _6) -> [0: bb2, otherwise: bb5]
  bb2: _4 = UnsafeCell::get(copy _2) -> bb3
  bb3: (*_4) = const 7_u8;
       _5 = Atomic::store(copy _1, const 0_u8, Release) -> bb4
  bb4: return
  bb5: return
}
``` -/
@[expose] noncomputable def lockBody (acq : Operand) : Body where
  argumentCount := 2
  locals :=
    [.unit, atomTy, cellTy, resultByteTy, rawTy, .unit, .int .isize true]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.atomicCompareExchange byteTy)
        [.copy ⟨1, []⟩, byteOp 0, byteOp 1, acq, ordRelaxed] ⟨3, []⟩
        (some 1) .continue_ },
    { statements := [.assign ⟨6, []⟩ (.discriminant ⟨3, []⟩)]
      terminator := .switchInt (.copy ⟨6, []⟩)
        ⟨[(BitVec.ofNat 128 0, 2)], 5⟩ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 3) .continue_ },
    { statements := [.assign ⟨4, [.deref]⟩ (.use (byteOp 7))]
      terminator := .coreCall (.atomicStore byteTy)
        [.copy ⟨1, []⟩, byteOp 0, ordRelease] ⟨5, []⟩ (some 4)
        .continue_ },
    { statements := [], terminator := .return_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::spin_try_write"

@[expose] noncomputable def lockProg (acq : Operand) : Program :=
  mkProg [lockBody acq]

@[expose] noncomputable def lockEntries (acq : Operand) :
    List ConcThreadEntry :=
  [⟨0, lockBody acq, [atomPtr, cellPtr]⟩,
    ⟨0, lockBody acq, [atomPtr, cellPtr]⟩]

@[expose] noncomputable def lockS0 (acq : Operand) : ConcurrentState :=
  initOr emptyConcState (syncCm 0) (lockEntries acq)

/-- Thread `0` locks, writes, and unlocks; thread `1` then locks by reading
thread `0`'s unlock message and writes. -/
@[expose] def lockTrace : List ConcChoice :=
  [sel 0 0 tsA tsB, stepT0, stepT0, stepT0, stepT0, sel 0 0 tsB tsC,
    sel 1 2 tsC tsD, stepT1, stepT1, stepT1, stepT1]

/-- `lockTrace` followed by thread `0`'s return and thread `1`'s unlock and
return. -/
@[expose] def lockFullTrace : List ConcChoice :=
  lockTrace ++ [stepT0, sel 1 0 tsD tsE, stepT1]

/-- Thread `0` locks; thread `1`'s `compare_exchange` reads thread `0`'s
lock message, fails, and returns; thread `0` writes, unlocks, and
returns. -/
@[expose] def lockContendedTrace : List ConcChoice :=
  [sel 0 0 tsA tsB, sel 1 1 tsB tsC, stepT1, stepT1, stepT1,
    stepT0, stepT0, stepT0, stepT0, sel 0 0 tsB tsC, stepT0]

@[expose] noncomputable def lockClient (acq : Operand) : ConcurrentClient :=
  ⟨lockProg acq, pinnedSpec (fun _ => 0) (syncCm 0) syncArgss concGaps⟩

theorem lockMutant_admitted :
    concEntriesAdmittedV2 (lockProg ordRelaxed) (lockEntries ordRelaxed) =
      true := rfl

theorem lock_admitted :
    concEntriesAdmittedV2 (lockProg ordAcquire) (lockEntries ordAcquire) =
      true := rfl

theorem lock_valid_entry (acq : Operand) :
    ValidConcurrentEntryArgsV2 (lockProg acq)
      (pinnedHarness (fun _ => 0) (syncCm 0) syncArgss) (syncCm 0)
      syncArgss :=
  validConcArgs_intro (entries := lockEntries acq) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl

theorem lockMutant_fault_trace :
    traceFault (lockProg ordRelaxed) lockTrace (lockS0 ordRelaxed) =
      some .undefined := rfl

/-- The `Acquire -> Relaxed` mutant reaches a `FaultKind.undefined` step:
thread `1`'s payload write races with thread `0`'s. -/
theorem lockMutant_reaches_undefined :
    ∃ s, ConcReachesV2 (lockProg ordRelaxed) (lockS0 ordRelaxed) s ∧
      ConcStepV2 (lockProg ordRelaxed) s (.fault .undefined) :=
  traceFault_sound _ .undefined lockTrace _ lockMutant_fault_trace

/-- Negative mutant: weakening the lock ordering to `Relaxed` refutes the
claim. -/
theorem lockMutant_refuted :
    ¬ ConcurrentClientClaim (lockClient ordRelaxed) :=
  pinned_refuted (lockProg ordRelaxed) (fun _ => 0) (syncCm 0) syncArgss
    concGaps (lockEntries ordRelaxed) lockTrace .undefined
    (lock_valid_entry ordRelaxed) rfl rfl lockMutant_fault_trace

/-- Paired control: with the `Acquire` lock ordering the same schedule
takes every step without a fault and finishes both threads. This covers
one schedule; it is not a `ConcurrentClientClaim` proof. -/
theorem lock_schedule_completes :
    traceCompletes (lockProg ordAcquire) lockFullTrace (lockS0 ordAcquire) =
      true := rfl

/-- Paired control: with the `Acquire` lock ordering a contended schedule,
in which thread `1` fails to take the lock, also completes without a
fault. -/
theorem lock_contended_schedule_completes :
    traceCompletes (lockProg ordAcquire) lockContendedTrace
      (lockS0 ordAcquire) = true := rfl

/-- `RawSpinLock` client over every thread count `n ≥ 2`: all `n` threads
share the lock word and the payload cell. -/
@[expose] noncomputable def lockAnyClient (acq : Operand) :
    ConcurrentClient :=
  ⟨lockProg acq,
    { minThreads := 2
      harness := fun n _ =>
        { threadEntry := fun _ => 0
          pre := fun cm argss =>
            cm = syncCm 0 ∧ argss = List.replicate n [atomPtr, cellPtr] }
      gaps := concGaps }⟩

/-- Negative mutant under the unbounded harness: the two-thread instance
already refutes the `Relaxed` lock for every thread count `n ≥ 2`. -/
theorem lockAnyMutant_refuted :
    ¬ ConcurrentClientClaim (lockAnyClient ordRelaxed) :=
  not_claim_of_traceFault (lockAnyClient ordRelaxed) 2 (Nat.le_refl 2)
    (syncCm 0) syncArgss (lockEntries ordRelaxed) (lockS0 ordRelaxed)
    lockTrace .undefined (And.intro rfl rfl)
    (validConcArgs_intro (entries := lockEntries ordRelaxed) rfl rfl rfl
      rfl rfl rfl rfl rfl rfl)
    rfl rfl lockMutant_fault_trace

/-! ## 8. `AtomicOnceU64` Model: `Release` Publication vs `Relaxed` Mutant -/

/-- Model of `AtomicOnceU64::get_or_init` with the publication ordering
`pub`:

```text
fn get_or_init(_1: &Atomic<u8>, _2: &UnsafeCell<u8>) {
  bb0: _3 = Atomic::load(copy _1, Acquire) -> bb1
  bb1: switchInt(copy _3) -> [2: bb2, otherwise: bb4]
  bb2: _4 = UnsafeCell::get(copy _2) -> bb3
  bb3: _5 = copy (*_4); return
  bb4: _6 = Atomic::compare_exchange(copy _1, const 0_u8, const 1_u8,
              Acquire, Relaxed) -> bb5
  bb5: _7 = discriminant(_6);
       switchInt(copy _7) -> [0: bb6, otherwise: bb9]
  bb6: _4 = UnsafeCell::get(copy _2) -> bb7
  bb7: (*_4) = const 42_u8;
       _8 = Atomic::store(copy _1, const 2_u8, pub) -> bb8
  bb8: return
  bb9: return
}
``` -/
@[expose] noncomputable def onceBody (pub : Operand) : Body where
  argumentCount := 2
  locals :=
    [.unit, atomTy, cellTy, byteTy, rawTy, byteTy, resultByteTy,
      .int .isize true, .unit]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.atomicLoad byteTy)
        [.copy ⟨1, []⟩, ordAcquire] ⟨3, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .switchInt (.copy ⟨3, []⟩)
        ⟨[(BitVec.ofNat 128 2, 2)], 4⟩ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 3) .continue_ },
    { statements := [.assign ⟨5, []⟩ (.use (.copy ⟨4, [.deref]⟩))]
      terminator := .return_ },
    { statements := []
      terminator := .coreCall (.atomicCompareExchange byteTy)
        [.copy ⟨1, []⟩, byteOp 0, byteOp 1, ordAcquire, ordRelaxed]
        ⟨6, []⟩ (some 5) .continue_ },
    { statements := [.assign ⟨7, []⟩ (.discriminant ⟨6, []⟩)]
      terminator := .switchInt (.copy ⟨7, []⟩)
        ⟨[(BitVec.ofNat 128 0, 6)], 9⟩ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 7) .continue_ },
    { statements := [.assign ⟨4, [.deref]⟩ (.use (byteOp 42))]
      terminator := .coreCall (.atomicStore byteTy)
        [.copy ⟨1, []⟩, byteOp 2, pub] ⟨8, []⟩ (some 8) .continue_ },
    { statements := [], terminator := .return_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::once_get_or_init"

@[expose] noncomputable def onceProg (pub : Operand) : Program :=
  mkProg [onceBody pub]

@[expose] noncomputable def onceEntries (pub : Operand) :
    List ConcThreadEntry :=
  [⟨0, onceBody pub, [atomPtr, cellPtr]⟩,
    ⟨0, onceBody pub, [atomPtr, cellPtr]⟩]

@[expose] noncomputable def onceS0 (pub : Operand) : ConcurrentState :=
  initOr emptyConcState (syncCm 0) (onceEntries pub)

/-- Thread `0` loads state `0`, wins the `compare_exchange`, writes the
payload, publishes state `2`, and returns; thread `1` loads the published
state and reads the payload. -/
@[expose] def onceTrace : List ConcChoice :=
  [sel 0 0 tsA tsA, stepT0, sel 0 0 tsA tsB, stepT0, stepT0, stepT0,
    stepT0, sel 0 0 tsB tsC, stepT0,
    sel 1 2 tsA tsA, stepT1, stepT1, stepT1]

/-- Thread `0` wins the `compare_exchange`; thread `1` then loads state
`1`, loses the `compare_exchange`, and returns; thread `0` writes,
publishes, and returns. -/
@[expose] def onceContendedTrace : List ConcChoice :=
  [sel 0 0 tsA tsA, stepT0, sel 0 0 tsA tsB,
    sel 1 1 tsA tsA, stepT1, sel 1 1 tsB tsC, stepT1, stepT1, stepT1,
    stepT0, stepT0, stepT0, stepT0, sel 0 0 tsB tsC, stepT0]

@[expose] noncomputable def onceClient (pub : Operand) : ConcurrentClient :=
  ⟨onceProg pub, pinnedSpec (fun _ => 0) (syncCm 0) syncArgss concGaps⟩

theorem onceMutant_admitted :
    concEntriesAdmittedV2 (onceProg ordRelaxed) (onceEntries ordRelaxed) =
      true := rfl

theorem once_admitted :
    concEntriesAdmittedV2 (onceProg ordRelease) (onceEntries ordRelease) =
      true := rfl

theorem once_valid_entry (pub : Operand) :
    ValidConcurrentEntryArgsV2 (onceProg pub)
      (pinnedHarness (fun _ => 0) (syncCm 0) syncArgss) (syncCm 0)
      syncArgss :=
  validConcArgs_intro (entries := onceEntries pub) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl

theorem onceMutant_fault_trace :
    traceFault (onceProg ordRelaxed) onceTrace (onceS0 ordRelaxed) =
      some .undefined := rfl

/-- The `Release -> Relaxed` mutant reaches a `FaultKind.undefined` step:
thread `1`'s payload read races with thread `0`'s write. -/
theorem onceMutant_reaches_undefined :
    ∃ s, ConcReachesV2 (onceProg ordRelaxed) (onceS0 ordRelaxed) s ∧
      ConcStepV2 (onceProg ordRelaxed) s (.fault .undefined) :=
  traceFault_sound _ .undefined onceTrace _ onceMutant_fault_trace

/-- Negative mutant: weakening the publication to `Relaxed` refutes the
claim. -/
theorem onceMutant_refuted :
    ¬ ConcurrentClientClaim (onceClient ordRelaxed) :=
  pinned_refuted (onceProg ordRelaxed) (fun _ => 0) (syncCm 0) syncArgss
    concGaps (onceEntries ordRelaxed) onceTrace .undefined
    (once_valid_entry ordRelaxed) rfl rfl onceMutant_fault_trace

/-- Paired control: with the `Release` publication the same schedule takes
every step without a fault and finishes both threads. This covers one
schedule; it is not a `ConcurrentClientClaim` proof. -/
theorem once_schedule_completes :
    traceCompletes (onceProg ordRelease) (onceTrace ++ [stepT1])
      (onceS0 ordRelease) = true := rfl

/-- Paired control: with the `Release` publication a contended schedule,
in which thread `1` loses the `compare_exchange`, also completes without a
fault. -/
theorem once_contended_schedule_completes :
    traceCompletes (onceProg ordRelease) onceContendedTrace
      (onceS0 ordRelease) = true := rfl

/-! ## 9. `ArcCountCore` Model: `fence(Acquire)` vs Missing-Fence Mutant -/

/-- `fence(Acquire)` before the final write (block `3` of `arcBody`). -/
@[expose] noncomputable def arcFenceTerm : TerminatorKind :=
  .coreCall .atomicFence [ordAcquire] ⟨6, []⟩ (some 4) .continue_

/-- No fence before the final write (block `3` of `arcBody`). -/
@[expose] noncomputable def arcNoFenceTerm : TerminatorKind := .goto 4

/-- Model of `ArcCountCore::read_and_drop` whose block `3` is `preWrite`:

```text
fn read_and_drop(_1: &Atomic<u8>, _2: &UnsafeCell<u8>) {
  bb0: _3 = UnsafeCell::get(copy _2) -> bb1
  bb1: _4 = copy (*_3);
       _5 = Atomic::fetch_sub(copy _1, const 1_u8, Release) -> bb2
  bb2: switchInt(copy _5) -> [1: bb3, otherwise: bb5]
  bb3: preWrite -> bb4
  bb4: (*_3) = const 9_u8; return
  bb5: return
}
``` -/
@[expose] noncomputable def arcBody (preWrite : TerminatorKind) : Body where
  argumentCount := 2
  locals := [.unit, atomTy, cellTy, rawTy, byteTy, byteTy, .unit]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨3, []⟩ (some 1) .continue_ },
    { statements := [.assign ⟨4, []⟩ (.use (.copy ⟨3, [.deref]⟩))]
      terminator := .coreCall (.atomicFetchSub byteTy)
        [.copy ⟨1, []⟩, byteOp 1, ordRelease] ⟨5, []⟩ (some 2)
        .continue_ },
    { statements := []
      terminator := .switchInt (.copy ⟨5, []⟩)
        ⟨[(BitVec.ofNat 128 1, 3)], 5⟩ },
    { statements := [], terminator := preWrite },
    { statements := [.assign ⟨3, [.deref]⟩ (.use (byteOp 9))]
      terminator := .return_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::arc_read_and_drop"

@[expose] noncomputable def arcProg (preWrite : TerminatorKind) : Program :=
  mkProg [arcBody preWrite]

@[expose] noncomputable def arcEntries (preWrite : TerminatorKind) :
    List ConcThreadEntry :=
  [⟨0, arcBody preWrite, [atomPtr, cellPtr]⟩,
    ⟨0, arcBody preWrite, [atomPtr, cellPtr]⟩]

/-- Initial state with reference count `2`. -/
@[expose] noncomputable def arcS0 (preWrite : TerminatorKind) :
    ConcurrentState :=
  initOr emptyConcState (syncCm 2) (arcEntries preWrite)

/-- Thread `0` reads the payload, decrements `2 -> 1`, and returns; thread
`1` reads the payload, decrements `1 -> 0`, runs block `3`, and writes the
payload. -/
@[expose] def arcTrace : List ConcChoice :=
  [stepT0, stepT0, sel 0 0 tsA tsB, stepT0, stepT0,
    stepT1, stepT1, sel 1 1 tsB tsC, stepT1, stepT1, stepT1]

@[expose] noncomputable def arcClient (preWrite : TerminatorKind) :
    ConcurrentClient :=
  ⟨arcProg preWrite,
    pinnedSpec (fun _ => 0) (syncCm 2) syncArgss concGaps⟩

theorem arcMutant_admitted :
    concEntriesAdmittedV2 (arcProg arcNoFenceTerm)
      (arcEntries arcNoFenceTerm) = true := rfl

theorem arc_admitted :
    concEntriesAdmittedV2 (arcProg arcFenceTerm) (arcEntries arcFenceTerm) =
      true := rfl

theorem arc_valid_entry (preWrite : TerminatorKind) :
    ValidConcurrentEntryArgsV2 (arcProg preWrite)
      (pinnedHarness (fun _ => 0) (syncCm 2) syncArgss) (syncCm 2)
      syncArgss :=
  validConcArgs_intro (entries := arcEntries preWrite) rfl rfl rfl rfl rfl
    rfl rfl rfl rfl

theorem arcMutant_fault_trace :
    traceFault (arcProg arcNoFenceTerm) arcTrace (arcS0 arcNoFenceTerm) =
      some .undefined := rfl

/-- The missing-fence mutant reaches a `FaultKind.undefined` step: thread
`1`'s final write races with thread `0`'s earlier read. -/
theorem arcMutant_reaches_undefined :
    ∃ s, ConcReachesV2 (arcProg arcNoFenceTerm) (arcS0 arcNoFenceTerm) s ∧
      ConcStepV2 (arcProg arcNoFenceTerm) s (.fault .undefined) :=
  traceFault_sound _ .undefined arcTrace _ arcMutant_fault_trace

/-- Negative mutant: dropping `fence(Acquire)` refutes the claim. -/
theorem arcMutant_refuted :
    ¬ ConcurrentClientClaim (arcClient arcNoFenceTerm) :=
  pinned_refuted (arcProg arcNoFenceTerm) (fun _ => 0) (syncCm 2) syncArgss
    concGaps (arcEntries arcNoFenceTerm) arcTrace .undefined
    (arc_valid_entry arcNoFenceTerm) rfl rfl arcMutant_fault_trace

/-- Paired control: with `fence(Acquire)` the same schedule takes every step
without a fault and finishes both threads. This covers one schedule; it is
not a `ConcurrentClientClaim` proof. -/
theorem arc_schedule_completes :
    traceCompletes (arcProg arcFenceTerm) (arcTrace ++ [stepT1])
      (arcS0 arcFenceTerm) = true := rfl

/-! ## 10. `SeqLock` Mutant: Non-Atomic Payload Read -/

/-- Writer of the `SeqLock` mutant model, specialized to one write from
sequence number `0`:

```text
fn seq_write(_1: &Atomic<u8>, _2: &UnsafeCell<u8>) {
  bb0: _3 = Atomic::store(copy _1, const 1_u8, Relaxed) -> bb1
  bb1: _4 = fence(Release) -> bb2
  bb2: _5 = UnsafeCell::get(copy _2) -> bb3
  bb3: (*_5) = const 9_u8;
       _6 = Atomic::store(copy _1, const 2_u8, Release) -> bb4
  bb4: return
}
``` -/
@[expose] noncomputable def seqWriteBody : Body where
  argumentCount := 2
  locals := [.unit, atomTy, cellTy, .unit, .unit, rawTy, .unit]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.atomicStore byteTy)
        [.copy ⟨1, []⟩, byteOp 1, ordRelaxed] ⟨3, []⟩ (some 1)
        .continue_ },
    { statements := []
      terminator := .coreCall .atomicFence [ordRelease] ⟨4, []⟩ (some 2)
        .continue_ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨5, []⟩ (some 3) .continue_ },
    { statements := [.assign ⟨5, [.deref]⟩ (.use (byteOp 9))]
      terminator := .coreCall (.atomicStore byteTy)
        [.copy ⟨1, []⟩, byteOp 2, ordRelease] ⟨6, []⟩ (some 4)
        .continue_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::seqlock_write"

/-- Reader of the `SeqLock` mutant model: the payload is read non-atomically
through the `UnsafeCell` pointer (one attempt, no retry loop):

```text
fn seq_read_na(_1: &Atomic<u8>, _2: &UnsafeCell<u8>) {
  bb0: _3 = Atomic::load(copy _1, Acquire) -> bb1
  bb1: switchInt(copy _3) -> [0: bb2, 2: bb2, otherwise: bb6]
  bb2: _4 = UnsafeCell::get(copy _2) -> bb3
  bb3: _5 = copy (*_4); _6 = fence(Acquire) -> bb4
  bb4: _7 = Atomic::load(copy _1, Relaxed) -> bb5
  bb5: return
  bb6: return
}
``` -/
@[expose] noncomputable def seqReadNaBody : Body where
  argumentCount := 2
  locals :=
    [.unit, atomTy, cellTy, byteTy, rawTy, byteTy, .unit, byteTy]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.atomicLoad byteTy)
        [.copy ⟨1, []⟩, ordAcquire] ⟨3, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .switchInt (.copy ⟨3, []⟩)
        ⟨[(BitVec.ofNat 128 0, 2), (BitVec.ofNat 128 2, 2)], 6⟩ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet byteTy) [.copy ⟨2, []⟩]
        ⟨4, []⟩ (some 3) .continue_ },
    { statements := [.assign ⟨5, []⟩ (.use (.copy ⟨4, [.deref]⟩))]
      terminator := .coreCall .atomicFence [ordAcquire] ⟨6, []⟩ (some 4)
        .continue_ },
    { statements := []
      terminator := .coreCall (.atomicLoad byteTy)
        [.copy ⟨1, []⟩, ordRelaxed] ⟨7, []⟩ (some 5) .continue_ },
    { statements := [], terminator := .return_ },
    { statements := [], terminator := .return_ }]
  identity := "canary::seqlock_read_na"

/-- Thread `0` enters `seqWriteBody`; thread `1` enters `seqReadNaBody`. -/
@[expose] noncomputable def seqProg : Program :=
  mkProg [seqWriteBody, seqReadNaBody]

@[expose] noncomputable def seqEntries : List ConcThreadEntry :=
  [⟨0, seqWriteBody, [atomPtr, cellPtr]⟩,
    ⟨1, seqReadNaBody, [atomPtr, cellPtr]⟩]

@[expose] noncomputable def seqS0 : ConcurrentState :=
  initOr emptyConcState (syncCm 0) seqEntries

/-- Thread `1` loads the even sequence number `0` and takes the payload
pointer; thread `0` marks the sequence odd, fences, and writes the payload;
thread `1` then reads the payload. -/
@[expose] def seqTrace : List ConcChoice :=
  [sel 1 0 tsA tsA, stepT1, stepT1,
    sel 0 0 tsA tsB, stepT0, stepT0, stepT0, stepT1]

@[expose] noncomputable def seqClient : ConcurrentClient :=
  ⟨seqProg, pinnedSpec (fun tid => tid) (syncCm 0) syncArgss concGaps⟩

theorem seqMutant_admitted :
    concEntriesAdmittedV2 seqProg seqEntries = true := rfl

/-- The machine excludes load buffering, so it admits no `aarch64` entry. -/
theorem seq_not_admitted_on_aarch64 :
    concEntriesAdmittedV2
      { seqProg with target := .aarch64UnknownLinuxGnu } seqEntries =
        false := rfl

/-- It admits one target only. -/
theorem only_x86_64_gnu_admitted (t : CaptureTarget)
    (h : concurrentTargetAdmittedV2 t = true) :
    t = .x86_64UnknownLinuxGnu := by
  cases t <;> first | rfl | cases h

theorem seq_valid_entry :
    ValidConcurrentEntryArgsV2 seqProg
      (pinnedHarness (fun tid => tid) (syncCm 0) syncArgss) (syncCm 0)
      syncArgss :=
  validConcArgs_intro (entries := seqEntries) rfl rfl rfl rfl rfl rfl rfl
    rfl rfl

theorem seqMutant_fault_trace :
    traceFault seqProg seqTrace seqS0 = some .undefined := rfl

/-- The `SeqLock` mutant reaches a `FaultKind.undefined` step: thread `1`'s
non-atomic payload read races with thread `0`'s write. -/
theorem seqMutant_reaches_undefined :
    ∃ s, ConcReachesV2 seqProg seqS0 s ∧
      ConcStepV2 seqProg s (.fault .undefined) :=
  traceFault_sound _ .undefined seqTrace _ seqMutant_fault_trace

/-- Negative mutant: the non-atomic payload read refutes the claim. -/
theorem seqMutant_refuted : ¬ ConcurrentClientClaim seqClient :=
  pinned_refuted seqProg (fun tid => tid) (syncCm 0) syncArgss concGaps
    seqEntries seqTrace .undefined seq_valid_entry rfl rfl
    seqMutant_fault_trace

/-- The reference checks still happen before a length panic. Neither that
panic nor copying an empty slice performs a destination write. -/
theorem copy_unequal_no_write (mem : MemoryState) (dst src : PtrVal) :
    let byte := MirTy.int .i8 false
    let args : List (MirTy × Val) :=
      [(.ref .mut (.slice byte), .slicePtr dst 2),
       (.ref .shared (.slice byte), .slicePtr src 1)]
    nonAtomicCoreOpAccesses mem (.sliceCopyFromSlice byte) args =
      .ok (argRefValAccesses mem args) := rfl

theorem copy_empty_no_write (mem : MemoryState) :
    let byte := MirTy.int .i8 false
    let args : List (MirTy × Val) :=
      [(.ref .mut (.slice byte), .slicePtr ⟨none, 1, .isize⟩ 0),
       (.ref .shared (.slice byte), .slicePtr ⟨none, 1, .isize⟩ 0)]
    nonAtomicCoreOpAccesses mem (.sliceCopyFromSlice byte) args =
      .ok (argRefValAccesses mem args) := rfl

/-- A move on a subslice of words reads and writes byte ranges relative
to its base. A failing move only retags the receiver. -/
theorem copy_within_byte_accesses :
    let word := MirTy.int .i16 false
    let usize := MirTy.int .isize false
    let mem : MemoryState :=
      { allocations := [{ allocId := 1, alignLog2 := 1, mutability := .mut
                          bytes := List.replicate 10 (.init 0 none), live := true }]
        nextAllocId := 2 }
    let move := fun (dest : Nat) =>
      nonAtomicCoreOpAccessesTb [] { implicitWrites := false } mem
        (.sliceCopyWithin word) []
        [(.ref .mut (.slice word), .slicePtr ⟨some 1, 2, .isize⟩ 4),
         (.range usize, .range 1 4),
         (usize, .scalar ⟨.isize, false, BitVec.ofNat 128 dest⟩)]
    let retag : List TbMemAccess :=
      [{ kind := .read, allocId := 1, offset := 2, size := 8 }]
    move 0 = .ok ([{ kind := .read, allocId := 1, offset := 4, size := 6 },
                   { kind := .write, allocId := 1, offset := 2, size := 6 }], retag) ∧
    move 2 = .ok ([], retag) :=
  ⟨rfl, rfl⟩

/-- Both references are retagged before the length check. Only the
equal-length case reads and writes through the new loans. -/
theorem copy_from_slice_tb_accesses (mem : MemoryState) :
    let byte := MirTy.int .i8 false
    let copy := fun (n : UInt64) =>
      nonAtomicCoreOpAccessesTb [] { implicitWrites := false } mem
        (.sliceCopyFromSlice byte) []
        [(.ref .mut (.slice byte), .slicePtr ⟨some 1, 3, .isize⟩ 2),
         (.ref .shared (.slice byte), .slicePtr ⟨some 2, 1, .isize⟩ n)]
    let retags := fun (n : Nat) =>
      ([{ kind := .read, allocId := 1, offset := 3, size := 2 },
        { kind := .read, allocId := 2, offset := 1, size := n }] : List TbMemAccess)
    copy 2 = .ok ([{ kind := .read, allocId := 2, offset := 1, size := 2 },
                   { kind := .write, allocId := 1, offset := 3, size := 2 }], retags 2) ∧
    copy 1 = .ok ([], retags 1) :=
  ⟨rfl, rfl⟩

/-- Both queries borrow the whole receiver but read only the tag. -/
theorem option_tag_tb_accesses (mem : MemoryState) :
    let word := MirTy.int .isize false
    let query := fun op =>
      nonAtomicCoreOpAccessesTb [] { implicitWrites := false } mem op []
        [(.ref .shared (.option word), .ptr ⟨some 2, 8, .isize⟩)]
    let read : MemAccess := { kind := .read, allocId := 2, offset := 8, size := 8 }
    let loan : TbMemAccess := { kind := .read, allocId := 2, offset := 8, size := 16 }
    let v2 := fun op => nonAtomicCoreOpAccesses mem op
      [(.ref .shared (.option word), .ptr ⟨some 2, 8, .isize⟩)]
    let full := MemAccess.mk .read 2 8 16
    query (.optionIsSome word) = .ok ([read], [loan]) ∧
    query (.optionIsNone word) = .ok ([read], [loan]) ∧
    v2 (.optionIsSome word) = .ok [full] ∧ v2 (.optionIsNone word) = .ok [full] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Trace a complete call step with a normal return edge. Allocation 1 is
an unrelated indirect local. Allocation 2 carries a protected function
argument. Unwinding out of this frame must touch both. -/
@[expose] noncomputable def sliceCallState (op : CoreCallOp) (dstTy : MirTy)
    (args : List (MirTy × Val)) (unwind : UnwindAction) :
    Program × Body × FrameTb × StateTb :=
  let byte := MirTy.int .i8 false
  let operands := (List.range args.length).map (fun i => Operand.copy ⟨i + 2, []⟩)
  let body : Body :=
    { argumentCount := 0
      locals := dstTy :: .rawPtr .shared byte :: args.map Prod.fst
      tbMeta := { implicitWrites := false }
      basicBlocks := [
        { statements := [], terminator := .coreCall op operands ⟨0, []⟩ (some 1) unwind },
        { statements := [], terminator := .return_ }] }
  let p : Program :=
    { mkProg [body] with
      mirProfileVersion := 3, panicStrategy := .unwind, hasLocalPanicHandler := false }
  let f : FrameTb :=
    { frameId := 1
      frame := { defId := 0, blockIdx := 0, stmtIdx := 0
                 locals := .immediate none :: .indirect ⟨1, 0⟩ ::
                   args.map (fun pair => .immediate (some pair.2)) }
      localTags := .none :: .none :: args.map (fun arg =>
        match arg.2 with
        | .slicePtr ⟨some 3, _, _⟩ _ => TbTagVal.ptrTag (some 4)
        | .slicePtr _ _ => .ptrTag none
        | _ => .none) }
  let st : StateTb :=
    { frames := [f], nextFrameId := 2, nextTag := 5
      allocRootTags := [(1, 1), (2, 2), (3, 4)], memTags := [⟨1, 0, 4⟩]
      mem := { nextAllocId := 4
               allocations :=
                 { allocId := 1, alignLog2 := 3, mutability := .mut
                   bytes := List.replicate 8 (.init 0 (some 3)), live := true } ::
                 [2, 3].map (fun id =>
                   { allocId := id, alignLog2 := 0, mutability := .mut
                     bytes := [.init 0 none], live := true }) }
      tbState := miriInitAllocTree (miriInitAllocTree {
        frames := [{ frameId := 1, protectedTags := [(2, 3)] }]
        allocTrees := [{
          allocId := 2
          tree := [{ tag := 2, parent := none, children := [3] },
                   { tag := 3, parent := some 2, children := [] }]
          segments := [{
            offset := 0, size := 1
            entries := [
              { tag := 2, loc := miriNewAccessed .unique .none },
              { tag := 3, loc := miriNewAccessed .frozen .none }]
          }] }] } 1 1 8) 3 4 1 }
  (p, body, f, st)

/-- Trace the ordinary and synthetic accesses of the call. -/
@[expose] noncomputable def sliceCallTrace (op : CoreCallOp) (dstTy : MirTy)
    (args : List (MirTy × Val)) (unwind : UnwindAction) :
    Except FaultKind (List MemAccess × List TbMemAccess) :=
  let (p, body, f, st) := sliceCallState op dstTy args unwind
  stepAccessesV3Tb p ⟨[]⟩ body f [] st

/-- Drive one thread through the actual concurrent transition. -/
@[expose] noncomputable def sliceStep (p : Program) (st : StateTb) :
    StepResult ConcurrentStateTb TerminalOut :=
  let th := initConcThreadStateTb 0 st.frames
  let s : ConcurrentStateTb :=
    { threads := [th], mem := st.mem, callerMem := st.callerMem
      tbState := st.tbState, nextFrameId := st.nextFrameId, nextTag := st.nextTag
      memTags := st.memTags, allocRootTags := st.allocRootTags
      exposedTags := st.exposedTags, concExtras := syncExtrasWithMem st.mem []
      sGlobalSc := [], futexTable := [] }
  evalNonAtomicConcStepV3Tb p ⟨[]⟩ 0 s th

/-- Observe liveness, stored tags and open frames only if the thread
finished with the expected outcome. -/
@[expose] noncomputable def sliceStepEnd (p : Program) (st : StateTb)
    (expected : TerminalOut → Bool) :
    Option (List Bool × List MemPtrTag × Nat) :=
  match sliceStep p st with
  | .step next =>
    match next.threads with
    | [{ frames := [], status := .finished out, .. }] =>
      if expected out then
        some (next.mem.allocations.map Allocation.live,
          next.memTags, next.tbState.frames.length)
      else none
    | _ => none
  | _ => none

theorem copy_panic_exits_only_on_continue :
    let byte := MirTy.int .i8 false
    let word := MirTy.int .isize false
    let dst : MirTy × Val :=
      (.ref .mut (.slice byte), .slicePtr ⟨none, 1, .isize⟩ 0)
    let src : MirTy × Val :=
      (.ref .shared (.slice byte), .slicePtr ⟨some 3, 0, .isize⟩ 1)
    let move := fun hi =>
      sliceCallTrace (.sliceCopyWithin byte) .unit
        [dst, (.range word, .range 0 hi), (word, .scalar ⟨.isize, false, 0⟩)]
    let copy := sliceCallTrace (.sliceCopyFromSlice byte) .unit [dst, src]
    let free : MemAccess := { kind := .dealloc, allocId := 1, offset := 0, size := 8 }
    let release : TbMemAccess := { kind := .read, allocId := 2, offset := 0, size := 1 }
    let readSrc : TbMemAccess := { kind := .read, allocId := 3, offset := 0, size := 1 }
    move 0 .continue_ = .ok ([], []) ∧
    move 1 .continue_ = .ok ([free], [release]) ∧
    copy .continue_ = .ok ([free], [readSrc, release]) ∧
    copy .terminate = .ok ([], [readSrc]) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Direct termination does not unwind. A propagated panic and a
successful return both release the frame and retire its tagged slot.
Check the successful call and root return separately, to bound the
cost of reducing each step. -/
theorem copy_thread_exit :
    let byte := MirTy.int .i8 false
    let word := MirTy.int .isize false
    let move := fun hi =>
      sliceCallState (.sliceCopyWithin byte) .unit
        [(.ref .mut (.slice byte), .slicePtr ⟨none, 1, .isize⟩ 0),
         (.range word, .range 0 hi), (word, .scalar ⟨.isize, false, 0⟩)]
    let (pu, _, _, su) := move 1 .continue_
    let (pa, _, _, sa) := move 1 .terminate
    let (p, _, f, st) := move 0 .continue_
    let returned := { f.frame with
      blockIdx := 1, locals := .immediate (some .unit) :: f.frame.locals.tail }
    let atReturn := { st with frames := [{ f with frame := returned }] }
    sliceStepEnd pu su (fun | .unwound _ => true | _ => false) =
      some ([false, true, true], [], 0) ∧
    sliceStepEnd pa sa (fun | .aborted _ => true | _ => false) =
      some ([true, true, true], [⟨1, 0, 4⟩], 1) ∧
    (match sliceStep p st with
      | .step next =>
        match next.threads with
        | [{ frames := [cur], status := .active, .. }] =>
          match cur.frame.locals with
          | .immediate (some .unit) :: _ => Nat.beq cur.frame.blockIdx 1
          | _ => false
        | _ => false
      | _ => false) = true ∧
    (match evalStepTbWithState p ⟨[]⟩ 0 atReturn with
     | .done (.returned _, finalState) =>
       some (finalState.mem.allocations.map Allocation.live, finalState.memTags,
         finalState.tbState.frames.length)
     | _ => none) = some ([false, true, true], [], 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The prefix read is separate from the full-slice shared loans.
Different lengths decide equality without reading any element. -/
theorem byte_key_comparison_trace :
    let mem : MemoryState := { allocations := [
      { allocId := 1, alignLog2 := 0, mutability := .shared,
        bytes := [.init 1 none, .init 2 none, .init 1 none] }], nextAllocId := 2 }
    let ty := MirTy.ref .shared (.slice (.int .i8 false))
    let left := (ty, Val.slicePtr ⟨some 1, 0, .isize⟩ 2)
    let right := (ty, Val.slicePtr ⟨some 1, 2, .isize⟩ 1)
    let trace := fun op => nonAtomicCoreOpAccessesTb [] { implicitWrites := true }
      mem (.byteSliceCmp op false) [] [left, right]
    let leftLoan : TbMemAccess := { kind := .read, allocId := 1, offset := 0, size := 2 }
    let rightLoan : TbMemAccess := { kind := .read, allocId := 1, offset := 2, size := 1 }
    trace .cmp = .ok ([.mk .read 1 0 1, .mk .read 1 2 1], [leftLoan, rightLoan]) ∧
    trace .eq = .ok ([], [leftLoan, rightLoan]) :=
  ⟨rfl, rfl⟩

/-- Indexing protects the whole receiver. Only a successful range
index also retags the subview, for both array and slice receivers. -/
theorem page_range_index_accesses :
    let byte := MirTy.int .i8 false
    let p : PtrVal := ⟨some 1, 0, .isize⟩
    let mem : MemoryState :=
      { allocations := [{ allocId := 1, alignLog2 := 0, mutability := .mut,
                          bytes := List.replicate 4 (.init 0 none) }], nextAllocId := 2 }
    let array : MirTy × Val := (.ref .shared (.array byte 4), .ptr p)
    let slice : MirTy × Val := (.ref .shared (.slice byte), .slicePtr p 4)
    let trace := fun receiver stop =>
      nonAtomicCoreOpAccessesTb [] { implicitWrites := false } mem
        (.sliceIndexRange .shared byte) []
        [receiver, (.range (.int .isize false), .range 1 stop)]
    let full := TbMemAccess.mk 1 0 4 .read
    let result := TbMemAccess.mk 1 1 2 .read
    trace array 3 = .ok ([], [full, result]) ∧
    trace array 5 = .ok ([], [full]) ∧
    trace slice 3 = .ok ([], [full, result]) ∧
    trace slice 5 = .ok ([], [full]) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A v2 byte-view parameter validates a two-word slot and the borrowed
bytes. Trace the observations separately even when the caller holds the
slice at a nonzero offset. -/
theorem shared_byte_view_trace :
    let inner := MirTy.ref .shared (.slice (.int .i8 false))
    let ty := MirTy.ref .shared inner
    let bytes := Val.slicePtr ⟨some 2, 1, .isize⟩ 1
    let slot := Val.ptr ⟨some 1, 0, .isize⟩
    let wide := match encodeValV2 profileV2TargetEndian inner bytes with
      | .ok bs => bs
      | .error _ => []
    let mem : AllocByte → MemoryState := fun x =>
      { allocations := [
          { allocId := 1, alignLog2 := 3, mutability := .shared, bytes := wide },
          { allocId := 2, alignLog2 := 0, mutability := .shared,
            bytes := [.uninit, x] }], nextAllocId := 3 }
    let valid := mem (.init 17 none)
    refsValidInMem valid ty slot = true ∧
    refsValidInMem (mem .uninit) ty slot = false ∧
    refValAccesses valid ty slot = [.mk .read 1 0 16, .mk .read 2 1 1] :=
  ⟨rfl, rfl, rfl⟩

/-- An array conversion can return Err. Its unwrap still has a normal
MIR target, but on Err the trace must include the unwind accesses. -/
theorem result_unwrap_call_trace :
    let arr := MirTy.array (.int .i8 false) 1
    let err := MirTy.struct_ ⟨7101, 0, 0, [0]⟩ [.unit]
    let res := MirTy.adtEnum
      { id := 7103, size := 2, alignLog2 := 0
        discrWidth := .isize, discrSigned := true, discriminants := [0, 1]
        tagOffset := 0, tagWidth := .i8, tagSigned := false
        tagValidStart := 0, tagValidEnd := 1, encoding := .direct }
      [.struct_ ⟨7104, 2, 0, [1]⟩ [arr], .struct_ ⟨7105, 2, 0, [1]⟩ [err]]
    let op := CoreCallOp.resultUnwrap arr err
    let failed := [(res, Val.adtVal 1 (.tuple [.tuple [.unit]]))]
    let good := [(res, Val.adtVal 0 (.tuple [.array [.scalar ⟨.i8, false, 7⟩]]))]
    let free : MemAccess := { kind := .dealloc, allocId := 1, offset := 0, size := 8 }
    let release : TbMemAccess := { kind := .read, allocId := 2, offset := 0, size := 1 }
    sliceCallTrace op arr failed .continue_ = .ok ([free], [release]) ∧
    sliceCallTrace op arr failed .terminate = .ok ([], []) ∧
    sliceCallTrace op arr good .continue_ = .ok ([], []) ∧
    (let (p, _, _, st) := sliceCallState op arr failed .continue_
     sliceStepEnd p st (fun | .unwound _ => true | _ => false)) =
      some ([false, true, true], [], 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both zero-width windows and unwrapping an absent last element can
unwind past a normal return edge. The terminating case keeps the frame.
A successful last retags the final element. Unwrap retags that
element at entry and on return. -/
theorem window_and_last_accesses :
    let word := MirTy.int .isize false
    let item := MirTy.ref .shared word
    let slice := MirTy.ref .shared (.slice word)
    let win := MirTy.struct_ ⟨4294967306, 24, 3, [0, 16]⟩
      [slice, .nonZero .isize false]
    let opt := MirTy.adtEnum
      { id := 7300, size := 8, alignLog2 := 3, discrWidth := .isize,
        discrSigned := true, discriminants := [0, 1], tagOffset := 0,
        tagWidth := .isize, tagSigned := false, tagValidStart := 0,
        tagValidEnd := 18446744073709551615, encoding := .niche 1 0 0 0 }
      [.struct_ ⟨7301, 8, 3, []⟩ [], .struct_ ⟨7302, 8, 3, [0]⟩ [item]]
    let empty : MirTy × Val := (slice, .slicePtr ⟨none, 8, .isize⟩ 0)
    let zero := sliceCallTrace .sliceWindows win [empty, (word, .scalar ⟨.isize, false, 0⟩)]
    let unwrap := sliceCallTrace (.optionUnwrap item) item [(opt, .adtVal 0 (.tuple []))]
    let free : MemAccess := { kind := .dealloc, allocId := 1, offset := 0, size := 8 }
    let release : TbMemAccess := { kind := .read, allocId := 2, offset := 0, size := 1 }
    let mem : MemoryState :=
      { allocations := [{ allocId := 1, alignLog2 := 3, mutability := .shared
                          bytes := List.replicate 16 (.init 0 none) }]
        nextAllocId := 2 }
    let trace := fun op args =>
      nonAtomicCoreOpAccessesTb [] { implicitWrites := false } mem op [] args
    let input : MirTy × Val := (slice, .slicePtr ⟨some 1, 0, .isize⟩ 2)
    let last := Val.ptr ⟨some 1, 8, .isize⟩
    let read : TbMemAccess := { kind := .read, allocId := 1, offset := 0, size := 16 }
    let tail : TbMemAccess := { kind := .read, allocId := 1, offset := 8, size := 8 }
    zero .continue_ = .ok ([free], [release]) ∧
    zero .terminate = .ok ([], []) ∧
    unwrap .continue_ = .ok ([free], [release]) ∧
    trace .sliceWindows [input, (word, .scalar ⟨.isize, false, 1⟩)] = .ok ([], [read, read]) ∧
    trace (.sliceLast word) [input] = .ok ([], [read, tail]) ∧
    trace (.optionUnwrap item) [(opt, .adtVal 1 (.tuple [last]))] =
      .ok ([], [tail, tail]) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The mixed pointee has a byte at field offset one and an opaque
cell at offset zero. Validate the byte through a reference slot and
in each slice element. Uninitialized cell contents remain unobserved. -/
theorem page_unwrap_mixed_slot_accesses :
    let byte := MirTy.int .i8 false
    let pair := MirTy.struct_ ⟨23, 2, 0, [1, 0]⟩ [byte, .unsafeCell byte]
    let inner := MirTy.ref .shared pair
    let ty := MirTy.ref .shared inner
    let p : PtrVal := ⟨some 2, 1, .isize⟩
    let slot := Val.ptr ⟨some 1, 0, .isize⟩
    let encoded := match encodeValV2 profileV2TargetEndian inner (.ptr p) with
      | .ok bs => bs
      | .error _ => []
    let mem : AllocByte → MemoryState := fun x =>
      { allocations := [
          { allocId := 1, alignLog2 := 3, mutability := .shared, bytes := encoded },
          { allocId := 2, alignLog2 := 0, mutability := .shared,
            bytes := [.uninit, .uninit, x, .uninit, .init 5 none] }], nextAllocId := 3 }
    let valid := mem (.init 4 none)
    let slice := MirTy.ref .shared (.slice pair)
    let run := fun t v => nonAtomicCoreOpAccesses valid (.optionUnwrap t)
      [(.option t, .optionVal (some v))]
    refsValidInMem valid ty slot = true ∧
    refsValidInMem (mem .uninit) ty slot = false ∧
    refsValidInMem valid slice (.slicePtr p 2) = true ∧
    refsValidInMem (mem .uninit) slice (.slicePtr p 2) = false ∧
    run ty slot = .ok [.mk .read 1 0 8, .mk .read 2 2 1] ∧
    run slice (.slicePtr p 2) = .ok [.mk .read 2 2 1, .mk .read 2 4 1] ∧
    run slice (.slicePtr p 0) = .ok [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Unwrapping a shared reference to a reference slot reads the pointer
and the integer it designates. None reads neither one. -/
theorem page_unwrap_slot_accesses :
    let inner := MirTy.ref .shared (.int .i32 false)
    let ty := MirTy.ref .shared inner
    let word := Val.ptr ⟨some 2, 4, .isize⟩
    let slot := Val.ptr ⟨some 1, 0, .isize⟩
    let encoded := match encodeValV2 profileV2TargetEndian inner word with
      | .ok bs => bs
      | .error _ => []
    let mem := fun x =>
      { allocations := [
          { allocId := 1, alignLog2 := 3, mutability := .shared, bytes := encoded },
          { allocId := 2, alignLog2 := 2, mutability := .shared,
            bytes := [.uninit, .uninit, .uninit, .uninit, .init 1 none,
                      .init 2 none, .init 3 none, x] }], nextAllocId := 3 : MemoryState }
    let valid := mem (.init 4 none)
    let run := fun v => nonAtomicCoreOpAccesses valid (.optionUnwrap ty)
      [(.option ty, .optionVal v)]
    refsValidInMem valid ty slot = true ∧
    refsValidInMem (mem .uninit) ty slot = false ∧
    run (some slot) = .ok [.mk .read 1 0 8, .mk .read 2 4 4] ∧
    run none = .ok [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both unwrap representations validate the references in Some. Neither
the absent payload nor inactive variants contribute reads. -/
theorem page_unwrap_validation_accesses (mem : MemoryState) :
    let view := MirTy.ref .shared (.slice (.int .i8 false))
    let a := Val.slicePtr ⟨some 1, 2, .isize⟩ 3
    let b := Val.slicePtr ⟨some 2, 5, .isize⟩ 7
    let pair := MirTy.struct_ ⟨13, 32, 3, [0, 16]⟩ [view, view]
    let opt := MirTy.adtEnum
      ⟨15, 16, 3, .isize, true, [0, 1], 0, .isize, false, 0,
        18446744073709551615, .niche 1 0 0 0⟩
      [.struct_ ⟨16, 16, 3, []⟩ [], .struct_ ⟨17, 16, 3, [0]⟩ [view]]
    let trace := fun inner t v =>
      nonAtomicCoreOpAccesses mem (.optionUnwrap inner) [(t, v)]
    let read := MemAccess.mk .read 1 2 3
    let someView := Val.adtVal 1 (.tuple [a])
    let absent := Val.adtVal 0 (.tuple [])
    trace pair (.option pair) (.optionVal (some (.tuple [a, b]))) =
      .ok [read, MemAccess.mk .read 2 5 7] ∧
    trace pair (.option pair) (.optionVal none) = .ok [] ∧
    trace view opt someView = .ok [read] ∧
    trace view opt absent = .ok [] ∧
    trace opt (.option opt) (.optionVal (some someView)) = .ok [read] ∧
    trace opt (.option opt) (.optionVal (some absent)) = .ok [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Unwrapping a borrowed slice retags the view, including inside an
iterator pair. None has no return access. -/
theorem page_unwrap_accesses (mem : MemoryState) :
    let word := MirTy.int .isize false
    let view := MirTy.ref .shared (.slice (.int .i8 false))
    let data := Val.slicePtr ⟨some 1, 2, .isize⟩ 3
    let opt := MirTy.adtEnum
      ⟨15, 16, 3, .isize, true, [0, 1], 0, .isize, false, 0,
        18446744073709551615, .niche 1 0 0 0⟩
      [.struct_ ⟨16, 16, 3, []⟩ [], .struct_ ⟨17, 16, 3, [0]⟩ [view]]
    let pair := MirTy.tuple [word, view]
    let value := Val.tuple [.scalar ⟨.isize, false, 4⟩, data]
    let trace := fun inner t v =>
      nonAtomicCoreOpAccessesTb [] { implicitWrites := false } mem
        (.optionUnwrap inner) [] [(t, v)]
    let read : TbMemAccess := { kind := .read, allocId := 1, offset := 2, size := 3 }
    let mutable := MirTy.ref .mut (.slice (.int .i8 false))
    let unique := nonAtomicCoreOpAccessesTb [] { implicitWrites := true } mem
      (.optionUnwrap mutable) [] [(.option mutable, .optionVal (some data))]
    let write : TbMemAccess := { read with kind := .write }
    trace view opt (.adtVal 1 (.tuple [data])) = .ok ([], [read, read]) ∧
    trace view opt (.adtVal 0 (.tuple [])) = .ok ([], []) ∧
    trace pair (.option pair) (.optionVal (some value)) = .ok ([], [read, read]) ∧
    trace pair (.option pair) (.optionVal none) = .ok ([], []) ∧
    unique = .ok ([], [write, read]) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Reading a window inspects both the slice and its nonzero width.
Advancing borrows the yielded prefix and the remaining tail, then
writes only the slice. A short tail stays unchanged. -/
theorem window_cursor_tb_accesses :
    let usize := MirTy.int .isize false
    let win := MirTy.struct_ ⟨4294967306, 24, 3, [0, 16]⟩
      [.ref .shared (.slice usize), .nonZero .isize false]
    let word := fun (n : UInt8) => AllocByte.init n none :: List.replicate 7 (.init 0 none)
    let mem (n : UInt8) : MemoryState :=
      { allocations := [
          { allocId := 1, alignLog2 := 3, mutability := .mut
            bytes := List.replicate 8 (.init 0 (some 2)) ++ word n ++ word 2 },
          { allocId := 2, alignLog2 := 3, mutability := .shared
            bytes := List.replicate 16 (.init 0 none) }]
        nextAllocId := 3 }
    let advance (n : UInt8) :=
      nonAtomicCoreOpAccessesTb [] { implicitWrites := false } (mem n) .sliceNext []
        [(.ref .mut win, .ptr ⟨some 1, 0, .isize⟩)]
    let tags : List TbMemAccess :=
      [{ kind := .read, allocId := 1, offset := 0, size := 24 }]
    let readAll : MemAccess := { kind := .read, allocId := 1, offset := 0, size := 24 }
    advance 2 = .ok ([readAll,
      { kind := .write, allocId := 1, offset := 0, size := 16 }], tags ++
      [{ kind := .read, allocId := 2, offset := 0, size := 16 },
       { kind := .read, allocId := 2, offset := 8, size := 8 }]) ∧
    advance 1 = .ok ([readAll], tags) :=
  ⟨rfl, rfl⟩

/-- Branching on a present slice retags the input and the view in
Continue. None carries no data. -/
theorem slice_option_branch_accesses (mem : MemoryState) :
    let slice := MirTy.ref .shared (.slice (.int .i8 false))
    let opt := MirTy.adtEnum
      ⟨11, 16, 3, .isize, true, [0, 1], 0, .isize, false, 0,
        18446744073709551615, .niche 1 0 0 0⟩
      [.struct_ ⟨12, 16, 3, []⟩ [], .struct_ ⟨13, 16, 3, [0]⟩ [slice]]
    let branch := fun v =>
      nonAtomicCoreOpAccessesTb [] { implicitWrites := false } mem
        (.tryBranchOption slice) [] [(opt, v)]
    let view := Val.slicePtr ⟨some 2, 1, .isize⟩ 3
    let read : TbMemAccess := { kind := .read, allocId := 2, offset := 1, size := 3 }
    branch (.adtVal 1 (.tuple [view])) = .ok ([], [read, read]) ∧
    branch (.adtVal 0 (.tuple [])) = .ok ([], []) :=
  ⟨rfl, rfl⟩

/-- A page handle can contain both a vector and a borrowed view.
Check the nested view on Ok and the scalar residual on Err. -/
theorem page_result_branch_accesses (mem : MemoryState) :
    let byte := MirTy.int .i8 false
    let word := MirTy.int .isize false
    let page := MirTy.struct_ ⟨14, 40, 3, [0, 24]⟩ [.vec byte, .ref .shared (.slice byte)]
    let result := fun err => MirTy.adtEnum
      ⟨15, 48, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
      [.struct_ ⟨16, 48, 3, [8]⟩ [page], .struct_ ⟨17, 48, 3, [8]⟩ [err]]
    let branch := fun err v =>
      nonAtomicCoreOpAccessesTb [] { implicitWrites := false } mem
        (.tryBranchResult page err) [] [(result err, v)]
    let view := Val.slicePtr ⟨some 2, 1, .isize⟩ 3
    let owned := Val.vec ⟨none, 1, .isize⟩ 0 0
    let read : TbMemAccess := { kind := .read, allocId := 2, offset := 1, size := 3 }
    let ok := Val.adtVal 0 (.tuple [.tuple [owned, view]])
    branch word ok = .ok ([], [read, read]) ∧
    branch (.int .i32 false) ok = .ok ([], [read, read]) ∧
    branch word (.adtVal 1 (.tuple [.scalar ⟨.isize, false, 1⟩])) = .ok ([], []) :=
  ⟨rfl, rfl, rfl⟩

/-- A borrowed Ok without a buffer owner still has an entry and a
return loan. Only Ok validates the borrowed byte in Profile v2. -/
theorem page_shared_result_accesses (mem : MemoryState) :
    let ty := MirTy.ref .shared (.int .i8 false)
    let err := MirTy.opaquePanicLocation
    let src := MirTy.adtEnum
      ⟨15, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
      [.struct_ ⟨16, 16, 3, [8]⟩ [ty], .struct_ ⟨17, 16, 3, [8]⟩ [err]]
    let op := CoreCallOp.tryBranchResult ty err
    let ok := [(src, Val.adtVal 0 (.tuple [.ptr ⟨some 2, 1, .isize⟩]))]
    let bad := [(src, Val.adtVal 1 (.tuple [.ptr ⟨some 0, 7, .isize⟩]))]
    let tm : TbTypeMeta := { localFacts := [] }
    let tb := fun xs => nonAtomicCoreOpAccessesTb [] tm mem op [] xs
    let tag := TbMemAccess.mk 2 1 1 .read
    let view := MirTy.struct_ ⟨18, 8, 3, [0]⟩ [ty]
    let wrapped := MirTy.adtEnum
      ⟨19, 16, 3, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
      [.struct_ ⟨20, 16, 3, [8]⟩ [view], .struct_ ⟨21, 16, 3, [8]⟩ [err]]
    let branch := fun v => nonAtomicCoreOpAccessesTb [] tm mem
      (.tryBranchResult view err) [] [(wrapped, v)]
    branch (.adtVal 0 (.tuple [.tuple [.ptr ⟨some 2, 1, .isize⟩]])) = .ok ([], [tag, tag]) ∧
    branch (.adtVal 1 (.tuple [.ptr ⟨some 0, 7, .isize⟩])) = .ok ([], []) ∧
    nonAtomicCoreOpAccesses mem op ok = .ok [MemAccess.mk .read 2 1 1] ∧
    nonAtomicCoreOpAccesses mem op bad = .ok [] ∧
    tb ok = .ok ([], [tag, tag]) ∧ tb bad = .ok ([], []) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A nonempty str reaches the same byte range before and after
as_bytes, without reading the prefix or the rest of the allocation. -/
theorem page_str_as_bytes_accesses (mem : MemoryState) :
    let arg := (MirTy.ref .shared .str, Val.slicePtr ⟨some 1, 2, .isize⟩ 3)
    let read := MemAccess.mk .read 1 2 3
    let tag : TbMemAccess := { kind := .read, allocId := 1, offset := 2, size := 3 }
    nonAtomicCoreOpAccesses mem .strAsBytes [arg] = .ok [read] ∧
    nonAtomicCoreOpAccessesTb [] { implicitWrites := false } mem .strAsBytes
      [] [arg] = .ok ([], [tag, tag]) :=
  ⟨rfl, rfl⟩

/-! ## 11. Functions That Only the Sequential Machine Covers -/

/-- A function with parameters of the types `args` and variables of the types
`vars` that runs `stmts` and `term` and then returns from block 1. -/
@[expose] noncomputable def stepBody (args vars : List MirTy)
    (stmts : List StatementKind) (term : TerminatorKind) : Body where
  argumentCount := args.length
  locals := .unit :: (args ++ vars)
  basicBlocks := [{ statements := stmts, terminator := term },
    { statements := [], terminator := .return_ }]
  identity := "canary::step"

/-- Return `true` when a thread may run `body`. -/
@[expose] noncomputable def concurrentAdmits (body : Body) : Bool :=
  concEntryBodyAdmittedV2 (mkProg [body]) body

/-- Return `true` when the sequential machine takes the first step of `body`,
called with `vals`. -/
@[expose] noncomputable def sequentialSteps (cm : CallerMemory) (body : Body)
    (vals : List Val) : Bool :=
  let s := initOr emptyConcState cm [⟨0, body, vals⟩]
  match s.threads with
  | [th] =>
    match evalStepV2 (mkProg [body])
        { frames := th.frames, callerMem := s.callerMem, mem := s.mem } with
    | .step _ => true
    | _ => false
  | _ => false

/-- `_2 = &((_1 as Some).0)` for `_1: Option<ty>`. -/
@[expose] noncomputable def borrowPayloadBody (ty : MirTy) : Body :=
  stepBody [.option ty] [.ref .shared ty]
    [.assign ⟨2, []⟩ (.ref .shared ⟨1, [.downcast 1, .field 0 ty]⟩)] (.goto 1)

/-- A borrow of the payload of a local `Option<&u8>` puts the `Option` in
memory. Only the sequential machine does that. Both machines borrow the payload
of an `Option<u8>`. -/
theorem borrowed_optional_reference_rejected :
    let body := borrowPayloadBody shrByteTy
    sequentialSteps (syncCm 0) body [.optionVal (some cellPtr)] = true ∧
    concurrentAdmits body = false ∧
    concurrentAdmits (borrowPayloadBody byteTy) = true :=
  ⟨rfl, rfl, rfl⟩

/-- `_1 = op()` for `_1: ty`. -/
@[expose] noncomputable def nullaryBody (op : CoreCallOp) (ty : MirTy) : Body :=
  stepBody [] [ty] [] (.coreCall op [] ⟨1, []⟩ (some 1) .continue_)

/-- Only the sequential machine gives an `Option<&u8>` a size or takes its bytes
from `core::mem::zeroed`. Both machines have the size of a `&u8`. -/
theorem size_of_optional_reference_rejected :
    let ty : MirTy := .option shrByteTy
    let size := nullaryBody (.memSizeOf ty) (.int .isize false)
    let zeroed := nullaryBody (.memZeroed ty) ty
    sequentialSteps ⟨[]⟩ size [] = true ∧ concurrentAdmits size = false ∧
    sequentialSteps ⟨[]⟩ zeroed [] = true ∧ concurrentAdmits zeroed = false ∧
    concurrentAdmits
      (nullaryBody (.memSizeOf shrByteTy) (.int .isize false)) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `((*_1) as Some).0` for `_1: &Option<bool>`. -/
@[expose] def boolPayload : Place :=
  ⟨1, [.deref, .downcast 1, .field 0 .bool]⟩

/-- Only the sequential machine reads or borrows the payload of an
`Option<bool>` in memory, in whatever statement or terminator. Both machines
read the payload of a local `Option<bool>` that never is in memory. A borrow
puts the local there, even if it comes after the use. A move of another field
leaves a tuple that holds one where it is, but not a struct. -/
theorem bool_payload_in_memory_rejected :
    let opt : MirTy := .option .bool
    let value : Operand := .copy boolPayload
    let stmt (stmt : StatementKind) :=
      stepBody [.ref .shared opt] [.bool] [stmt] (.goto 1)
    let term (term : TerminatorKind) :=
      stepBody [.ref .shared opt] [.bool] [] term
    let read := stmt (.assign ⟨2, []⟩ (.use value))
    let inLocal (ty view : MirTy) (payload : List ProjectionElem)
        (stmts : List StatementKind) :=
      concurrentAdmits (stepBody [ty] [.bool, view, byteTy]
        (stmts ++ [.assign ⟨2, []⟩ (.use (.copy ⟨1, payload⟩))]) (.goto 1))
    let some_ : List ProjectionElem := [.downcast 1, .field 0 .bool]
    let use_ : StatementKind := .assign ⟨2, []⟩ (.use (.copy ⟨1, some_⟩))
    let borrow : StatementKind := .assign ⟨3, []⟩ (.ref .shared ⟨1, []⟩)
    let pair : MirTy := .struct_ ⟨7010, 2, 0, [0, 1]⟩ [byteTy, opt]
    let moved : StatementKind :=
      .assign ⟨4, []⟩ (.use (.move ⟨1, [.field 0 byteTy]⟩))
    sequentialSteps (syncCm 0) read [cellPtr] = true ∧
    concurrentAdmits read = false ∧
    [read, stmt (.assign ⟨2, []⟩ (.ref .shared boolPayload)),
      stmt (.assign ⟨2, []⟩ (.binaryOp .eq (.constant ⟨.bool, .scalar 0⟩) value)),
      stmt (.placeMention boolPayload), stmt (.intrinsicAssume value),
      term (.switchInt value ⟨[(0, 1)], 1⟩),
      term (.assert value true .overflowNeg 1 .continue_),
      term (.call 0 [value] ⟨2, []⟩ (some 1) .continue_),
      term (.callNe 0 [value] ⟨2, []⟩ (some 1) .continue_),
      term (.coreCall (.atomicStore .bool) [value] ⟨2, []⟩ (some 1) .continue_),
      term (.osSync .futexWait [value] ⟨2, []⟩ (some 1) .continue_)].all
        bodyUsesVariantOnlySequentialV2 = true ∧
    inLocal opt (.ref .shared opt) some_ [] = true ∧
    [[borrow, use_], [use_, borrow]].all (fun stmts =>
      !concurrentAdmits (stepBody [opt] [.bool, .ref .shared opt] stmts (.goto 1))) = true ∧
    inLocal (.tuple [byteTy, opt]) .bool (.field 1 opt :: some_) [moved] = true ∧
    inLocal pair .bool (.field 1 opt :: some_) [] = true ∧
    inLocal pair .bool (.field 1 opt :: some_) [moved] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `enum Msg { Quit, Pair(u8, u8) }`. -/
@[expose] noncomputable def msgTy : MirTy :=
  .adtEnum ⟨7020, 3, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨7021, 3, 0, []⟩ [], .struct_ ⟨7022, 3, 0, [1, 2]⟩ [byteTy, byteTy]]

/-- Only the sequential machine moves one of several fields out of a variant, or
moves out of a variant of an enum in memory. Both machines move the only field
out of a variant of a local. -/
theorem moved_variant_rejected :
    let body (ty : MirTy) (stmts : List StatementKind) (field : ProjectionElem)
        (variant : Nat) :=
      stepBody [ty] [.ref .shared ty, byteTy]
        (stmts ++ [.assign ⟨3, []⟩ (.use (.move ⟨1, [.downcast variant, field]⟩))])
        (.goto 1)
    let borrow : StatementKind := .assign ⟨2, []⟩ (.ref .shared ⟨1, []⟩)
    let pair := body msgTy [] (.field 1 byteTy) 1
    let byte : Val := .scalar ⟨.i8, false, 7⟩
    sequentialSteps ⟨[]⟩ pair [.adtVal 1 (.tuple [byte, byte])] = true ∧
    concurrentAdmits pair = false ∧
    concurrentAdmits (body resultByteTy [] (.field 0 byteTy) 0) = true ∧
    concurrentAdmits (body resultByteTy [borrow] (.field 0 byteTy) 0) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `enum Pick { A(Option<bool>), B(u8, Option<()>) }`. -/
@[expose] noncomputable def pickTy : MirTy :=
  .adtEnum ⟨7030, 3, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨7031, 3, 0, [1]⟩ [.option .bool],
      .struct_ ⟨7032, 3, 0, [1, 2]⟩ [byteTy, .option .unit]]

/-- What the sequential machine finds within `n` steps of `body`, called with
`vals`. -/
@[expose] noncomputable def sequentialFault (n : Nat) (cm : CallerMemory)
    (body : Body) (vals : List Val) : Option FaultKind :=
  let s := initOr emptyConcState cm [⟨0, body, vals⟩]
  let rec go : Nat → State → Option FaultKind
    | 0, _ => none
    | n + 1, s =>
      match evalStepV2 (mkProg [body]) s with
      | .step s => go n s
      | .fault kind => some kind
      | .done _ => none
  match s.threads with
  | [th] => go n { frames := th.frames, callerMem := s.callerMem, mem := s.mem }
  | _ => none

/-- The check goes by the places in a body. So it also refuses three programs in
which `pick` is an `A` and a use of `((pick as B).1 as Some).0` is undefined
before the machine needs a list of memory accesses for it. -/
theorem wrong_variant_rejected :
    let payload : List ProjectionElem :=
      [.downcast 1, .field 1 (.option .unit), .downcast 1, .field 0 .unit]
    let use_ (place : Place) : StatementKind := .assign ⟨2, []⟩ (.use (.copy place))
    let borrow (place : Place) : StatementKind := .assign ⟨3, []⟩ (.ref .shared place)
    let view (ty : MirTy) : MirTy := .ref .shared ty
    let a : Val := .adtVal 0 (.tuple [.optionVal (some (.bool true))])
    let cm : CallerMemory :=
      ⟨[{ allocId := 1, alignLog2 := 0, mutability := .mut,
          bytes := [.init 0 none, .init 1 none, .init 0 none] }]⟩
    let behind := stepBody [.ref .mut pickTy] [.unit, view .unit]
      [borrow ⟨1, .deref :: payload⟩] (.goto 1)
    let twice := stepBody [pickTy] [.unit, view pickTy]
      [borrow ⟨1, []⟩, use_ ⟨1, payload⟩, use_ ⟨1, payload⟩] (.goto 1)
    let moved := stepBody [pickTy] [.unit, view .unit]
      [borrow ⟨1, payload⟩, .assign ⟨2, []⟩ (.use (.move ⟨1, payload⟩))] (.goto 1)
    [behind, twice, moved].all (fun body => !concurrentAdmits body) = true ∧
    sequentialFault 9 cm behind [cellPtr] = some .undefined ∧
    sequentialFault 9 ⟨[]⟩ twice [a] = some .undefined ∧
    sequentialFault 9 ⟨[]⟩ moved [a] = some .undefined :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The sequential machine borrows a wide reference in an enum mutably where the
reference's data pointer is the tag, because a reference is never null. The
concurrent machine has no value of `enum Slot<'a> { Empty, Full(&'a [u8]) }`. It
has the borrowed range enums (`isBorrowedRangeEnum`), but no such borrow. -/
theorem mutable_borrow_of_tag_rejected :
    let bytes : MirTy := .ref .shared (.slice byteTy)
    let layout (untagged : Nat) (discriminants : List Nat) : AdtEnumLayout :=
      { id := 7020, size := 16, alignLog2 := 3, discrWidth := .isize
        discrSigned := true, discriminants, tagOffset := 0
        tagWidth := .isize, tagSigned := false, tagValidStart := 0
        tagValidEnd := 18446744073709551615
        encoding := .niche untagged 0 0 0 }
    let empty : MirTy := .struct_ ⟨7021, 16, 3, []⟩ []
    let full : MirTy := .struct_ ⟨7022, 16, 3, [0]⟩ [bytes]
    let slot : MirTy := .adtEnum (layout 1 [0, 1]) [empty, full]
    let range : MirTy := .adtEnum (layout 3 [0, 1, 2, 3]) [empty, empty, full, full]
    let borrow (ty : MirTy) (variant : Nat) (reqMut : Mutability) :=
      stepBody [ty] [.ref reqMut bytes]
        [.assign ⟨2, []⟩
          (.ref reqMut ⟨1, [.downcast variant, .field 0 bytes]⟩)] (.goto 1)
    let view : List Val := [.adtVal 1 (.tuple [.slicePtr ⟨some 1, 0, .isize⟩ 1])]
    sequentialSteps (syncCm 0) (borrow slot 1 .mut) view = true ∧
    concurrentAdmits (borrow slot 1 .shared) = false ∧
    concurrentAdmits (borrow range 3 .shared) = true ∧
    concurrentAdmits (borrow range 3 .mut) = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A `!=` of slice iterators. The concurrent machine takes the call of `==`
with the step of the sequential machine, which lets a function take an iterator.
It admits the same program with an ordinary struct in place of the iterator. -/
theorem inequality_of_iterators_rejected :
    let state (id : Nat) : MirTy :=
      .struct_ ⟨id, 16, 3, [0]⟩ [.ref .shared (.slice byteTy)]
    let eq (id : Nat) : Body :=
      { argumentCount := 2, locals := [.bool, state id, state id]
        basicBlocks := [
          { statements := [.assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 1⟩))]
            terminator := .return_ }]
        identity := "canary::eq" }
    let ne (id : Nat) : Body := stepBody [state id, state id] [.bool] []
      (.callNe 1 [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨3, []⟩ (some 1) .continue_)
    let admits (id : Nat) : Bool :=
      concEntryBodyAdmittedV2 (mkProg [ne id, eq id]) (ne id)
    let slice : Val := .tuple [.slicePtr ⟨some 1, 0, .isize⟩ 1]
    (let s := initOr emptyConcState (syncCm 0) [⟨0, ne 4294967296, [slice, slice]⟩]
     match s.threads with
     | [th] =>
       match evalStepV2 (mkProg [ne 4294967296, eq 4294967296])
           { frames := th.frames, callerMem := s.callerMem, mem := s.mem } with
       | .step _ => true
       | _ => false
     | _ => false) = true ∧
    admits 4294967296 = false ∧
    admits 1 = true :=
  ⟨rfl, rfl, rfl⟩

/-! ## 12. Reads Through a Variant of an Enum -/

/-- `enum Pair { Both(u8, u8), Neither }` with a direct `u8` tag at offset `0`.
-/
@[expose] noncomputable def pairTy : MirTy :=
  .adtEnum ⟨7050, 3, 0, .isize, true, [0, 1], 0, .i8, false, 0, 1, .direct⟩
    [.struct_ ⟨7051, 3, 0, [1, 2]⟩ [byteTy, byteTy],
     .struct_ ⟨7052, 3, 0, []⟩ []]

/-- The place of field `i` of `Pair::Both`. -/
@[expose] noncomputable def bothField (i : Nat) : List ProjectionElem :=
  [.downcast 0, .field i byteTy]

/-- Caller memory with `Pair::Both(first, 5)` in allocation `1` and an atomic
word, initially `0`, in allocation `2`. -/
@[expose] noncomputable def pairCm (first : AllocByte) : CallerMemory :=
  ⟨[{ allocId := 1, alignLog2 := 0, mutability := .mut
      bytes := [.init 0 none, first, .init 5 none] },
    { allocId := 2, alignLog2 := 0, mutability := .mut
      bytes := [.init 0 none] }]⟩

/-- The accesses of a read of field `i` of a `Pair::Both`, behind a pointer and
in the second field of a struct that a local holds in memory. -/
@[expose] noncomputable def bothFieldAccesses (first : AllocByte) (i : Nat) :
    List MemAccess × List MemAccess :=
  let holder : MirTy := .struct_ ⟨7053, 6, 0, [0, 3]⟩ [pairTy, pairTy]
  let bytes := [.uninit, .uninit, .uninit, .init 0 none, first, .init 5 none]
  let mem : MemoryState :=
    { nextAllocId := 4
      allocations :=
        [{ allocId := 3, alignLog2 := 0, mutability := .mut, bytes }] }
  (placeReadAccesses [.unit, .rawPtr .mut pairTy]
     [.immediate none, .immediate (some cellPtr)]
     (entryMemoryWithCaller (pairCm first)) ⟨1, .deref :: bothField i⟩,
   placeReadAccesses [.unit, holder] [.immediate none, .indirect ⟨3, 0⟩] mem
     ⟨1, .field 1 pairTy :: bothField i⟩)

/-- A read of a field of a variant is an access to the bytes of the field, and
not to the tag or to the other field. The read of a field of another variant
faults, so it needs no access. -/
theorem variant_read_accesses :
    let read (allocId offset : Nat) := [MemAccess.mk .read allocId offset 1]
    bothFieldAccesses (.init 4 none) 0 = (read 1 1, read 3 4) ∧
    bothFieldAccesses (.init 4 none) 1 = (read 1 2, read 3 5) ∧
    placeReadAccesses [.unit, .rawPtr .mut pairTy]
      [.immediate none, .immediate (some cellPtr)]
      (entryMemoryWithCaller (pairCm (.init 4 none)))
      ⟨1, [.deref, .downcast 1, .field 0 byteTy]⟩ = [] :=
  ⟨rfl, rfl, rfl⟩

/-- A function that shows its argument to another thread after it has looked at
the variant. It reads the field before that if `early`, and after it otherwise.
A `match` with a guard that does the store has the second order.

```text
fn publish(_1: &Atomic<u8>, _2: &UnsafeCell<Pair>) {
  bb0: _3 = UnsafeCell::get(copy _2) -> bb1
  bb1: _4 = discriminant((*_3)); switchInt(copy _4) -> [0: bb2, otherwise: bb4]
  bb2: [_6 = copy (((*_3) as Both).1: u8)];              // if `early`
       _5 = Atomic::store(copy _1, const 1_u8, Release) -> bb3
  bb3: [_6 = copy (((*_3) as Both).1: u8)]; goto -> bb4  // if not
  bb4: return
}
``` -/
@[expose] noncomputable def publishBody (early : Bool) : Body :=
  let read : StatementKind :=
    .assign ⟨6, []⟩ (.use (.copy ⟨3, .deref :: bothField 1⟩))
  { argumentCount := 2
    locals := [.unit, atomTy, .ref .shared (.unsafeCell pairTy),
      .rawPtr .mut pairTy, .int .isize true, .unit, byteTy]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.unsafeCellGet pairTy) [.copy ⟨2, []⟩]
          ⟨3, []⟩ (some 1) .continue_ },
      { statements := [.assign ⟨4, []⟩ (.discriminant ⟨3, [.deref]⟩)]
        terminator := .switchInt (.copy ⟨4, []⟩)
          ⟨[(BitVec.ofNat 128 0, 2)], 4⟩ },
      { statements := if early then [read] else []
        terminator := .coreCall (.atomicStore byteTy)
          [.copy ⟨1, []⟩, byteOp 1, ordRelease] ⟨5, []⟩ (some 3) .continue_ },
      { statements := if early then [] else [read], terminator := .goto 4 },
      { statements := [], terminator := .return_ }]
    identity := "canary::publish" }

/-- ```text
fn replace_if_published(_1: &Atomic<u8>, _2: &UnsafeCell<Pair>) {
  bb0: _3 = UnsafeCell::get(copy _2) -> bb1
  bb1: _4 = Atomic::load(copy _1, Acquire) -> bb2
  bb2: switchInt(copy _4) -> [0: bb4, otherwise: bb3]
  bb3: (*_3) = Pair::Both(const 8_u8, const 9_u8); goto -> bb4
  bb4: return
}
``` -/
@[expose] noncomputable def replaceBody : Body where
  argumentCount := 2
  locals := [.unit, atomTy, .ref .shared (.unsafeCell pairTy),
    .rawPtr .mut pairTy, byteTy]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.unsafeCellGet pairTy) [.copy ⟨2, []⟩]
        ⟨3, []⟩ (some 1) .continue_ },
    { statements := []
      terminator := .coreCall (.atomicLoad byteTy)
        [.copy ⟨1, []⟩, ordAcquire] ⟨4, []⟩ (some 2) .continue_ },
    { statements := []
      terminator := .switchInt (.copy ⟨4, []⟩)
        ⟨[(BitVec.ofNat 128 0, 4)], 3⟩ },
    { statements := [.assign ⟨3, [.deref]⟩
        (.aggregateAdtEnum pairTy 0 [byteOp 8, byteOp 9])]
      terminator := .goto 4 },
    { statements := [], terminator := .return_ }]
  identity := "canary::replace_if_published"

@[expose] noncomputable def publishProg (early : Bool) : Program :=
  mkProg [publishBody early, replaceBody]

@[expose] noncomputable def publishEntries (early : Bool) :
    List ConcThreadEntry :=
  [⟨0, publishBody early, [atomPtr, cellPtr]⟩,
    ⟨1, replaceBody, [atomPtr, cellPtr]⟩]

@[expose] noncomputable def publishS0 (early : Bool) (first : AllocByte) :
    ConcurrentState :=
  initOr emptyConcState (pairCm first) (publishEntries early)

/-- Thread `0` reads the tag and publishes the enum, thread `1` sees that and
replaces the enum, and thread `0` then reads the field. -/
@[expose] def lateReadTrace : List ConcChoice :=
  [stepT0, stepT0, stepT0, sel 0 0 tsA tsB,
    stepT1, sel 1 1 tsA tsA, stepT1, stepT1, stepT0]

@[expose] noncomputable def lateReadClient (first : AllocByte) :
    ConcurrentClient :=
  ⟨publishProg false,
    pinnedSpec (fun tid => tid) (pairCm first) syncArgss concGaps⟩

theorem lateRead_admitted :
    concEntriesAdmittedV2 (publishProg false) (publishEntries false) = true :=
  rfl

theorem lateRead_valid_entry :
    ValidConcurrentEntryArgsV2 (publishProg false)
      (pinnedHarness (fun tid => tid) (pairCm (.init 4 none)) syncArgss)
      (pairCm (.init 4 none)) syncArgss :=
  validConcArgs_intro (entries := publishEntries false) rfl rfl rfl rfl rfl rfl
    rfl rfl rfl

/-- The read of the tag happens before the write, so only the access to the
field shows the race. -/
theorem lateRead_fault_trace :
    traceFault (publishProg false) lateReadTrace
      (publishS0 false (.init 4 none)) = some .undefined := rfl

/-- Negative control: a read of a field after the enum is published refutes the
claim. -/
theorem lateRead_refuted :
    ¬ ConcurrentClientClaim (lateReadClient (.init 4 none)) :=
  pinned_refuted (publishProg false) (fun tid => tid) (pairCm (.init 4 none))
    syncArgss concGaps (publishEntries false) lateReadTrace .undefined
    lateRead_valid_entry rfl rfl lateRead_fault_trace

/-- The same schedule for a thread `0` that reads the field before it publishes
the enum, until both threads have returned. -/
@[expose] def earlyReadTrace : List ConcChoice :=
  [stepT0, stepT0, stepT0, stepT0, sel 0 0 tsA tsB,
    stepT1, sel 1 1 tsA tsA, stepT1, stepT1, stepT0, stepT1, stepT0, stepT1]

/-- Paired control: the early read takes every step without a fault. -/
theorem early_read_completes :
    traceCompletes (publishProg true) earlyReadTrace
      (publishS0 true (.init 4 none)) = true := rfl

/-- A field of `Pair::Both` can be read if the other field has no value. Its
bytes are the access, and the late read is a data race as before. The early read
completes, so the read itself is defined. -/
theorem variant_read_of_part :
    bothFieldAccesses .uninit 1 =
      ([MemAccess.mk .read 1 2 1], [MemAccess.mk .read 3 5 1]) ∧
    traceCompletes (publishProg true) earlyReadTrace (publishS0 true .uninit) =
      true ∧
    traceFault (publishProg false) lateReadTrace (publishS0 false .uninit) =
      some .undefined :=
  ⟨rfl, rfl, rfl⟩

/-! ## 13. Copies of Unions -/

/-- ```text
fn read_as_u32(_1: &UnsafeCell<ty>) {
  bb0: _2 = UnsafeCell::get(copy _1) -> bb1
  bb1: _3 = copy (*_2); _4 = copy _3 as u32 (Transmute); return
}
``` -/
@[expose] noncomputable def readAsU32Body (ty : MirTy) : Body where
  argumentCount := 1
  locals := [.unit, .ref .shared (.unsafeCell ty), .rawPtr .mut ty, ty,
    .int .i32 false]
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.unsafeCellGet ty) [.copy ⟨1, []⟩]
        ⟨2, []⟩ (some 1) .continue_ },
    { statements := [.assign ⟨3, []⟩ (.use (.copy ⟨2, [.deref]⟩)),
        .assign ⟨4, []⟩
          (.cast .transmute (.copy ⟨3, []⟩) (.int .i32 false))]
      terminator := .return_ }]
  identity := "canary::read_as_u32"

/-- A copy of a `#[repr(C)] union { half: u16, bytes: [u8; 3] }` has no value in
byte 3, so reading the copy as a `u32` is undefined behavior, although the bytes
in memory are initialized. A union whose fields cover every byte has a value. -/
theorem union_copy_leaves_padding :
    let cm : CallerMemory :=
      ⟨[{ allocId := 1, alignLog2 := 2, mutability := .mut
          bytes := [.init 1 none, .init 2 none, .init 3 none, .init 4 none] }]⟩
    let union (alignLog2 len : Nat) : MirTy :=
      .union_ ⟨7060, 4, alignLog2, [0, 0]⟩
        [.int .i16 false, .array byteTy len]
    let prog (ty : MirTy) := mkProg [readAsU32Body ty]
    let entries (ty : MirTy) : List ConcThreadEntry :=
      [⟨0, readAsU32Body ty, [cellPtr]⟩]
    let start (ty : MirTy) := initOr emptyConcState cm (entries ty)
    concEntriesAdmittedV2 (prog (union 1 3)) (entries (union 1 3)) = true ∧
    traceFault (prog (union 1 3)) [stepT0, stepT0, stepT0] (start (union 1 3)) =
      some .undefined ∧
    concEntriesAdmittedV2 (prog (union 1 4)) (entries (union 1 4)) = true ∧
    traceCompletes (prog (union 1 4)) [stepT0, stepT0, stepT0, stepT0]
      (start (union 1 4)) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

end Anneal.WeakMem.ConcurrentClientCanaries

end

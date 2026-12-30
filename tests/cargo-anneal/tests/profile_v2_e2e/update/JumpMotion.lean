-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReturnTerm
import StackAdvance
import Init.Data.BitVec.Lemmas

namespace Update.Machine.ReturnBlocks.Jump
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch Caller

-- All arms including the default may have a common destination even
-- though the switch still evaluates and consumes its discriminant.
private theorem uniform {arms : List (BitVec 128 × Nat)} {fallback i j}
    (same : arms.all (fun arm => Nat.beq arm.2 fallback) = true) :
    findTarget i fallback arms = fallback ∧
    (∀ w v, evalSwitchBranches w v fallback arms = .ok j → j = fallback) ∧
    (∀ b, evalBoolSwitchBranches b fallback arms = .ok j → j = fallback) ∧
    (∀ c, evalCharSwitchBranches c fallback arms = .ok j → j = fallback) := by
  induction arms with
  | nil =>
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro _ _ ok; cases ok; rfl
    · intro _ ok; cases ok; rfl
    · intro _ ok; cases ok; rfl
  | cons head arms ih =>
    obtain ⟨v, h⟩ := head
    rw [List.all_cons, Bool.and_eq_true] at same
    obtain ⟨eq, rest⟩ := same
    cases Nat.beq_eq.mp eq
    obtain ⟨got, int, boolean, char⟩ := ih rest
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [findTarget, got]; split <;> rfl
    · intro w n ok
      rw [evalSwitchBranches] at ok
      split at ok
      · cases ok
      split at ok
      · cases ok; rfl
      · exact int _ _ ok
    · intro b ok
      rw [evalBoolSwitchBranches] at ok
      split at ok <;> try cases ok
      all_goals split at ok <;> first | exact boolean _ ok | cases ok; rfl
    · intro c ok
      rw [evalCharSwitchBranches] at ok
      split at ok <;> try cases ok
      split at ok
      · cases ok; rfl
      · exact char _ ok

-- Each accepted arm fits the switch width. Compare its exact
-- natural number with the truncated scalar used by Rust.
private theorem integer {w : IntWidth} {v : BitVec 128} {j fallback}
    {arms : List (BitVec 128 × Nat)}
    (got : evalSwitchBranches w v fallback arms = .ok j) :
    j = findTarget (truncateBits w v).toNat fallback arms := by
  induction arms with
  | nil => cases got; rfl
  | cons head arms ih =>
    obtain ⟨x, dest⟩ := head
    rw [evalSwitchBranches] at got
    split at got
    · cases got
    rename_i width
    have fits : truncateBits w x = x := by
      by_cases fits : truncateBits w x = x
      · exact fits
      exact False.elim (width (bne_iff_ne.mpr fits))
    rw [fits] at got
    rw [findTarget]
    split at got
    · rename_i eq
      rw [ite_eq_left (congrArg BitVec.toNat (eq_of_beq eq).symm)]
      cases got
      rfl
    · rename_i diff
      have ne : x.toNat ≠ (truncateBits w v).toNat := by
        intro eq
        exact diff (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq eq).symm)
      rw [ite_eq_right ne]
      exact ih got

-- A valid Boolean case has the same value before and after the
-- one-byte conversion. In particular an out-of-range arm cannot
-- silently wrap to a match.
private theorem boolValue {v : Bool} {x : BitVec 128}
    (ok : evalConstLit .bool (.scalar x) = .ok (.bool v)) : x.toNat = v.toNat := by
  rw [evalConstLit] at ok
  split at ok
  · cases ok
  rename_i width
  have fits : truncateBits .i8 x = x := by
    by_cases same : truncateBits .i8 x = x
    · exact same
    exact False.elim (width (bne_iff_ne.mpr same))
  have bound : (truncateBits .i8 x).toNat < 256 :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ (2 ^ 128)) (bvExtractLsb 7 0 x).isLt
  have value : (UInt8.ofNat (truncateBits .i8 x).toNat).toNat = x.toNat := by
    change (truncateBits .i8 x).toNat % 256 = x.toNat
    rw [Nat.mod_eq_of_lt bound, fits]
  dsimp only at ok
  split at ok
  · rename_i zero
    cases ok
    exact value.symm.trans (congrArg UInt8.toNat (eq_of_beq zero))
  · split at ok
    · rename_i one
      cases ok
      exact value.symm.trans (congrArg UInt8.toNat (eq_of_beq one))
    · cases ok

private theorem boolean {v : Bool} {j fallback}
    {arms : List (BitVec 128 × Nat)}
    (got : evalBoolSwitchBranches v fallback arms = .ok j) :
    j = findTarget v.toNat fallback arms := by
  induction arms with
  | nil => cases got; rfl
  | cons head arms ih =>
    obtain ⟨x, dest⟩ := head
    rw [evalBoolSwitchBranches] at got
    rw [findTarget]
    split at got
    · rename_i zero
      rw [boolValue zero]
      cases v
      · cases got; rfl
      · exact ih got
    · rename_i one
      rw [boolValue one]
      cases v
      · exact ih got
      · cases got; rfl
    · cases got
    · cases got

structure Resume (f g : FrameState) (j : Nat) : Prop where
  regular : g.sysrootOp? = f.sysrootOp?
  caller : g.defId = f.defId
  first : g.stmtIdx = 0
  target : g.blockIdx = j

-- Only the shape of successful transfers is needed here. The stack
-- bound already rules out a normal return at these instructions.
inductive Effect {σ α : Type} (has : σ → FrameState → Prop)
    (f : FrameState) (j : Nat) :
    StepResult σ α → Prop where
  | fault {k} : Effect has f j (.fault k)
  | stop {out} : Effect has f j (.done out)
  | resume {y g} : has y g → Resume f g j → Effect has f j (.step y)

variable {body : Body} {bb : BasicBlock} {f : FrameState}
    {mem : MemoryState} {cm : CallerMemory} {handler checked : Bool}
    {u : Regs} {j : Nat}

private abbrev Plain := @Effect State TerminalOut (fun s g => s.frames = [g])

private theorem plain (code : Jump u bb.terminator j)
    (read : choice bb.terminator = true → sameDiscr body f mem u bb.terminator = true) :
    Plain f j
      (evalTerminatorV2 body bb f mem cm .abort handler checked) := by
  unfold evalTerminatorV2
  generalize bb.terminator = kind at code read ⊢
  cases code with
  | direct => exact .resume rfl ⟨rfl, rfl, rfl, rfl⟩
  | library | guard | destroy =>
    dsimp only
    repeat' first
      | exact .fault
      | exact .stop
      | exact .resume rfl ⟨rfl, rfl, rfl, rfl⟩
      | unfold evalSingleFrameUnwindPanicV2
      | dsimp only
      | split
  | @branch d tab i value =>
    dsimp only
    split
    · exact .fault
    rename_i discr locals heap got
    split
    · exact .fault
    rename_i dest reached
    refine .resume rfl ⟨rfl, rfl, rfl, ?_⟩
    change dest = target tab i
    cases same : tab.branches.all (fun arm => Nat.beq arm.2 tab.otherwise) with
    | false =>
      have live := read (by rw [choice, same]; rfl)
      rw [sameDiscr, got, value] at live
      cases discr <;> try cases live
      all_goals
        rw [← Nat.beq_eq.mp live]
        first | exact integer reached | exact boolean reached
    | true =>
      obtain ⟨got, int, boolean, char⟩ := uniform (i := i) (j := dest) same
      rw [target, got]
      split at reached
      · exact int _ _ reached
      · exact boolean _ reached
      · exact char _ reached
      · split at reached <;> cases reached
        rfl

private abbrev Tagged (n : Nat) :=
  @Effect StateTb (TerminalOut × StateTb)
    (fun s g => s.frames.head?.map FrameTb.frame = some g ∧ s.frames.length = n)

-- Tree Borrows reuses the sequential transition for a goto or
-- switch after checking the operand under the current tags. A core
-- call instead writes its own tagged result and jumps directly.
private theorem tagged {p : Program} {t : TbTypeMeta} {g : FrameTb}
    {rest : List FrameTb} {s : StateTb} (aborts : p.panicStrategy = .abort)
    (code : Jump u bb.terminator j)
    (read : choice bb.terminator = true →
      sameDiscr body g.frame s.mem u bb.terminator = true) :
    Tagged (rest.length + 1) g.frame j
      (evalTerminatorTb p t body bb g rest s .abort handler checked) := by
  have single := plain (body := body) (f := g.frame) (mem := s.mem)
    (cm := s.callerMem) (handler := handler) (checked := checked) code read
  unfold evalTerminatorTb
  generalize bb.terminator = kind at code single ⊢
  cases code
  case library | guard | destroy =>
    dsimp only
    repeat' first
      | exact .fault
      | exact .stop
      | exact .resume ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
      | unfold evalUnwindPanicTb; rw [aborts]
      | dsimp only
      | split
  all_goals dsimp only
  case' branch =>
    split
    · exact .fault
  all_goals
    generalize evalTerminatorV2 body bb g.frame s.mem s.callerMem .abort
      handler checked = row at single ⊢
    cases single with
    | fault | stop => exact .fault
    | resume frames same =>
      dsimp only
      rw [frames]
      exact .resume ⟨rfl, rfl⟩ same

private theorem attach {r} (callers : List FrameState) (single : Plain f j r) :
    Effect (fun s g => s.frames.head? = some g ∧
      s.frames.length = callers.length + 1) f j (attachCallers callers r) := by
  cases callers <;> cases single with
  | fault => exact .fault
  | stop => exact .stop
  | resume frames same =>
    refine .resume ?_ same
    simp only [frames, List.cons_append, List.nil_append,
      List.head?_cons, List.length_cons, and_self]

variable {σ : Type} {e : Engine σ} {id : Nat}

def Law (e : Engine σ) :=
  ∀ {s f body bb u j}, e.active s = some f →
    activeFrameBody e.program f = some body →
    body.basicBlocks[f.blockIdx]? = some bb →
    f.stmtIdx = bb.statements.length → Jump u bb.terminator j →
    (choice bb.terminator = true → sameDiscr body f (e.memory s) u bb.terminator = true) →
    Effect (fun y g => e.active y = some g ∧ e.depth y = e.depth s)
      f j (e.tick s)

private theorem ordinary {p : Program} (aborts : p.panicStrategy = .abort)
    {s : State} (head : s.frames.head? = some f)
    (got : activeFrameBody p f = some body)
    (atPc : body.basicBlocks[f.blockIdx]? = some bb)
    (stop : f.stmtIdx = bb.statements.length) (code : Jump u bb.terminator j)
    (read : choice bb.terminator = true → sameDiscr body f s.mem u bb.terminator = true) :
    Effect (fun y g => y.frames.head? = some g ∧ y.frames.length = s.frames.length)
      f j (evalStepV2 p s) := by
  cases stack : s.frames with
  | nil => rw [stack] at head; cases head
  | cons g rest =>
    rw [stack] at head
    cases Option.some.inj head
    simp only [evalStepV2, stack, got, standardIndex, atPc, stop,
      List.getElem?_eq_none (Nat.le_refl _), Nat.beq_refl, ite_true]
    rw [aborts]
    have raw := plain (body := body) (f := f) (mem := s.mem)
      (cm := s.callerMem) (handler := p.hasLocalPanicHandler)
      (checked := p.overflowChecks) code read
    generalize bb.terminator = kind at raw code ⊢
    cases code with
    | direct | branch | destroy => exact attach rest raw
    | library | guard =>
      cases rest with
      | nil => exact attach [] raw
      | cons a l => exact attach (a :: l) raw

private theorem borrowing {p : Program} (facts : TbProgramMeta)
    (aborts : p.panicStrategy = .abort)
    {s : StateTb} (head : s.frames.head?.map FrameTb.frame = some f)
    (got : activeFrameBody p f = some body)
    (atPc : body.basicBlocks[f.blockIdx]? = some bb)
    (stop : f.stmtIdx = bb.statements.length) (code : Jump u bb.terminator j)
    (read : choice bb.terminator = true → sameDiscr body f s.mem u bb.terminator = true) :
    Effect (fun y g => y.frames.head?.map FrameTb.frame = some g ∧
      y.frames.length = s.frames.length) f j (evalStepTbWith p facts 0 s) := by
  have kept : Tagged s.frames.length f j
      (evalStepTbWithState p facts 0 s) := by
    cases stack : s.frames with
    | nil => rw [stack] at head; cases head
    | cons g rest =>
      rw [stack] at head
      change some g.frame = some f at head
      cases Option.some.inj head
      simp only [evalStepTbWithState, stack, got, standardIndex, atPc, stop,
        List.getElem?_eq_none (Nat.le_refl _), Nat.beq_refl, ite_true]
      rw [aborts]
      have raw := tagged (body := body) (g := g) (rest := rest) (s := s)
        (t := lookupBodyTbMeta g.frame.defId body.tbMeta facts.bodyMeta)
        (handler := p.hasLocalPanicHandler) (checked := p.overflowChecks) aborts code read
      generalize bb.terminator = kind at raw code ⊢
      cases code <;> exact raw
  unfold evalStepTbWith
  generalize evalStepTbWithState p facts 0 s = step at kept ⊢
  cases kept with
  | fault => exact .fault
  | resume active next => exact .resume active next
  | @stop t => cases t; exact .stop

theorem installed (actual : Plan.Installed id e) : Law e := by
  cases actual with
  | ordinary =>
    intro s f body bb u j
    exact ordinary (p := { WriteSeq.program with entryDefId := id }) rfl
  | tagged =>
    intro s f body bb u j
    exact borrowing (p := { WriteMir.program with entryDefId := id })
      WriteMir.tbProgramMeta rfl

-- Once a switch with distinct targets has been resolved, installed
-- code supplies the rest of the successor. A service cannot stand
-- in for a library instruction, a goto or a switch.
theorem moves {h : Service σ} {pc i : Nat} {x z : σ}
    (law : Law e) (moving : Stack.Continuing e)
    (lead : Lead e id pc i x z) (found : e.program.bodies[id]? = some body)
    (atPc : body.basicBlocks[pc]? = some bb) (jump : Jump u bb.terminator j)
    (seen : ∀ y, e.tick z = .step y →
      checkSwitch e body.basicBlocks pc z u = true ∨
        e.depth y = e.depth z ∧ Here e id j 0 y) :
    Moves e h z fun y => e.tick z = .step y ∧ e.depth y = e.depth z ∧ Here e id j 0 y := by
  have other : bb.terminator ≠ .return_ := by
    intro eq
    rw [eq] at jump
    cases jump
  refine ⟨(Stack.stays (h := h) moving lead found atPc other).1, ?_⟩
  induction lead with
  | more _ _ _ _ ih => exact ih seen
  | stop here active raw pos len =>
    obtain ⟨_, started, source, name, which, index⟩ := here
    cases Option.some.inj (started.symm.trans active)
    have current := raw
    simp only [activeFrameBody, source, name, standardIndex] at current
    cases Option.some.inj (found.symm.trans current)
    cases Option.some.inj (atPc.symm.trans pos)
    rw [← which] at pos
    intro y next
    cases next with
    | tick tick =>
      rcases seen y tick with seenHere | endpoint
      · have step := law started raw pos (index.trans len.symm) jump (by
          intro multiple
          rw [checkSwitch, atPc] at seenHere
          dsimp only at seenHere
          rw [ite_eq_left multiple, started] at seenHere
          dsimp only at seenHere
          rw [raw] at seenHere
          exact seenHere)
        rw [tick] at step
        cases step with
        | resume head same =>
          exact ⟨tick, head.2, _, head.1, same.regular.trans source,
            same.caller.trans name, same.target, same.first⟩
      · exact ⟨tick, endpoint⟩
    | external call _ =>
      obtain ⟨_, _, _, _, _, _, live, _, base, pc, _, action, _⟩ := call
      cases Option.some.inj (started.symm.trans live)
      cases Option.some.inj (raw.symm.trans base)
      cases Option.some.inj (pos.symm.trans pc)
      rw [action] at jump
      cases jump

-- The first frame at the worker depth after a jump is the immediate
-- successor. Use the controller and live value only at the source.
theorem chosen {h : Service σ} {pc i : Nat} {x z y : σ} {path}
    (law : Law e) (moving : Stack.Continuing e)
    (lead : Lead e id pc i x z) (found : e.program.bodies[id]? = some body)
    (atPc : body.basicBlocks[pc]? = some bb) (jump : Jump u bb.terminator j)
    (ok : workerSwitch e z u = true)
    (segment : Segment e h (e.depth z) z y path) : Here e id j 0 y := by
  induction lead with
  | more _ _ _ _ ih => exact ih ok segment
  | stop here active raw pos len =>
    have start := Lead.stop here active raw pos len
    obtain ⟨_, started, source, name, which, _⟩ := here
    cases Option.some.inj (started.symm.trans active)
    have here := raw
    simp only [activeFrameBody, source, name, standardIndex] at here
    cases Option.some.inj (found.symm.trans here)
    simp only [workerSwitch, started, raw, which] at ok
    have result := moves (h := h) law moving start found atPc jump (fun _ _ => .inl ok)
    cases segment with
    | stop step _ => exact (result.2 _ step).2.2
    | more step deeper _ =>
      exact False.elim ((Nat.ne_of_lt deeper) (result.2 _ step).2.1.symm)

end Update.Machine.ReturnBlocks.Jump

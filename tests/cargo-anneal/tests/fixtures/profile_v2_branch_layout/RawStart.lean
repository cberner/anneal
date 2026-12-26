-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RawExecSpec
import RawState
import RawTypesEntry

namespace RawStart
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open RawMir RawInput RawState WriterHeap WriterRoots
open RawContext (api loans)
open LeafInput (builder arg)
open SharedEntry (seed)
open SharedHeap (Found)

def post (out : CallerMemory) (o : TerminalOut) :=
  o = .returned ⟨.unit, out⟩

variable {out : CallerMemory} {page : Bytes} {bs : List AllocByte} {kind : Kind}
  {e : Option Bytes} {w : Option Nat} {n i : Nat}

private theorem running (stored : RawShape.Stored kind page bs)
    {tys : List MirTy} {vals : List Val} {x : Heap}
    (seeded : (seed (caller page bs e) tys vals).memTags =
      [⟨2, kind.offset, 2⟩])
    (ok : Valid (seed (caller page bs e) tys vals).mem x) (saved : Saved e x)
    (fresh : ∀ j, Fresh (initial (caller page bs e)) j → Fresh x j) :
    Running ⟨kind, page, bs, bs⟩ e page
      (seed (caller page bs e) tys vals) x := by
  let m := caller page bs e
  let s := seed m tys vals
  have mem : s.mem = entryMemoryWithCaller m :=
    (CountRoots.regs_preserves m).2.1
  have next : lastId e < s.mem.nextAllocId := by
    rw [mem, show lastId e = maxAllocId m.allocations by cases e <;> rfl]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left _ _))
      (Nat.le_max_right _ _)
  have free (j : Nat) (le : s.mem.nextAllocId ≤ j) :
      findAllocation j m.allocations = none := by
    rw [mem] at le
    cases hit : findAllocation j m.allocations with
    | none => rfl
    | some a => exact False.elim (Nat.not_lt_of_ge le
        (entryMemoryWithCaller_nextAllocId_ge_succ (cm := m) hit))
  refine ⟨⟨(CountRoots.regs_preserves m).2.2, [], (fun _ h => nomatch h), ?_⟩,
    saved, stored, rfl, seeded, next, ?_, fun j le =>
      fresh j (WriterRoots.fresh (free j le)), ok⟩
  · rw [mem, List.append_nil, List.append_nil]
    rfl
  · intro j le
    rw [mem]
    exact free j le

-- Only the receiver and the optional key receive protectors. The remaining
-- arguments keep the structural tags assigned by tbStampValFromRoots.
private abbrev typedArgs (kind : Kind) (e : Option Bytes)
    (rest : List (MirTy × Val)) : List (MirTy × Val) :=
  (.ref .mut kind.ty, .ptr builder) :: match e with
    | none => rest
    | some xs => (WriterEntry.slice .shared, arg 3 xs) :: rest

private abbrev tags (e : Option Bytes) (receiver key : Nat)
    (rest : TbTrace.Tags) :=
  tag receiver :: match e with
    | none => rest
    | some _ => tag key :: rest

private theorem retag {s : StateTb} (stored : RawShape.Stored kind page bs)
    (mem : s.mem = entryMemoryWithCaller (caller page bs e))
    (small : ∀ xs, e = some xs → xs.length < 2 ^ 63)
    (rest : List (MirTy × Val)) (ts : TbTrace.Tags)
    (plain : ∀ st j, tbRetagParamsLoop {} st (some 1) j
      (argTypes rest) (argValues rest) ts [] = .ok (st, ts)) :
    let args := typedArgs kind e rest
    let x := initial (caller page bs e)
    ∃ y, Valid s.mem y ∧ Saved e y ∧ (y.path 1).tip = 2 ∧
      (∀ j, Fresh x j → Fresh y j) ∧
      tbRetagParamsLoop {} ((beginHeap x).apply s) (some 1) 1
        (argTypes args) (argValues args) (tags e 1 3 ts) [] =
        .ok (y.apply s, tags e (receiverTag e) 5 ts) := by
  have hit : findAllocation 2 s.mem.allocations =
      some ⟨2, 3, .mut, bs, true⟩ := by rw [mem]; rfl
  have found : Found s.mem 2 kind.size :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans hit, rfl, stored.length⟩
  let ⟨y, step, ok, forked, stack⟩ := WriterEntry.receiver (t := 1) kind.ty mem
    (by cases kind <;> rfl) (by cases e <;> rfl) found
    (WriterEntry.writable hit rfl)
  have receiver : (y.path 2).tip = receiverTag e := by
    rw [forked.here]
    cases e <;> rfl
  have backing : (y.path 1).writer 2 ∧ (y.path 1).tip = 2 := by
    rw [forked.away (show 2 ≠ 1 by decide)]
    cases e <;> exact ⟨rfl, rfl⟩
  cases e with
  | none =>
    refine ⟨y, ok, ⟨stack, receiver, backing.1, fun _ h => nomatch h⟩,
      backing.2, forked.fresh, ?_⟩
    simp only [argTypes, argValues, tags, tbRetagParamsLoop,
      lookupLocalFacts, lookupPointeeSize, step, plain]
    rfl
  | some xs =>
    have active : (y.path 3).active 3 := by
      rw [forked.away (show 2 ≠ 3 by decide)]
      exact .inl rfl
    let ⟨z, keyStep, valid, key, frames⟩ := WriterEntry.input (s := s)
      ok stack active (by rw [mem]; rfl) (small xs rfl)
    have next : y.next = 5 := forked.next
    rw [next] at frames
    rw [← key.away (show 3 ≠ 2 by decide)] at receiver
    rw [← key.away (show 3 ≠ 1 by decide)] at backing
    refine ⟨z, valid, ⟨frames, receiver, backing.1, ?_⟩, backing.2,
      fun j fresh => key.fresh j (forked.fresh j fresh), ?_⟩
    · intro _ _
      rw [key.here, next]
      exact .inr rfl
    · simp only [argTypes, argValues, tags, arg, tbRetagParamsLoop,
        lookupLocalFacts, lookupPointeeSize, step, keyStep, next, plain]
      rfl

-- Keep the admission and determinism checks when the captured method
-- reaches a terminal other than a normal return.
structure Completes (fn : Nat) (name : String) (q : Query)
    (result : TerminalOut) : Prop where
  admitted : ∃ b, Trusted.MirSemantics.getElem? program.bodies fn =
    some b ∧ b.identity = name ∧ BodyStaticAdmittedTb program b = true ∧
      ValidEntryArgsTb b q
  exactResult :
    WellFormedTbWith (api fn) tbProgramMeta q ∧
    ¬ DivergesTbWith (api fn) tbProgramMeta q ∧
    BehaviorTbWith (api fn) tbProgramMeta q result ∧
    ∀ o, BehaviorTbWith (api fn) tbProgramMeta q o → o = result

private theorem returned {fn : Nat} {name : String} {q : Query}
    (h : Completes fn name q (.returned ⟨.unit, out⟩)) :
    RawExec.Returns fn name q out := ⟨h.admitted, h.exactResult⟩

-- Establish the exact initial frame before asking for the body trace.
-- This keeps registration and entry retagging out of the body proofs.
private theorem enter {result : TerminalOut} {fn : Nat} {name : String}
    {b : Body} {q : Query}
    (stored : RawShape.Stored kind page bs)
    (small : ∀ xs, e = some xs → xs.length < 2 ^ 63)
    (rest : List (MirTy × Val)) (ts : TbTrace.Tags)
    (plain : ∀ st j, tbRetagParamsLoop {} st (some 1) j
      (argTypes rest) (argValues rest) ts [] = .ok (st, ts))
    (static : BodyStaticAdmittedTb program b = true)
    (valid : ValidEntryArgsTb b q)
    (body : Trusted.MirSemantics.getElem? program.bodies fn = some b)
    (identity : b.identity = name) (tm : b.tbMeta = {}) (vt : b.vtables = [])
    (shape : q = ⟨argValues (typedArgs kind e rest), caller page bs e⟩)
    (params : (b.locals.drop 1).take b.argumentCount =
      argTypes (typedArgs kind e rest))
    (memory : entryMemoryForArgsV2 q.callerMem
        (argTypes (typedArgs kind e rest)) q.args =
      entryMemoryWithCaller q.callerMem)
    (owned : ownedTreeOkWithVTablesV2 [] (entryMemoryWithCaller q.callerMem)
      (argTypes (typedArgs kind e rest)) q.args = true)
    (stamp : q.args.map
      (tbStampValFromRoots (CountRoots.regs q.callerMem).allocRootTags) =
      tags e 1 3 ts)
    (seeded : (seed q.callerMem (argTypes (typedArgs kind e rest))
      q.args).memTags = [⟨2, kind.offset, 2⟩])
    (exec : ∀ s x, Running ⟨kind, page, bs, bs⟩ e page s x →
      (x.path 1).tip = 2 → Runs (api fn) tbProgramMeta (fun o => o = result)
        (RawContext.first s {id := 1} x fn b q.args
          (tags e (receiverTag e) 5 ts))) :
    Completes fn name q result := by
  refine ⟨⟨b, body, identity, static, valid⟩, ?_⟩
  subst q
  let m := caller page bs e
  let args := typedArgs kind e rest
  let s := seed m (argTypes args) (argValues args)
  -- Default entry metadata enables implicit writes, so validation already
  -- proves that the borrowed spans are disjoint.
  have spans : spansPairwiseDisjoint (tbEntryValueSpans {}
      (entryMemoryWithCaller m) 1 (argTypes args) (argValues args) []) =
      true := by
    dsimp only [ValidEntryArgsTb, ValidEntryArgsTbWith] at valid
    rw [params, tm, vt, memory] at valid
    exact valid.2.2.2.1 rfl
  let ⟨y, ok, saved, tip, fresh, step⟩ := retag (s := s) stored
    (e := e) (CountRoots.regs_preserves m).2.1 small rest ts plain
  have init := SharedEntry.enter (y := loans y) (mi := tbProgramMeta)
    (cm := m) (tys := argTypes args) (vals := argValues args)
    valid body rfl rfl params tm vt (LeafTypes.supported static)
    rfl rfl memory owned spans stamp (beginFrame (WriterRoots.valid m)).1 step
  exact TbTrace.outcome init
    (exec s y (running stored seeded ok saved fresh) tip)

theorem first (stored : RawShape.Stored (.branch w n i) page bs)
    (p : Page) (ok : p.valid) (sum : BitVec 128)
    (exec : ∀ s x, Running ⟨.branch w n i, page, bs, bs⟩ none page s x →
      (x.path 1).tip = 2 → Runs (api 1) tbProgramMeta (post out)
        (RawContext.first s {id := 1} x 1 body_1
          (RawInput.first page bs p sum).args
          [tag 3, .seq [.none, .none, .none], .none])) :
    RawExec.Returns 1 RawExec.firstName (RawInput.first page bs p sum) out := by
  apply returned
  apply enter (e := none) stored (fun _ h => nomatch h)
    [(ty_6, pageVal p), (.int .i128 false, check sum)]
    [.seq [.none, .none, .none], .none] (fun _ _ => rfl)
    RawTypes.first (RawTypes.validFirst stored p ok sum)
    (seeded := RawTypes.seedFirst stored p sum) (exec := exec) <;> rfl

theorem nthResult {result : TerminalOut}
    (stored : RawShape.Stored (.branch w n i) page bs)
    (xs : Bytes) (small : xs.length < 2 ^ 63)
    (p : Page) (ok : p.valid) (sum : BitVec 128)
    (exec : ∀ s x, Running ⟨.branch w n i, page, bs, bs⟩ (some xs) page s x →
      (x.path 1).tip = 2 → Runs (api 2) tbProgramMeta (fun o => o = result)
        (RawContext.first s {id := 1} x 2 body_2
          (RawInput.nth page bs xs p sum i).args
          [tag 4, tag 5, .seq [.none, .none, .none], .none, .none])) :
    Completes 2 RawExec.nthName (RawInput.nth page bs xs p sum i) result := by
  apply enter (e := some xs) stored (fun _ h => Option.some.inj h ▸ small)
    [(ty_6, pageVal p), (.int .i128 false, check sum),
      (.int .isize false, word i)]
    [.seq [.none, .none, .none], .none, .none] (fun _ _ => rfl)
    RawTypes.nth (RawTypes.validNth stored xs small p ok sum)
    (seeded := RawTypes.seedNth stored xs p sum) (exec := exec) <;> rfl

theorem nth (stored : RawShape.Stored (.branch w n i) page bs)
    (xs : Bytes) (small : xs.length < 2 ^ 63)
    (p : Page) (ok : p.valid) (sum : BitVec 128)
    (exec : ∀ s x, Running ⟨.branch w n i, page, bs, bs⟩ (some xs) page s x →
      (x.path 1).tip = 2 → Runs (api 2) tbProgramMeta (post out)
        (RawContext.first s {id := 1} x 2 body_2
          (RawInput.nth page bs xs p sum i).args
          [tag 4, tag 5, .seq [.none, .none, .none], .none, .none])) :
    RawExec.Returns 2 RawExec.nthName (RawInput.nth page bs xs p sum i)
      out :=
  returned (nthResult stored xs small p ok sum exec)

theorem finish (stored : RawShape.Stored (.branch w n i) page bs)
    (exec : ∀ s x, Running ⟨.branch w n i, page, bs, bs⟩ none page s x →
      (x.path 1).tip = 2 → Runs (api 3) tbProgramMeta (post out)
        (RawContext.first s {id := 1} x 3 body_3
          (RawInput.finish page bs).args [tag 3])) :
    RawExec.Returns 3 RawExec.dropName (RawInput.finish page bs) out := by
  apply returned
  apply enter (e := none) stored (fun _ h => nomatch h) [] [] (fun _ _ => rfl)
    RawTypes.finish (RawTypes.validFinish stored)
    (seeded := RawTypes.seedFinish stored) (exec := exec) <;> rfl

theorem replace (stored : RawShape.Stored .mutator page bs)
    (i : Nat) (bound : i < 2 ^ 64)
    (p : Page) (ok : p.valid) (sum : BitVec 128)
    (exec : ∀ s x, Running ⟨.mutator, page, bs, bs⟩ none page s x →
      (x.path 1).tip = 2 → Runs (api 4) tbProgramMeta (post out)
        (RawContext.first s {id := 1} x 4 body_4
          (RawInput.replace page bs i p sum).args
          [tag 3, .none, .seq [.none, .none, .none], .none])) :
    RawExec.Returns 4 RawExec.replaceName (RawInput.replace page bs i p sum)
      out := by
  apply returned
  apply enter (e := none) stored (fun _ h => nomatch h)
    [(.int .isize false, word i), (ty_6, pageVal p),
      (.int .i128 false, check sum)]
    [.none, .seq [.none, .none, .none], .none] (fun _ _ => rfl)
    RawTypes.replace (RawTypes.validReplace stored i bound p ok sum)
    (seeded := RawTypes.seedReplace stored i p sum) (exec := exec) <;> rfl

end RawStart

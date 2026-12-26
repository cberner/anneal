-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafState

namespace LeafStart
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState WriterRoots

variable {d : Data} {e : Option Entry} {a : Entry} {s : StateTb} {x : Heap}

abbrev params : Option Entry → List MirTy
  | none => [.ref .mut ty_2]
  | some _ => [.ref .mut ty_2, slice .shared, slice .shared]

abbrev values : Option Entry → List Val
  | none => [.ptr builder]
  | some e => [.ptr builder, arg 3 e.1, arg 4 e.2]

noncomputable abbrev start (d : Data) (e : Option Entry) :=
  seed (cm e d.page d.bs) (params e) (values e)

private theorem allocated (id : Nat) {page : Bytes} {bs : List AllocByte}
    (past : lastId e < id) :
    findAllocation id (cm e page bs).allocations = none := by
  have first : 2 < id := Nat.lt_of_le_of_lt (by cases e <;> simp only [lastId] <;> decide) past
  have second : 1 < id := Nat.lt_trans (by decide) first
  have miss2 := SharedBorrow.beq_false (Nat.ne_of_lt first)
  have miss1 := SharedBorrow.beq_false (Nat.ne_of_lt second)
  cases e with
  | none => simp only [cm, memory, args, findAllocation, miss2, miss1]; rfl
  | some a =>
    have miss4 : Nat.beq 4 id = false := SharedBorrow.beq_false (Nat.ne_of_lt past)
    have miss3 := SharedBorrow.beq_false
      (Nat.ne_of_lt (Nat.lt_trans (show 3 < 4 from by decide) past))
    simp only [cm, memory, args, inputs, findAllocation, miss2, miss1,
      miss3, miss4]
    rfl

private theorem above (d : Data) (e : Option Entry) :
    lastId e < (start d e).mem.nextAllocId := by
  let m := cm e d.page d.bs
  have eq : (start d e).mem = entryMemoryWithCaller m :=
    (CountRoots.regs_preserves m).2.1
  rw [eq]
  have high : lastId e = maxAllocId m.allocations := by cases e <;> rfl
  rw [high]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left _ _))
    (Nat.le_max_right _ _)

theorem running (stored : LeafRecord.Stored d.layout d.state d.bs)
    (ok : Valid (start d e).mem x) (saved : Saved e x)
    (fresh : ∀ i, Fresh (initial (cm e d.page d.bs)) i → Fresh x i) :
    Running d e d.page (start d e) x := by
  let m := cm e d.page d.bs
  have mem : (start d e).mem = entryMemoryWithCaller m :=
    (CountRoots.regs_preserves m).2.1
  have tags : (start d e).memTags = [⟨2, 32, 2⟩] := by
    cases e with
    | none =>
      exact LeafTypes.seedFinish _ _ _ stored.length stored.decoded
    | some e =>
      exact LeafTypes.seedAppend _ _ _ stored.length stored.decoded e
  refine ⟨⟨(CountRoots.regs_preserves m).2.2, [], (fun _ h => nomatch h), ?_⟩,
    saved, stored, rfl, tags, above d e, ?_, ?_, ok⟩
  · rw [mem, List.append_nil, List.append_nil]
    rfl
  · intro i hi
    rw [mem]
    exact allocated i (Nat.lt_of_lt_of_le (above d e) hi)
  · intro i hi
    exact fresh i (WriterRoots.fresh
      (allocated i (Nat.lt_of_lt_of_le (above d e) hi)))

private theorem found (stored : LeafRecord.Stored d.layout d.state d.bs)
    (e : Option Entry) : Found (start d e).mem 2 72 :=
  ⟨⟨2, 3, .mut, d.bs, true⟩, by
    rw [CountRoots.miriFindAllocation_eq,
      show (start d e).mem = entryMemoryWithCaller (cm e d.page d.bs) from
        (CountRoots.regs_preserves _).2.1]
    rfl, rfl, stored.length⟩

private theorem protectedBuilder
    (stored : LeafRecord.Stored d.layout d.state d.bs) (e : Option Entry) :
    let s := start d e
    let x := initial (cm e d.page d.bs)
    ∃ y, tbReborrowVal ((beginHeap x).apply s) (some 1) .fnEntry true
        (.ref .mut ty_2) (.ptr builder) (tag 1) {} none [] [] =
        .ok (y.apply s, tag x.next) ∧
      Valid s.mem y ∧ Fork (beginHeap x) y 2 .mutable (some 1) ∧
      y.tree.frames = [⟨1, [(2, x.next)]⟩] := by
  intro s x
  have entry : s.mem = entryMemoryWithCaller (cm e d.page d.bs) :=
    (CountRoots.regs_preserves _).2.1
  refine WriterEntry.receiver (t := 1) ty_2 entry rfl ?_ (found stored e)
    (WriterEntry.writable (a := ⟨2, 3, .mut, d.bs, true⟩) ?_ rfl)
  · cases e <;> rfl
  · rw [entry]
    rfl

def post (out : CallerMemory) (o : TerminalOut) :=
  o = .returned ⟨.unit, out⟩

noncomputable abbrev dropStart (s : StateTb) (x : Heap) :=
  first s {id := 1} x 2 body_2 (values none) [tag 3]

theorem drop (stored : LeafRecord.Stored d.layout d.state d.bs)
    (exec : ∀ s x, Running d none d.page s x → (x.path 1).tip = 2 →
      Runs (api 2) tbProgramMeta (post (cm none d.page d.bs)) (dropStart s x)) :
    LeafExec.Returns 2 LeafExec.dropName (finish d.page d.bs)
      (cm none d.page d.bs) := by
  let q := finish d.page d.bs
  let s := start d none
  let x := initial (cm none d.page d.bs)
  have valid := LeafTypes.validFinish d.state d.layout d.bs stored.length
    stored.decoded stored.small
  have static := LeafTypes.drop
  refine ⟨⟨body_2, rfl, rfl, static, valid⟩, ?_⟩
  let ⟨y, step, ok, forked, stack⟩ := protectedBuilder stored none
  have tags : tbRetagParamsLoop {} ((beginHeap x).apply s) (some 1) 1
      (params none) (values none) [tag 1] [] =
      .ok (y.apply s, [tag 3]) := by
    dsimp only [params, values]
    rw [tbRetagParamsLoop]
    dsimp only [lookupLocalFacts, lookupPointeeSize]
    rw [step]
    rfl
  have init := SharedEntry.enter (y := loans y) (fn := 2) (p := program)
    (mi := tbProgramMeta) (tys := params none) (vals := values none)
    (cm := q.callerMem) (b := body_2) valid rfl rfl rfl rfl rfl rfl
    (LeafTypes.supported static) rfl rfl rfl rfl rfl rfl
    (beginFrame (WriterRoots.valid q.callerMem)).1 tags
  have saved : Saved none y := by
    refine ⟨stack, ?_, ?_, (fun _ h => nomatch h), fun _ h => nomatch h⟩
    · rw [forked.here]
      rfl
    · rw [forked.away (show 2 ≠ 1 by decide)]
      exact Eq.refl 2
  have tip : (y.path 1).tip = 2 := by
    rw [forked.away (show 2 ≠ 1 by decide)]
    rfl
  exact TbTrace.outcome init (exec s y (running stored ok saved forked.fresh) tip)

noncomputable abbrev appendStart (s : StateTb) (x : Heap) (a : Entry) :=
  first s {id := 1} x 1 body_1 (values (some a)) [tag 5, tag 6, tag 7]

theorem enterAppend
    (stored : LeafRecord.Stored d.layout d.state d.bs)
    (key : a.1.length < 9223372036854775808)
    (value : a.2.length < 9223372036854775808) :
    ValidEntryArgsTb body_1 (LeafInput.append d.page d.bs a) ∧
    ∃ s x, initStateTbWith (api 1) tbProgramMeta
        (LeafInput.append d.page d.bs a) = .ok (appendStart s x a) ∧
      Running d (some a) d.page s x ∧ (x.path 1).tip = 2 := by
  let m := cm (some a) d.page d.bs
  let s := start d (some a)
  let x := initial m
  have mem : s.mem = entryMemoryWithCaller m := (CountRoots.regs_preserves _).2.1
  have valid := LeafTypes.validAppend d.state d.layout d.bs stored.length
    stored.decoded stored.small a key value
  have static := LeafTypes.append
  let ⟨y, step, ok, forked, stack⟩ := protectedBuilder stored (some a)
  have y3 : (y.path 3).active 3 := by
    rw [forked.away (show 2 ≠ 3 by decide)]
    exact .inl rfl
  let ⟨z, keyStep, vz, ky, kz⟩ := WriterEntry.input (s := s) ok stack y3
    (by rw [mem]; rfl) key
  have z4 : (z.path 4).active 4 := by
    rw [ky.away (show 3 ≠ 4 by decide), forked.away (show 2 ≠ 4 by decide)]
    exact .inl rfl
  let ⟨w, valueStep, vw, va, frames⟩ := WriterEntry.input (s := s) vz kz z4
    (by rw [mem]; rfl) value
  have yNext : y.next = 6 := forked.next
  have zNext : z.next = 7 := by rw [ky.next, yNext]
  have tags : tbRetagParamsLoop {} ((beginHeap x).apply s) (some 1) 1
      (params (some a)) (values (some a)) [tag 1, tag 3, tag 4] [] =
      .ok (w.apply s, [tag 5, tag 6, tag 7]) := by
    dsimp only [params, values, arg]
    rw [tbRetagParamsLoop]
    dsimp only [lookupLocalFacts, lookupPointeeSize]
    rw [step]
    dsimp only [tbRetagParamsLoop, lookupLocalFacts, lookupPointeeSize]
    rw [keyStep]
    dsimp only
    rw [valueStep, yNext, zNext]
    rfl
  have init := SharedEntry.enter (y := loans w) (fn := 1) (p := program)
    (mi := tbProgramMeta) (tys := params (some a)) (vals := values (some a))
    (cm := m) (b := body_1) valid rfl rfl rfl rfl rfl rfl
    (LeafTypes.supported static) rfl rfl rfl rfl (LeafTypes.appendSpans _ a)
    rfl (beginFrame (WriterRoots.valid m)).1 tags
  have page : w.path 1 = singleton 2 := by
    rw [va.away (show 4 ≠ 1 by decide), ky.away (show 3 ≠ 1 by decide),
      forked.away (show 2 ≠ 1 by decide)]
    rfl
  have saved : Saved (some a) w := by
    rw [yNext, zNext] at frames
    refine ⟨frames, ?_, ?_, ?_, ?_⟩
    · rw [va.away (show 4 ≠ 2 by decide), ky.away (show 3 ≠ 2 by decide),
        forked.here]
      rfl
    · rw [page]
      exact Eq.refl 2
    · intro _ _
      rw [va.away (show 4 ≠ 3 by decide), ky.here, yNext]
      exact .inr rfl
    · intro _ _
      rw [va.here, zNext]
      exact .inr rfl
  have run := running stored vw saved
    (fun i f => va.fresh i (ky.fresh i (forked.fresh i f)))
  exact ⟨valid, s, w, init, run, by rw [page]; rfl⟩

theorem append {out : CallerMemory}
    (stored : LeafRecord.Stored d.layout d.state d.bs)
    (key : a.1.length < 9223372036854775808)
    (value : a.2.length < 9223372036854775808)
    (exec : ∀ s x, Running d (some a) d.page s x → (x.path 1).tip = 2 →
      Runs (api 1) tbProgramMeta (post out) (appendStart s x a)) :
    LeafExec.Returns 1
      "rust-path-v1::tree_store::btree_base::RawLeafBuilder::<'a>::append"
      (LeafInput.append d.page d.bs a) out := by
  let ⟨valid, s, w, init, run, tip⟩ := enterAppend (d := d) stored key value
  exact ⟨⟨body_1, rfl, rfl, LeafTypes.append, valid⟩,
    TbTrace.outcome init (exec s w run tip)⟩

end LeafStart

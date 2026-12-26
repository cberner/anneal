-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Expected
import HeaderRun
import PageInputProofs
import FieldBounds
import CountRun
import CountReceiver
import ReaderProofs
import BranchReadProofs

namespace Header
open Spec PageInput Captured Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.MirSymExec.V2.ProgramExec

private theorem from_page {cm : CallerMemory} {v : Val} {xs : Bytes}
    (h : Reads cm v xs) (hl : 4 ≤ xs.length) :
    ∃ p n, v = .slicePtr p n ∧ 4 ≤ n.toNat ∧ buffer cm p n = some xs := by
  cases h with
  | slice p n bytes read size =>
    rw [List.length_map, size] at hl
    refine ⟨p, n, rfl, hl, ?_⟩
    have nonzero : Nat.beq n.toNat 0 = false := by
      cases e : Nat.beq n.toNat 0 with
      | false => rfl
      | true => rw [Nat.eq_of_beq_eq_true e] at hl; cases hl
    unfold byteCmpRead at read
    rw [nonzero] at read
    unfold buffer
    cases ha : p.allocId with
    | none => rw [ha] at read; cases read
    | some aid =>
      rw [ha] at read
      dsimp only at read ⊢
      cases r : readBytes (entryMemoryWithCaller cm) ⟨aid, p.offsetBytes.toNat⟩
          n.toNat 0 with
      | error e => rw [r] at read; cases read
      | ok bs =>
        rw [r] at read
        dsimp only at read ⊢
        cases e : anyByteHasProv bs with
        | true => rw [e] at read; cases read
        | false =>
          rw [e] at read
          cases i : initBytes? bs with
          | none => rw [i] at read; cases read
          | some ys =>
            rw [i] at read
            cases read
            rfl

theorem count : CountLaw program := by
  intro c s id rows bytes layout mem b q v kw vw hb valid args readable
  let ⟨page, stored, fields⟩ := Fields.leaf_fields layout
  have same := Option.some.inj (stored.symm.trans mem)
  subst page
  let ⟨p, n, val, room, whole⟩ :=
    from_page readable fields.header.count.bound
  have body : body_0 = b := Option.some.inj hb
  subst b v
  let ⟨o, found, exactOut⟩ := (constructor.2.2 q valid).2
  unfold openLeaf at found
  rw [args] at found
  dsimp only at found
  rw [ite_eq_left room, whole] at found
  dsimp only [Option.map] at found
  rw [fields.header.count.read] at found
  cases found
  exact ⟨exactOut, fields⟩

theorem input : InputLaw program := by
  intro b hb xs kw vw small hk hv
  have body : body_0 = b := Option.some.inj hb
  subst b
  let cm := supplied .shared xs
  let n := UInt64.ofNat xs.length
  let v := Val.slicePtr base n
  let q : Query := ⟨[v, width kw, width vw], cm⟩
  let ⟨hc, ref, view, data⟩ := supply .shared (xs := xs) small
  have good : ValidEntryArgsV2 body_0 q := by
    have head := refsValidInMem_of_refValid ref
    refine ⟨hc, ?_, ?_, ?_, ?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
        ⟨width_ok hk, Bool.and_eq_true_iff.mpr ⟨width_ok hv, rfl⟩⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨head, by cases kw <;> cases vw <;> rfl⟩
    · cases kw <;> cases vw <;> rfl
    · cases kw <;> cases vw <;> rfl
  refine ⟨view, good, ?_⟩
  let ⟨o, he, actual⟩ := (constructor.2.2 q good).2
  have len : n.toNat = xs.length :=
    toNat_uint64_ofNat_lt (Nat.lt_trans small (by decide))
  change (if 4 ≤ n.toNat then
      (buffer cm base n).map fun bs =>
        opened cm v (width kw) (width vw) (readNat 2 (bs.drop 2))
    else some (.aborted cm)) = some o at he
  rw [len, data] at he
  by_cases room : 4 ≤ xs.length
  · rw [ite_eq_left room] at he ⊢
    dsimp only [Option.map] at he
    cases he
    exact actual
  · rw [ite_eq_right room] at he ⊢
    cases he
    exact actual

theorem cached : CachedLaw program := by
  intro c s id rows xs layout stored small hk hv
  let ⟨readable, valid, _⟩ :=
    input body_0 rfl xs c.keyWidth c.valueWidth small hk hv
  let ⟨actual, fields⟩ := count c s id rows xs layout stored body_0 _
    (view xs) (width c.keyWidth) (width c.valueWidth) rfl valid rfl readable
  let ⟨bs, encoded, record, ok, clean, value⟩ :=
    CountReceiver.materialize xs c.keyWidth c.valueWidth rows.length small hk
      hv layout.2.1
  let ⟨n, cached, _, result⟩ :=
    Count.run ReadMir.body_3 (Count.receiver xs bs) Count.ptr rfl ok rfl clean
  rw [Count.cached_unique cached value] at result
  exact ⟨actual, bs, encoded, ok, result,
    Reader.leaf fields small record ok clean⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact constructor.safe
    | succ i => cases h
  · exact ⟨rfl, ⟨body_0, constructor.1, rfl, fun q hv =>
      (constructor.2.2 q hv).2⟩, count, input,
      Fields.leaf_field_law, Fields.branch_field_law, Count.accessor, cached,
      BranchReader.prove⟩

end Header

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Expected
import LeafNewRun
import WriteInput
import LeafExecProofs
import LeafBuildProofs
import FieldBounds

namespace LeafNew
open Spec PageInput Write Captured Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.MirSymExec.V2.ProgramExec

theorem header : HeaderLaw program := by
  intro b hb a pad x y tail count kw vw budget small fit hk hv size
  have body : body_0 = b := Option.some.inj hb
  subst b
  let src := [a, pad, x, y] ++ tail
  let cm := supplied .mut src
  let v := view src
  let q : Query := ⟨[v, word count, width kw, width vw, word budget], cm⟩
  have len : src.length = 4 + tail.length := List.length_append
  let ⟨hc, ref, read, _⟩ := supply .mut (xs := src) (len ▸ small)
  have good : ValidEntryArgsV2 body_0 q := by
    have head := refsValidInMem_of_refValid ref
    refine ⟨hc, ?_, ?_, ?_, ?_⟩
    · have cnt := word_ok (Nat.lt_trans fit (by decide))
      exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
        ⟨cnt, Bool.and_eq_true_iff.mpr ⟨width_ok hk, Bool.and_eq_true_iff.mpr
          ⟨width_ok hv, Bool.and_eq_true_iff.mpr ⟨word_ok size, rfl⟩⟩⟩⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨head, by cases kw <;> cases vw <;> rfl⟩
    · cases kw <;> cases vw <;> rfl
    · cases kw <;> cases vw <;> rfl
  let ret := initial v (width kw) (width vw) (word count) (word budget)
  let ⟨eq, after⟩ := started (a := a) (pad := pad) (x := x) (y := y)
    (tail := tail) 1 ret small fit
  refine ⟨read, good, ?_, after⟩
  let ⟨o, he, actual⟩ := (constructor.2.2 q good).2
  change start cm base (UInt64.ofNat src.length) 1
    (BitVec.ofNat 128 count).toNat ret = some o at he
  rw [small_word fit, eq] at he
  cases he
  exact actual

theorem begins : Begins program := by
  intro b hb l old xs h release small
  have ready := LeafBuild.start_ok h
  let ⟨k, w, budget⟩ := LeafExecProof.bounds h small
  have room := Nat.le_trans ready.tables.1
    (Nat.le_trans ready.tables.2 (Nat.le_trans (Nat.le_add_right _ _)
      ready.capacity))
  let ⟨a, pad, x, y, tail, eq⟩ := four room
  subst old
  rw [List.length_append] at small
  let ⟨_, ok, actual, out⟩ := header b hb a pad x y tail l.count
    l.config.keyWidth l.config.valueWidth l.keyBytes small h.narrow k w budget
  refine ⟨ok, ?_, ?_, LeafBuild.new_prefix h⟩
  · unfold LeafBuild.Layout.new
    rw [release]
    exact actual
  · unfold LeafBuild.Layout.new
    rw [release]
    exact out

theorem readable : ReadableBuild := by
  intro l old xs h page db p valid size allocated small stored
  have done := (LeafBuild.law l old xs h).2.2.2
  have placed := (done.store db p valid size allocated small stored).1
  let ⟨bytes, mem, fields⟩ := Fields.leaf_field_law _ _ _ _ placed h.nonempty
    (h.count ▸ h.narrow)
  cases Option.some.inj (mem.symm.trans stored)
  exact fields

theorem countAbort : CountAbort program := by
  intro b hb old count kw vw budget room small over bound hk hv size
  have body : body_0 = b := Option.some.inj hb
  subst b
  let cm := supplied .mut old
  let v := view old
  let q : Query := ⟨[v, word count, width kw, width vw, word budget], cm⟩
  let ⟨hc, ref, _, _⟩ := supply .mut (xs := old) small
  have good : ValidEntryArgsV2 body_0 q := by
    have head := refsValidInMem_of_refValid ref
    refine ⟨hc, ?_, ?_, ?_, ?_⟩
    · have cnt := word_ok bound
      exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
        ⟨cnt, Bool.and_eq_true_iff.mpr ⟨width_ok hk, Bool.and_eq_true_iff.mpr
          ⟨width_ok hv, Bool.and_eq_true_iff.mpr ⟨word_ok size, rfl⟩⟩⟩⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨head, by cases kw <;> cases vw <;> rfl⟩
    · cases kw <;> cases vw <;> rfl
    · cases kw <;> cases vw <;> rfl
  exact ⟨good, by
    let ⟨o, he, actual⟩ := (constructor.2.2 q good).2
    let ret := initial v (width kw) (width vw) (word count) (word budget)
    let n := (BitVec.ofNat 128 count).toNat
    change start cm base (UInt64.ofNat old.length) 1 n ret = some o at he
    unfold n at he
    rw [countWord bound, tooMany 1 ret room small over] at he
    cases he
    exact actual⟩

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · intro i b h
    cases i with
    | zero => injection h with he; subst he; exact constructor.safe
    | succ i => cases h
  · exact ⟨rfl, ⟨body_0, constructor.1, rfl, fun q hv =>
      (constructor.2.2 q hv).2⟩, header, begins, LeafBuild.law, readable,
      LeafExecProof.law, countAbort⟩

end LeafNew

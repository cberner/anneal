-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Expected
import BranchNewRun
import WriteInput
import RawStep
import RawChildProofs
import FieldBounds

namespace BranchNew
open Spec PageInput Write Captured Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.MirSymExec.V2.ProgramExec

theorem header : HeaderLaw program := by
  intro b hb a pad x y tail count kw small pos fit hk
  have body : body_0 = b := Option.some.inj hb
  subst b
  let src := [a, pad, x, y] ++ tail
  let cm := supplied .mut src
  let v := view src
  let q : Query := ⟨[v, word count, width kw], cm⟩
  have len : src.length = 4 + tail.length := List.length_append
  let ⟨hc, ref, read, _⟩ := supply .mut (xs := src) (len ▸ small)
  have good : ValidEntryArgsV2 body_0 q := by
    have head := refsValidInMem_of_refValid ref
    refine ⟨hc, ?_, ?_, ?_, ?_⟩
    · have cnt := word_ok (Nat.lt_trans fit (by decide))
      exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
        ⟨cnt, Bool.and_eq_true_iff.mpr ⟨width_ok hk, rfl⟩⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨head, by cases kw <;> rfl⟩
    · cases kw <;> rfl
    · cases kw <;> rfl
  let ret := initial v (width kw) (word count)
  let ⟨eq, after⟩ := started (a := a) (pad := pad) (x := x) (y := y)
    (tail := tail) 2 ret small fit
  refine ⟨read, good, ?_, after⟩
  let ⟨o, he, actual⟩ := (constructor.2.2 q good).2
  let n := (BitVec.ofNat 128 count).toNat
  change (if n = 0 then some (TerminalOut.aborted cm)
    else start cm base (UInt64.ofNat src.length) 2 n ret) = some o at he
  unfold n at he
  rw [small_word fit, ite_eq_right (Nat.ne_of_gt pos), eq] at he
  cases he
  exact actual

open BranchBuild

theorem begins : Begins program := by
  intro b hb c p old ps ks ready small
  let ⟨_, _, _, bound, room, ne, fit, _, fits⟩ := ready
  have space : dataStart c.keyWidth ks.length ≤ old.length :=
    Nat.le_trans (Nat.le_add_right _ ks.flatten.length) room
  have len : ks.flatten.length < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) room) bound
  have hk := fit_column ne fits len
  have min : 8 ≤ dataStart c.keyWidth ks.length :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have fourBytes := Nat.le_trans (by decide : 4 ≤ 8) (Nat.le_trans min space)
  let ⟨a, pad, x, y, tail, eq⟩ := four fourBytes
  subst old
  rw [List.length_append] at small
  let ⟨_, ok, returned, read⟩ := header b hb a pad x y tail ks.length
    c.keyWidth small (List.length_pos_iff.mpr ne) fit hk
  exact ⟨ok, returned, read, (new_page false space).2.1⟩

private theorem fields {c : Config} {s : Store} {p : Page} {ps : List Page}
    {ks : List Bytes} {out : Bytes} (h : Readable c s p ps ks out)
    (valid : ∀ q, q ∈ ps → q.valid) :
    Fields.BranchFields c out (out.take (size c.keyWidth ks)) ps ks := by
  let ⟨bytes, mem, facts⟩ := Fields.branch_field_law _ _ _ _ _ _ h.1 valid
  cases Option.some.inj (mem.symm.trans (installed _ _ _))
  exact facts

theorem readable : ReadableBuild := by
  intro c p old ps ks ready valid debug sums
  let ⟨out, built, h⟩ :=
    (build_law c p old ps ks ready).2 debug sums |>.2 (fun _ => none)
  exact ⟨out, built, fields h.1 valid⟩

theorem update : ReadableUpdate := by
  intro c s p ps ks used h valid page stored i hi child ok sum
  have step := (replace_law c s p ps ks used h page stored).2.2.2
    i hi child sum
  refine ⟨step.read valid ok, fields step.1 ?_⟩
  intro q hq
  cases List.mem_or_eq_of_mem_set hq with
  | inl mem => exact valid q mem
  | inr eq => subst q; exact ok

theorem countAbort : CountAbort program := by
  intro b hb old count kw room small over bound hk
  have body : body_0 = b := Option.some.inj hb
  subst b
  let cm := supplied .mut old
  let v := view old
  let q : Query := ⟨[v, word count, width kw], cm⟩
  let ⟨hc, ref, _, _⟩ := supply .mut (xs := old) small
  have good : ValidEntryArgsV2 body_0 q := by
    have head := refsValidInMem_of_refValid ref
    refine ⟨hc, ?_, ?_, ?_, ?_⟩
    · have cnt := word_ok bound
      exact Bool.and_eq_true_iff.mpr ⟨rfl, Bool.and_eq_true_iff.mpr
        ⟨cnt, Bool.and_eq_true_iff.mpr ⟨width_ok hk, rfl⟩⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨head, by cases kw <;> rfl⟩
    · cases kw <;> rfl
    · cases kw <;> rfl
  exact ⟨good, by
    let ⟨o, he, actual⟩ := (constructor.2.2 q good).2
    let ret := initial v (width kw) (word count)
    let n := (BitVec.ofNat 128 count).toNat
    change (if n = 0 then some (TerminalOut.aborted cm)
      else start cm base (UInt64.ofNat old.length) 2 n ret) = some o at he
    unfold n at he
    rw [countWord bound, ite_eq_right (Nat.ne_of_gt (Nat.lt_of_lt_of_le
      (by decide : 0 < 65536) over)), tooMany 2 ret room small over] at he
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
      (constructor.2.2 q hv).2⟩, header, begins, build_law, readable,
      replace_law, update, buildCalls, RawProof.replace, countAbort⟩

end BranchNew

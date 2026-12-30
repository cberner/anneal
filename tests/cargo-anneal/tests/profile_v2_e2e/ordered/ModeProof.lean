-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ModeSpec
import Init.Data.List.Lemmas

namespace Ordered.CheckModes
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework WriteMir

-- Some update bodies have over 480 locals. Check each group in
-- the capture separately, without building the index of a pointer
-- when all raw pointers are inside private transaction handles.
private noncomputable def live (ty : MirTy) :=
  tyHasRawPtrTb ty && !isTxnLocal ty

private theorem noRaw {b : Body} {i : Nat} {xs : List MirTy}
    (none : xs.any live = false) : bodyHasRawPtrLocalLoopTb b i xs = false := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at none
    unfold live at none
    rw [bodyHasRawPtrLocalLoopTb, none.1, Bool.false_and, Bool.false_or]
    exact ih none.2

private theorem parts {b : Body} (locals : b.locals.any live = false)
    (blocks : bodyMayBreakRefsTb { b with locals := [] } = false) :
    bodyMayBreakRefsTb b = false := by
  unfold bodyMayBreakRefsTb bodyUsesRawPtrTb bodyHasRawPtrLocalTb
  rw [noRaw locals, Bool.false_and, Bool.false_or]
  exact blocks

private theorem mode99 : bodyMayBreakRefsTb body_99 = false := by
  apply parts
  · simp only [body_99, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, body_99,
      List.append_eq, List.any_append]
    rfl

private theorem mode111 : bodyMayBreakRefsTb body_111 = false := by
  apply parts
  · simp only [body_111, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, body_111,
      List.append_eq, List.any_append]
    rfl

private theorem mode121 : bodyMayBreakRefsTb body_121 = false := by rfl

private theorem mode136 : bodyMayBreakRefsTb body_136 = false := by
  apply parts
  · simp only [body_136, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, body_136,
      List.append_eq, List.any_append]
    rfl

private theorem mode137 : bodyMayBreakRefsTb body_137 = false := by
  apply parts
  · simp only [body_137, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, body_137,
      List.append_eq, List.any_append]
    rfl

private theorem mode159 : bodyMayBreakRefsTb body_159 = false := by
  apply parts
  · simp only [body_159, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, body_159,
      List.append_eq, List.any_append]
    rfl

private theorem mode170 : bodyMayBreakRefsTb body_170 = false := by
  apply parts
  · simp only [body_170, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, body_170,
      List.append_eq, List.any_append]
    rfl

private theorem mode191 : bodyMayBreakRefsTb body_191 = false := by
  apply parts
  · simp only [body_191, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, body_191,
      List.append_eq, List.any_append]
    rfl

private theorem mode196 : bodyMayBreakRefsTb body_196 = false := by
  apply parts
  · simp only [body_196, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, body_196,
      List.append_eq, List.any_append]
    rfl

private theorem write : programMayBreakRefsTb WriteMir.program = false := by
  unfold programMayBreakRefsTb
  simp only [WriteMir.program, List.append_eq, List.any_append, bodies_chunk_6,
    bodies_chunk_7, bodies_chunk_8, bodies_chunk_9, bodies_chunk_10,
    bodies_chunk_11, bodies_chunk_12, List.any_cons, mode99, mode111,
    mode121, mode136, mode137, mode159, mode170, mode191, mode196,
    Bool.or_eq_false_iff]
  repeat' apply And.intro
  all_goals first | exact True.intro | rfl

private theorem range : programMayBreakRefsTb RangeMir.program = false := by
  unfold programMayBreakRefsTb
  simp only [RangeMir.program, List.append_eq, List.any_append]
  rfl

private theorem move : programMayBreakRefsTb MoveMir.program = false := by rfl

private theorem get : programMayBreakRefsTb GetMir.program = false := by rfl

private theorem table : programMayBreakRefsTb PublicMir.program = false := by rfl

private theorem build2 : bodyMayBreakRefsTb BuildMir.body_2 = false := by
  apply parts
  · simp only [BuildMir.body_2, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, BuildMir.body_2,
      List.append_eq, List.any_append]
    rfl

private theorem build : programMayBreakRefsTb BuildMir.program = false := by
  unfold programMayBreakRefsTb
  simp only [BuildMir.program, List.append_eq, List.any_append,
    BuildMir.bodies_chunk_0, List.any_cons,
    build2, Bool.or_eq_false_iff]
  repeat' apply And.intro
  all_goals first | exact True.intro | rfl

private theorem edit1 : bodyMayBreakRefsTb EditMir.body_1 = false := by
  apply parts
  · simp only [EditMir.body_1, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, EditMir.body_1,
      List.append_eq, List.any_append]
    rfl

private theorem edit : programMayBreakRefsTb EditMir.program = false := by
  unfold programMayBreakRefsTb
  simp only [EditMir.program, List.any_cons,
    edit1, Bool.or_eq_false_iff]
  repeat' apply And.intro
  all_goals first | exact True.intro | rfl

private theorem erase0 : bodyMayBreakRefsTb EraseMir.body_0 = false := by
  apply parts
  · simp only [EraseMir.body_0, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, EraseMir.body_0,
      List.append_eq, List.any_append]
    rfl

private theorem erase13 : bodyMayBreakRefsTb EraseMir.body_13 = false := by
  apply parts
  · simp only [EraseMir.body_13, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, EraseMir.body_13,
      List.append_eq, List.any_append]
    rfl

private theorem erase : programMayBreakRefsTb EraseMir.program = false := by
  unfold programMayBreakRefsTb
  simp only [EraseMir.program, List.append_eq, List.any_append,
    EraseMir.bodies_chunk_0, List.any_cons,
    erase0, erase13, Bool.or_eq_false_iff]
  repeat' apply And.intro
  all_goals first | exact True.intro | rfl

private theorem flow0 : bodyMayBreakRefsTb FlowMir.body_0 = false := by
  apply parts
  · simp only [FlowMir.body_0, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, FlowMir.body_0,
      List.append_eq, List.any_append]
    rfl

private theorem flow12 : bodyMayBreakRefsTb FlowMir.body_12 = false := by
  apply parts
  · simp only [FlowMir.body_12, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, FlowMir.body_12,
      List.append_eq, List.any_append]
    rfl

private theorem flow102 : bodyMayBreakRefsTb FlowMir.body_102 = false := by
  apply parts
  · simp only [FlowMir.body_102, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, FlowMir.body_102,
      List.append_eq, List.any_append]
    rfl

private theorem flow13 : bodyMayBreakRefsTb FlowMir.body_13 = false := by rfl

private theorem flow : programMayBreakRefsTb FlowMir.program = false := by
  unfold programMayBreakRefsTb
  simp only [FlowMir.program, List.append_eq, List.any_append,
    FlowMir.bodies_chunk_0, FlowMir.bodies_chunk_6, FlowMir.bodies_chunk_7,
    List.any_cons, flow0, flow12, flow13, flow102, Bool.or_eq_false_iff]
  repeat' apply And.intro
  all_goals first | exact True.intro | rfl

private theorem split0 : bodyMayBreakRefsTb SplitMir.body_0 = false := by
  apply parts
  · simp only [SplitMir.body_0, List.append_eq, List.any_append]
    rfl
  · simp only [bodyMayBreakRefsTb, SplitMir.body_0,
      List.append_eq, List.any_append]
    rfl

private theorem split : programMayBreakRefsTb SplitMir.program = false := by
  unfold programMayBreakRefsTb
  simp only [SplitMir.program, List.any_cons,
    split0, Bool.or_eq_false_iff]
  repeat' apply And.intro
  all_goals first | exact True.intro | rfl

private theorem agreed {p : Program} (mode : programMayBreakRefsTb p = false) :
    Agrees p := by
  intro entry claim
  have same : programMayBreakRefsTb { p with entryDefId := entry } = false :=
    mode
  constructor
  · unfold ofRunsTb
    rw [same]
  · intro q step
    unfold wellFormedRunsTb
    rw [same]

private theorem pages : PageModes :=
  ⟨agreed rfl, agreed rfl, agreed build, agreed edit, agreed erase,
    agreed rfl, agreed flow, agreed rfl, agreed rfl, agreed rfl,
    agreed rfl, agreed rfl, agreed split⟩

theorem checked : RunModes :=
  ⟨agreed get, agreed write, agreed range, agreed move, agreed table,
    agreed rfl, pages⟩

end Ordered.CheckModes

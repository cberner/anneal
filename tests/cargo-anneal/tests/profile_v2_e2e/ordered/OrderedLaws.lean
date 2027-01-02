-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedClient
import UpdateResult
import Readback
import ScanLaws
import TypedRange
import RelocResult
import RelocProgram
import RelocDecode
import OrderedHistory

namespace Ordered
open Spec

variable {fixed : Bool} {c : Config} {cmp : Compare} {s : Store}
  {h : Nat} {root : Option View}

private theorem run {w a b xs}
    (steps : Scan.Iteration w root a b) (reliable : Scan.Reliable w)
    (same : Scan.selectedRows w.cmp a b root = xs) :
    Range w root a b xs := by
  intro ds
  obtain ⟨input, results, start, calls, _, valid, raw, decode, unique⟩ := steps ds
  have eq := valid reliable
  rw [same] at eq
  rw [eq] at calls decode
  exact ⟨input, raw, start, calls, decode, unique⟩

private theorem reads (point : Point.Lookup fixed c cmp)
    (scan : Scan.Family fixed c cmp) (tree : Update.Valid c s h root)
    (size : (Update.rows root).length < 2 ^ 64) :
    Reads fixed c cmp s root (Update.rows root) := by
  have reopened := Update.Readback.law point s h root tree size
  have steps : Scan.Laws (reader fixed c cmp s) :=
    scan.2.2.1 s (fun _ _ => true)
  cases root with
  | none =>
    refine ⟨.nil, reopened, Update.emptyCount fixed, fun _ _ => ⟨point.2.1, rfl⟩, ?_⟩
    intro a b lo hi
    refine ⟨.nil, rfl, ?_,
      run (steps.iterate h none trivial a b lo hi) (fun _ _ => rfl) rfl⟩
    intro k v
    constructor
    · intro no; cases no
    · intro wrong; cases wrong.1
  | some t =>
    rw [Update.singleton] at size ⊢
    have table := point.2.2 s h t tree size
    have depth := (table ⟨0, 0⟩).1
    refine ⟨(Tree.tree_laws _ _ _ _ tree).2.1 scan.1.trans, reopened,
      fun sum => Update.count fixed t.root sum.toNat _, ?_, ?_⟩
    · intro k typed req
      obtain ⟨_, _, page, stored, created, lookup⟩ := table req
      obtain ⟨answer, call, exactValue⟩ := lookup k typed (fun _ => none)
      exact ⟨page, answer, stored, created, call, exactValue⟩
    · intro a b lo hi
      obtain ⟨order, reverse, members⟩ := steps.ordered h t tree a b
      exact ⟨order, reverse, members, run (steps.iterate h (some t)
        ⟨Nat.le_of_lt depth, tree⟩ a b lo hi) (fun _ _ => rfl) rfl⟩

theorem law (point : Point.Lookup fixed c cmp) (scan : Scan.Family fixed c cmp) :
    Law fixed c cmp := by
  refine ⟨fun _ _ _ => reads point scan, ?_, ?_⟩
  · intro s h t k new old db after n out
    obtain ⟨level, root, name, size, bound, _, change⟩ := out
    rw [← size] at bound ⊢
    refine ⟨change.old.symm, change.length, root, name, ?_⟩
    rw [← change.exactRows]
    exact reads point scan change.valid bound
  · intro s plan h t mem moved size
    let root := relocate (Reloc.address plan mem) t
    have bound : (Update.rows (some root)).length < 2 ^ 64 := by
      rw [Update.singleton]
      exact size
    have out := reads point scan (s := Reloc.store mem) (h := h)
      (root := some root) moved.valid bound
    rw [Update.singleton] at out
    exact out

private theorem moveSeq :
    Dispatch.Embedded moveSlots [] GetSeq.program MoveSeq.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem moveMir :
    Dispatch.Embedded moveSlots [] GetMir.program MoveMir.program :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem constructors : Constructors := by
  refine ⟨Scan.Typed.law, ?_⟩
  intro q cfg compare db source rows opened lo hi
  obtain ⟨sorted, rev, members, run⟩ := opened.range _ _ lo hi
  refine ⟨sorted, rev, members, ?_⟩
  intro ds
  obtain ⟨start, raw, first, steps, replies, all⟩ := run ds
  have same := fun tb => ((Scan.Typed.law tb).2 q).2.2
    (reader q.fixed cfg compare db) source
  exact ⟨start, raw, fun tb => (same tb _).mpr first, steps, replies,
    fun tb v out call => all v out ((same tb v).mp call)⟩

theorem production (point : Point.Production) : Production := by
  have ⟨_, _, _, all, words, bytes⟩ := point
  have scans := Scan.claim
  refine ⟨⟨scans, constructors⟩, ⟨rfl, rfl, rfl, rfl⟩,
    ⟨Reloc.NativeView.both, ⟨moveSeq, moveMir⟩,
      Reloc.Decode.captured Reloc.empty Reloc.law⟩, Reloc.empty,
    Reloc.law, ?_, fun c => law (words c) (scans.2.2.2.1 c),
    fun c => law (bytes c) (scans.2.2.2.2 c)⟩
  intro fixed c cmp ty order
  exact law (all _ _ _ ty order) (scans.2.2.1 _ _ _ ty order)

private theorem historyReads (law : Law fixed c cmp) : History.Reads fixed c cmp := by
  refine ⟨fun _ _ _ _ _ _ _ => History.edited, ?_⟩
  intro s ops t ready trace
  obtain ⟨after, values, rows⟩ := History.determined _ _ _ ready trace
  refine ⟨after, values, ?_⟩
  rw [← rows]
  exact law.initial t.store t.height t.root after.1 after.2

theorem histories (covers : Production) : Histories := by
  obtain ⟨_, _, _, _, _, all, words, bytes⟩ := covers
  exact ⟨fun c => historyReads (words c), fun c => historyReads (bytes c),
    fun f c cmp ty order => historyReads (all f c cmp ty order)⟩

end Ordered

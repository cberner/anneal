-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableHit

namespace TableExample
open Trusted.MirSemantics Trusted.Framework Spec Update Update.Machine
open WriterPage (page)
open Direct.Example (Cache backend)
open Hit (engine c held resolve resume tree dir supply)

example : Both := twice EmptyEdit.tables

-- Charging the erase to the recursive call would publish the
-- deletion before the caller has released its guard.
example : ∃ d, Descent.Subcall.site d = some TreeFlow.Site.descendDelete ∧
    Descent.Subcall.Runs true c Hit.key Hit.values [] d ∧
    (∃ ys, Descent.Subcall.Runs true c Hit.key ys [] d) ∧
    (∀ ys rs, Descent.Subcall.Runs true c Hit.key ys rs d →
      ys.head? = some Hit.removed ∧ rs = []) ∧
    ¬ Descent.Subcall.Runs true c Hit.key Hit.values Hit.job.pending d := by
  obtain ⟨q, plan, _, _, d, link, explains, _⟩ := EmptyEdit.tables.1 Hit.base
    _ backend (Direct.Example.Pages.validBackend true) start supply Hit.key none ready room
  have eq : q = Hit.schedule := (plan (· = Hit.schedule)).mp
    (Or.inr (Hit.submit _ ⟨⟨Hit.schedule, some (.keep page 2)⟩, rfl, rfl⟩))
  subst q
  obtain ⟨site, enabled, all⟩ := explains TreeFlow.Site.descendDelete
    (TreeFlow.Driver.Args c page Hit.image Hit.key true) Hit.removed
    (.tail _ (.head _)) rfl
  refine ⟨d, site, (Hit.interpreted link).2.1, enabled, all, ?_⟩
  intro charged
  have wrong : Hit.job.pending = [] := (all _ _ charged).2
  have due : Hit.job.pending.isEmpty = false := by redb_kernel_refl
  rw [wrong] at due
  cases due

-- A stale length changes the query. A missing table prevents it.
private noncomputable def count (q : Query) :=
  (Memory.root engine.program 11 q q.callerMem).map Memory.size

example : reopen ⟨EmptyEdit.success, ⟨[]⟩⟩ = none := by
  redb_kernel_refl

example : let wrong := Val.adtVal 1 (.tuple [.tuple [WriterPage.rawPage,
    WriterPage.raw .i128 5, WriterPage.raw .i64 4]])
    let old := EmptyEdit.call WriteSeq.body_11 true wrong 3
    reopen ⟨EmptyEdit.success, old.callerMem⟩ ≠ some Hit.input := by
  intro wrong old bad
  have changed := congrArg (fun q : Option Query => q.bind count) bad
  have stale : (reopen ⟨EmptyEdit.success, old.callerMem⟩).bind count = some 4 := by
    dsimp only [old, wrong]
    redb_kernel_refl
  have initial : (some Hit.input).bind count = some 3 := by redb_kernel_refl
  have impossible := stale.symm.trans (changed.trans initial)
  cases impossible

-- The guard carries the stored key width even when it points at
-- the correct page and index. A different width cannot be released.
example (after : Cache) :
    ¬ Table.Release backend c held (some ⟨page, 1, some 4⟩) after := by
  intro release
  have bad : some 4 = some (8 : Nat) := release.1
  cases bad

-- Swapping the slot for the one with identical value bytes must
-- change the charged write, and that row belongs to another key.
example :
    ¬ Table.Deferred Hit.key (some (little 8 9)) (some ⟨page, 2, some 8⟩)
      [⟨page, .erase Hit.rows [2] true⟩] := by
  rintro ⟨xs, v, saved, _, same⟩
  cases same
  have bad : some (Hit.row 2 9) = some (Hit.key, v) := saved
  have key := (Prod.mk.inj (Option.some.inj bad)).1
  have diff : little 8 2 ≠ Hit.key := by decide
  exact diff key

-- Offsets 36 and 44 hold the same word. Keep the original drop
-- action, slot and lease. Point only the read span at the last row.
private noncomputable def movedSpan : Out :=
  let out := Hit.publicReturn
  match out.ret with
  | .adtVal 0 (.tuple [.adtVal 1 (.tuple [.tuple [src, _, len, op, u]])]) =>
    let g := Val.tuple [src, usizeScalarVal 44, len, op, u]
    { out with ret := .adtVal 0 (.tuple [.adtVal 1 (.tuple [g])]) }
  | _ => out

private def startOf : Dispatch.Data → Option Nat
  | .fields [_, .word lo, _, _, _] => some lo
  | _ => none

private noncomputable def spanStart (out : Out) : Option Nat := do
  let .adtVal 0 (.tuple [.adtVal 1 (.tuple [raw])]) := out.ret | none
  ((Memory.loan resolve out.callerMem raw).map Memory.Loan.data).bind startOf

-- A value check, a whole-page comparison and the decoded obligation
-- all accept this read. The public guard must name the original span.
example : spanStart Hit.publicReturn = some 36 ∧ spanStart movedSpan = some 44 ∧
    Memory.owed resolve movedSpan = some due ∧
    Memory.value resolve Hit.db movedSpan = some (some (little 8 9)) ∧
    Memory.agrees resolve Hit.db movedSpan = true ∧
    Memory.live resolve movedSpan = some (some (little 8 9)) ∧
    ¬ Table.GuardDrop true c backend held Hit.key (some (little 8 9))
      resolve movedSpan due := by
  have shifted : spanStart movedSpan = some 44 := by redb_kernel_refl
  refine ⟨by redb_kernel_refl, shifted, by redb_kernel_refl,
    by redb_kernel_refl, by redb_kernel_refl, by redb_kernel_refl, ?_⟩
  rintro ⟨raw, image, xs, v, ret, decoded, stored, _⟩
  have same : Hit.image = image := Option.some.inj stored
  subst image
  have canonical : spanStart movedSpan = some 36 := by
    unfold spanStart
    rw [ret]
    change ((Memory.loan resolve movedSpan.callerMem raw).map
      Memory.Loan.data).bind startOf = some 36
    rw [decoded]
    change some (LeafEdit.valueAt c Hit.image 1) = some 36
    redb_kernel_refl
  cases Option.some.inj (canonical.symm.trans shifted)

-- The same returned loan cannot be justified as a removal of the
-- other key with identical bytes, even with an arbitrary row list.
example : ¬ Table.GuardDrop true c backend held (little 8 2)
    (some (little 8 9)) resolve Hit.publicReturn due := by
  rintro ⟨_, image, _, v, _, _, stored, _, _, _, _, _, _, _, read, _⟩
  have same : Hit.image = image := Option.some.inj stored
  subst image
  have wrong : (TreeFlow.entryAt c Hit.image 1).1 = little 8 2 :=
    congrArg Prod.fst read.1
  have right : (TreeFlow.entryAt c Hit.image 1).1 = Hit.key := by redb_kernel_refl
  exact (show Hit.key ≠ little 8 2 by decide) (right.symm.trans wrong)

-- Returning absence on the successful hit cannot satisfy the law,
-- even if all other caller memory stays intact.
example (out : Out) :
    ¬ Table.Result true c compareWords backend start Hit.key none Hit.schedule second
      ⟨EmptyEdit.success, out.callerMem⟩ := by
  intro ok
  have wrong : (none : Option Bytes) = lookup Hit.key tree.rows :=
    Option.some.inj ok.2.1
  cases wrong.trans Hit.fromService.1

end TableExample

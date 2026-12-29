-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PointExamples
import ScanSpec
import ScanCalls
import Tree

namespace Scan
namespace Examples
open Spec Trusted.MirAst
open Tree.Sample (page valid zeros cfg rootData)

open Point.Fork (first second root pages tree singleton)

private def row : Entry := (little 8 300, little 8 42)
private def wordRoot : View := ⟨page 1, [], [row]⟩
private def wordStore : Store := fun p =>
  if p.index = 1 then some ([1, 0, 1, 0] ++ row.1 ++ row.2 ++ zeros 44) else none

private theorem fixed : WellFormedTree (words cfg) wordStore 0 wordRoot := by
  refine ⟨rfl, List.cons_ne_nil _ _, by decide, singleton _, ?_, ?_,
    0, valid _ (by decide), by decide, zeros 44, rfl, rfl, by decide⟩
  · intro k mem; cases List.eq_of_mem_singleton mem; rfl
  · intro v mem; cases List.eq_of_mem_singleton mem; rfl

private def reads (w : World) (t : View) (a b : Endpoint Bytes)
    (ds : List Side) (rs : List Reply) :=
  ∃ v, Starts w (some t) a b v ∧ Executes w v (.live []) ds rs

private theorem expected {w : World} {h : Nat} {t : View} {a b : Endpoint Bytes}
    (run : Laws w) (good : Reliable w) (depth : h ≤ 128)
    (valid : WellFormedTree w.cfg w.store h t) (lo : Legal w.cfg a) (hi : Legal w.cfg b)
    (ds : List Side) :
    reads w t a b ds (normal (selectedRows w.cmp a b (some t)) ds) := by
  let ⟨v, rs, start, exec, _, same, _⟩ := run.iterate h (some t) ⟨depth, valid⟩ a b lo hi ds
  rw [← same good]
  exact ⟨v, start, exec⟩

private noncomputable def variableWidth : World :=
  ⟨slices cfg, pages, compareBytes, probes false (slices cfg) compareBytes,
    fun _ _ => true⟩

private noncomputable def fixedWidth : World :=
  ⟨words cfg, wordStore, compareWords, probes true (words cfg) compareWords,
    fun _ _ => true⟩

private theorem legal (a : Endpoint Bytes) (small : match a with
    | .included k | .excluded k => k.length < 2 ^ 63
    | .unbounded => True) : Legal (slices cfg) a := by
  cases a with
  | unbounded => exact True.intro
  | included _ | excluded _ => exact ⟨small, fun _ eq => by cases eq⟩

private theorem bytesClient {p : Program} (receipt : Scan.specs.property p) :
    Client (slices cfg) compareBytes (probes false (slices cfg) compareBytes) :=
  let ⟨_, _, _, _, bytes⟩ := receipt.2
  (bytes cfg).2.2.1

theorem across (p : Program) (receipt : Scan.specs.property p) :
    reads variableWidth root .unbounded .unbounded [.front, .back, .back, .front]
      [.item first, .item second, .done, .done] :=
  expected (w := variableWidth) (bytesClient receipt pages _)
    (fun _ _ => rfl) (by decide : 1 ≤ 128) tree
    (legal .unbounded True.intro) (legal .unbounded True.intro) _

theorem missing (p : Program) (receipt : Scan.specs.property p) :
    reads variableWidth root (.excluded [3]) (.included [6]) [.front, .front, .back]
      [.item second, .done, .done] :=
  expected (w := variableWidth) (bytesClient receipt pages _)
    (fun _ _ => rfl) (by decide : 1 ≤ 128) tree
    (legal (.excluded [3]) (by decide)) (legal (.included [6]) (by decide)) _

theorem invertedBounds (p : Program) (receipt : Scan.specs.property p) :
    reads variableWidth root (.included [6]) (.included [3]) [.back, .front]
      [.done, .done] :=
  expected (w := variableWidth) (bytesClient receipt pages _)
    (fun _ _ => rfl) (by decide : 1 ≤ 128) tree
    (legal (.included [6]) (by decide)) (legal (.included [3]) (by decide)) _

theorem equalBounds (p : Program) (receipt : Scan.specs.property p) :
    reads fixedWidth wordRoot (.included row.1) (.included row.1) [.back, .front]
      [.item row, .done] :=
  let ⟨_, _, _, fixedKeys, _⟩ := receipt.2
  expected (w := fixedWidth) ((fixedKeys cfg).2.2.1 wordStore _)
    (fun _ _ => rfl) (by decide : 0 ≤ 128) fixed
    (a := .included row.1) (b := .included row.1)
    ⟨by decide, fun _ eq => by cases eq; rfl⟩
    ⟨by decide, fun _ eq => by cases eq; rfl⟩ _

-- Distinct key and value spans on the very same returned guard.
-- The byte case crosses a leaf boundary and reverses direction.
theorem byteAccessors (p : Program) (receipt : Scan.specs.property p) :
    ∃ g : Guard, ∃ page, pages g.page = some page ∧
      Read.Returns true false true g page [5, 0] ∧
      Read.Returns true false false g page [91, 87] := by
  let ⟨v, start, run⟩ := across p receipt
  let ⟨raw, _, same⟩ := run.observed start
  let calls := (same _ raw start).mpr rfl
  let ⟨g, _, page, stored, both⟩ := receipt.2.1.2 false variableWidth
    ⟨rfl, rfl⟩ v _ _ _ raw run calls 1 second rfl
  exact ⟨g, page, stored, both true⟩

theorem wordAccessors (p : Program) (receipt : Scan.specs.property p) :
    ∃ g : Guard, ∃ page, wordStore g.page = some page ∧
      Read.Returns false true true g page (little 8 300) ∧
      Read.Returns false true false g page (little 8 42) := by
  let ⟨v, start, run⟩ := equalBounds p receipt
  let ⟨raw, _, same⟩ := run.observed start
  let calls := (same _ raw start).mpr rfl
  let ⟨g, _, page, stored, both⟩ := receipt.2.1.2 true fixedWidth
    ⟨rfl, rfl⟩ v _ _ _ raw run calls 0 row rfl
  exact ⟨g, page, stored, both false⟩

theorem crossBack (p : Program) (receipt : Scan.specs.property p) :
    reads variableWidth root .unbounded .unbounded [.back, .back, .front, .back]
      [.item second, .item first, .done, .done] :=
  expected (w := variableWidth) (bytesClient receipt pages _)
    (fun _ _ => rfl) (by decide : 1 ≤ 128) tree
    (legal .unbounded True.intro) (legal .unbounded True.intro) _

private noncomputable def denied : World :=
  { variableWidth with allow := fun _ _ => false }

-- The key [3] is absent. Searching for it still needs the first read.
-- Changing the direction after the denial cannot recover the range.
theorem readError (p : Program) (receipt : Scan.specs.property p) :
    let k : Endpoint Bytes := .included [3]
    selectedRows compareBytes k k (some root) = [] ∧
      reads denied root k k [.back, .front, .back]
        [.error root.root, .previousIo, .previousIo] := by
  have run : Laws denied := bytesClient receipt pages _
  let k : Endpoint Bytes := .included [3]
  have ok := legal k (by decide)
  let ⟨start, _, failed⟩ := run.firstFailure root.root k k ok ok rfl .back [] rfl
  exact ⟨rfl, _, start, .failed rfl failed
    (.previousIo (run.latched _ _ _) (.previousIo (run.latched _ _ _) .stop))⟩

-- A missing root never needs a read, even with the same faulty resolver.
theorem noRoot (p : Program) (receipt : Scan.specs.property p) :
    ∃ v, Starts denied none .unbounded .unbounded v ∧
      Executes denied v (.live []) [.front, .back] [.done, .done] := by
  have run : Laws denied := bytesClient receipt pages _
  let ⟨v, start, inv⟩ := run.create 0 none True.intro .unbounded .unbounded
    True.intro True.intro
  cases inv with
  | closed a b =>
    exact ⟨_, start, .done (run.exhausted a b _ _)
      (.done (run.exhausted a b _ _) .stop)⟩

end Examples

end Scan

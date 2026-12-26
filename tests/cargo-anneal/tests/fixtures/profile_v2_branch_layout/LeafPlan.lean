-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafEnds
import LeafSlots
import LeafArgument
import LeafBuildProofs

namespace LeafPlan
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open LeafBuild LeafMir LeafInput PageInput WriterHeap SharedUse SharedArith
open SharedHeap (Found Short)
open SharedFrame (Stack)
open LeafContext LeafCall
open WriterEntry (byte slice)
open SharedEntry (seed)
open LeafState LeafStart
open LeafSlots (head checks tags dead blank plain tail)
open LeafWidth (Field)

abbrev k (d : Data) := d.layout.keys.cursor d.page d.index
abbrev v (d : Data) := d.layout.values.cursor d.page d.index

abbrev mid (d : Data) (a : Entry) :=
  d.layout.keys.emit d.page d.index (k d) a.1

abbrev after (d : Data) (a : Entry) := d.layout.append d.state a

noncomputable abbrev result (d : Data) (a : Entry) :=
  cm (some a) (after d a).page (d.bs.take 64 ++ LeafRecord.wordBytes (d.index + 1))

structure Plan (d : Data) (a : Entry) : Prop where
  stored : LeafRecord.Stored d.layout d.state d.bs
  safe : AppendOK d.layout d.state a
  keyBudget : d.layout.keys.base + d.budget ≤ d.page.length
  valueBudget : d.layout.values.base + d.layout.valueBytes ≤ d.page.length
  keyEnd : ∀ i, i < d.index → LeafEnds.Endpoint d d.layout.keys i
  valueEnd : ∀ i, i < d.index → LeafEnds.Endpoint d d.layout.values i

variable {d : Data} {a : Entry} {s : StateTb} {x : Heap}

theorem Plan.make {old : Bytes} {done : List Entry}
    (stored : LeafRecord.Stored d.layout d.state d.bs)
    (p : Prefix d.layout old done d.state)
    (ok : AppendOK d.layout d.state a) : Plan d a :=
  ⟨stored, ok, p.keys.budget, p.values.budget,
    fun _ h => LeafEnds.key p h stored.bound,
    fun _ h => LeafEnds.value p h stored.bound⟩

theorem Plan.key (p : Plan d a) :
    Room d.layout.keys d.count d.index (k d) a.1 := p.safe.2.1

theorem Plan.value (p : Plan d a) :
    Room d.layout.values d.count d.index (v d) a.2 := p.safe.2.2.1

theorem Plan.keyMatches (p : Plan d a) {n : Nat}
    (w : d.c.keyWidth = some n) : n = a.1.length := by
  have fit := p.key.2.2
  rw [show d.layout.keys.width = some n from w] at fit
  exact fit.1

theorem Plan.valueMatches (p : Plan d a) {n : Nat}
    (w : d.c.valueWidth = some n) : n = a.2.length := by
  have fit := p.value.2.2
  rw [show d.layout.values.width = some n from w] at fit
  exact fit.1

theorem Plan.keyEmit (p : Plan d a) :
    EmitOK d.layout.keys d.page d.index (k d) a.1 :=
  p.safe.2.2.2.2.1

theorem Plan.valueEmit (p : Plan d a) :
    EmitOK d.layout.values (mid d a) d.index (v d) a.2 :=
  p.safe.2.2.2.2.2

-- A write can be in bounds even when its end cannot fit on the wire.
-- The space and width checks suffice to reach the narrowing operation.
structure Space (c : Column) (pos : Nat) (data : Bytes) : Prop where
  start : c.base ≤ pos
  stop : pos + data.length ≤ c.base + c.bytes
  width : ∀ {w}, c.width = some w → w = data.length

structure Attempt (d : Data) (a : Entry) : Prop where
  stored : LeafRecord.Stored d.layout d.state d.bs
  key : Space d.layout.keys (k d) a.1
  value : Space d.layout.values (v d) a.2
  keyBudget : d.layout.keys.base + d.budget ≤ d.page.length
  valueBudget : d.layout.values.base + d.layout.valueBytes ≤ d.page.length
  keyEnd : ∀ i, i < d.index → LeafEnds.Endpoint d d.layout.keys i
  valueEnd : ∀ i, i < d.index → LeafEnds.Endpoint d d.layout.values i
  keyEmit : EmitOK d.layout.keys d.page d.index (k d) a.1
  valueEmit : EmitOK d.layout.values (mid d a) d.index (v d) a.2

theorem Plan.toAttempt (p : Plan d a) : Attempt d a :=
  ⟨p.stored, ⟨p.key.1, p.key.2.1, p.keyMatches⟩,
    ⟨p.value.1, p.value.2.1, p.valueMatches⟩, p.keyBudget, p.valueBudget,
    p.keyEnd, p.valueEnd, p.keyEmit, p.valueEmit⟩

theorem Attempt.index (p : Attempt d a) : d.index < 18446744073709551616 :=
  Nat.lt_of_le_of_lt p.stored.bound (Nat.lt_trans p.stored.narrow (by decide))

theorem Attempt.keyBound (p : Attempt d a) :
    k d + a.1.length ≤ d.page.length :=
  Nat.le_trans p.key.stop p.keyBudget

theorem Attempt.valueBound (p : Attempt d a) :
    v d + a.2.length ≤ d.page.length :=
  Nat.le_trans p.value.stop p.valueBudget

theorem Attempt.keySmall (p : Attempt d a) : a.1.length < 9223372036854775808 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
    (Nat.lt_of_le_of_lt p.keyBound p.stored.small)

theorem Attempt.valueSmall (p : Attempt d a) :
    a.2.length < 9223372036854775808 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left _ _)
    (Nat.lt_of_le_of_lt p.valueBound p.stored.small)

theorem emitted {c : Column} {page data : Bytes} {i pos : Nat}
    (ok : EmitOK c page i pos data) :
    (c.emit page i pos data).length = page.length := by
  refine ok.2.length.trans ?_
  unfold Column.mark
  cases eq : c.width with
  | none => exact (ok.1 eq).length
  | some _ => rfl

theorem Plan.midLength (p : Plan d a) : (mid d a).length = d.page.length :=
  emitted p.keyEmit

theorem Plan.afterLength (p : Plan d a) :
    (after d a).page.length = d.page.length :=
  (emitted p.valueEmit).trans p.midLength

-- With panic=abort a failed conversion leaves the caller memory at
-- that point. The value conversion follows the key table and payload.
noncomputable def outcome (d : Data) (a : Entry) : TerminalOut :=
  if d.c.keyWidth = none ∧ 4294967296 ≤ k d + a.1.length then
    .aborted (cm (some a) d.page d.bs)
  else if d.c.valueWidth = none ∧ 4294967296 ≤ v d + a.2.length then
    .aborted (cm (some a) (mid d a) d.bs)
  else .returned ⟨.unit, result d a⟩

abbrev run (d : Data) (a : Entry) (s : StateTb) (x : Heap)
    (pc stmt : Nat) (ls : Slots) (ts : TbTrace.Tags := tags) :=
  Runs (api 1) tbProgramMeta (fun o => o = outcome d a)
    (atFrame s {id := 1} x 1 pc stmt ls ts)

end LeafPlan

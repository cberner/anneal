-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetAdd

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

abbrev Callback.exitSlots (c : Callback) (v : Val) (amount : Nat) :=
  c.slots (word amount) dead dead dead dead dead unset (live v)

abbrev Callback.exit (c : Callback) (s : StateTb) (v : Val) (t : TbTagVal) (amount : Nat) :=
  c.k.atPc s callbackId 2 4 (c.exitSlots v amount) (c.tags .none t)

/-- Execute the closure's length_of_pairs call and retire temporary operands. -/
theorem lengthOne [UnitEntry] {c : Callback} {s : StateTb} {v : Val} {t x : TbTagVal}
    {fmt : Layout} {raw : Bytes} {n j amount : Nat}
    (contract : Measures fmt raw n) (page : Page s v fmt raw n)
    (below : Below s.nextFrameId s.tbState.frames)
    (index : j < n) (fit : amount < Retained.limit)
    (measure : Retained.lengthOfPairs fmt raw n j (j+1) = some amount)
    (loan : Ref s accessorStruct v x) :
    ∃ z, Steps selected (c.call s j v t x) (c.exit z v t amount) ∧ Stable s z := by
  let src := c.call s j v t x
  have view : Stable s src := overlay _ _
  let ls := c.slots unset (word j) unset unset unset dead unset (live v)
  let ts := c.tags .none t
  let pc := fun u i idx a b d => c.k.atPc u callbackId 2 i
    (c.slots (word amount) idx a b d dead unset (live v)) ts
  have ran : ∃ z, Steps selected src (pc z 0 (word j) unset unset unset) ∧ Stable src z := by
    exact getLength (outer := c.k) (id := callbackId) (src := 1) (ix := 2) (dst := 0) (target := 2)
      (tys := callbackBody.locals) (ls := ls) (ts := ts) contract (page.keep view.toPreserve)
      below (Nat.lt_succ_self j) index fit measure (loan.live.keep view.toPreserve)
      rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨z, done, keep⟩ := ran
  refine ⟨z, done.thenDo ?_, view.trans keep⟩
  refine Steps.move (t := pc z 1 (word j) unset unset dead) rfl ?_
  refine Steps.move (t := pc z 2 (word j) unset dead dead) rfl ?_
  refine Steps.move (t := pc z 3 (word j) dead dead dead) rfl ?_
  exact Steps.one rfl

theorem oneBody [UnitEntry] {c : Callback} {s u z : StateTb} {v : Val} {t : TbTagVal}
    {fmt : Layout} {raw : Bytes} {n j amount : Nat}
    (reads : Reads c s u z j v t) (contract : Measures fmt raw n) (page : Page z v fmt raw n)
    (below : Below z.nextFrameId z.tbState.frames) (ref : Ref z accessorStruct v t)
    (index : j < n) (fit : amount < Retained.limit)
    (added : evalBinOp .addWithOverflow (usize j) (usize 1) = .ok (okVal (j + 1)))
    (measure : Retained.lengthOfPairs fmt raw n j (j+1) = some amount) :
    ∃ w, Steps selected (c.input s) (c.exit w v t amount) ∧ Stable z w := by
  have small : j + 1 < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans index page.header.fit) (by decide)
  let loaded := readBoth reads (Nat.lt_trans (Nat.lt_succ_self _) small) ref
  let ⟨y, x, math, keep, loan⟩ := exclusive (c := c) ref small added
  have still : Below y.nextFrameId y.tbState.frames := by
    rw [keep.frames]
    exact fun _ mem => Nat.lt_of_lt_of_le (below _ mem) keep.next
  let ⟨w, run, final⟩ := lengthOne (c := c) (t := t) contract (page.keep keep.toPreserve)
    still index fit measure loan
  exact ⟨w, loaded.thenDo (math.thenDo run), keep.trans final⟩

end Removals

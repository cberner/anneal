-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import RetLength

@[expose] public section

namespace Removals

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Captured Anneal.Redb Anneal.Redb.Retained.Fold

open Anneal.MirWp.ReadState Anneal.Redb.LeafField Anneal.Redb.LeafHeader

theorem total [UnitEntry] {a : Arguments} {s : StateTb} {n amount : Nat} {t : TbTagVal}
    {fmt : Layout} {raw : Bytes} (contract : Measures fmt raw n)
    (page : Page s a.handle fmt raw n) (h : Ready a s) (ref : Ref s accessorStruct a.handle t)
    (nonempty : 0 < n) (fit : amount < Retained.limit)
    (measure : Retained.lengthOfPairs fmt raw n 0 n = some amount) (cut kept : Nat) :
    ∃ z, Steps selected (a.atTotal s cut kept n t) (a.atBytes z cut kept amount) ∧ Stable s z := by
  let src := a.atTotal s cut kept n t
  have view : Stable s src := overlay _ _
  let ls := a.secondSlots cut kept unset unset unset unset dead
  let endAt := fun z => a.k.atPc z retainId 8 0
    (a.secondSlots cut kept unset (word amount) unset unset dead) a.tags
  have ran : ∃ z, Steps selected src (endAt z) ∧ Stable src z := by
    exact getLength (outer := a.k) (id := retainId) (src := 7) (ix := 1) (dst := 16) (target := 8)
      (tys := retainBody.locals) (ls := ls) (ts := a.tags) contract (page.keep view.toPreserve)
      h.below nonempty (Nat.le_refl _) fit measure (ref.live.keep view.toPreserve)
      rfl (fun _ => rfl) rfl rfl rfl (fun _ _ => rfl)
  let ⟨z, done, keep⟩ := ran
  have last : Steps selected (endAt z) (a.atBytes z cut kept amount) := by
    refine Steps.move (t := a.k.atPc z retainId 8 1
      (a.secondSlots cut kept unset (word amount) unset dead dead) a.tags) rfl ?_
    exact Steps.one rfl
  exact ⟨z, done.thenDo last, view.trans keep⟩

/-- Once the sum has returned, execute both num_pairs reads, the slice length,
both checked subtractions and the final construction of Retained. -/
theorem suffix [UnitEntry] {a : Arguments} {s : StateTb} {fmt : Layout} {raw : Bytes}
    {xs kept : List Entry} {ids : List Nat} {cut : Nat}
    (contract : Measures fmt raw xs.length)
    (page : Page s a.handle fmt raw xs.length) (h : Ready a s)
    (decoded : decodePage fmt raw = some (.leaf xs)) (fits : LeafFits fmt raw xs)
    (small : raw.length < Retained.limit) (len : ids.length = a.n.toNat)
    (edit : Retained.Erases 0 xs ids kept cut) :
    ∃ z, Steps selected (a.atCount s cut) (a.atResult z kept.length (payloadBytes kept)) ∧
      Stable s z := by
  have enough : payloadBytes xs < Retained.limit :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) fits.2.2.2) small
  have n : xs.length < Retained.limit := Nat.lt_of_le_of_lt fits.2.1 (by decide)
  have m : kept.length < Retained.limit :=
    Nat.lt_of_le_of_lt (by rw [edit.count]; exact Nat.le_add_right _ _) n
  have b : payloadBytes kept < Retained.limit :=
    Nat.lt_of_le_of_lt (by rw [edit.bytes]; exact Nat.le_add_right _ _) enough
  have nonempty : 0 < xs.length := by
    cases xs with
    | nil => exact False.elim (fits.1 rfl)
    | cons => exact Nat.zero_lt_succ _
  let ⟨_, countDiff, bytesDiff⟩ := edit.checked decoded fits small
  let ⟨u, first, ku⟩ := firstCount page.header h cut
  let ⟨v, measured, kv⟩ := length a (h.keep ku) cut xs.length ids.length len
    (Nat.lt_of_le_of_lt edit.summary.1 n)
  let subtract := count a v cut xs.length ids.length kept.length countDiff m
  let prior := ku.trans kv
  let ⟨w, tag, second, kw, ref⟩ := secondCount (page.header.keep prior.toPreserve)
    (h.keep prior) cut kept.length
  let middle := prior.trans kw
  let ⟨z, result, kz⟩ := total contract (page.keep middle.toPreserve) (h.keep middle)
    ref nonempty enough (Retained.measurements decoded fits).2 cut kept.length
  let last := payload a z cut kept.length (payloadBytes xs) (payloadBytes kept)
    bytesDiff (Nat.lt_of_le_of_lt edit.summary.2.1 enough) m b
  exact ⟨z, first.thenDo (measured.thenDo (subtract.thenDo (second.thenDo (result.thenDo last)))),
    middle.trans kz⟩

end Removals

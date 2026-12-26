-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsAggregate

@[expose] public section

namespace Insert.Make

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search

variable {s : StateTb} {a : Make} {raw : Bytes} {n : Nat}

/-- The captured constructor uses the backing page for the count. The
returned shared slice has its own fresh reborrow, with the same bytes. -/
theorem new (page : View s a.page a.loan raw)
    (below : Below s.nextFrameId s.tbState.frames) (limit : LimitedAt s.mem a.p)
    (ok : WidthsOk a.fmt) (read : readWord raw 2 2 = some n) :
    ∃ u t, Steps prog (a.initial s) (a.finished u n t) ∧ Stable s u ∧ View u a.page t raw := by
  unfold readWord at read
  cases Decidable.em (4 ≤ raw.length) with
  | inr short => rw [ite_eq_right short] at read; cases read
  | inl bound =>
    rw [ite_eq_left bound] at read
    have eq : wordValue (pairBytes raw) = n := Option.some.inj read
    have size : (pairBytes raw).length = 2 := slice_size (a := 2) bound
    have fit : Fits n := by
      rw [← eq]
      exact Nat.lt_trans (Header.word_bound size) (by decide)
    let ⟨w,first,keep⟩ := readCount page below limit bound
    rw [eq] at first
    have reloan : ∃ u t, Steps prog (a.lastBorrow w n) (a.readyPage u n t) ∧
        Stable w u ∧ Ref u bytes a.page t := by
      exact borrow (src := 1) (dst := 36)
        (ts' := fun t => a.tags .none .none .none .none t .none .none)
        (page.ref.keep keep.toPreserve)
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => rfl) rfl
    let ⟨u,t,next,last,arg⟩ := reloan
    have view := page.retag (keep.trans last).mem arg.live
    let ⟨z,y,made,stable,fresh⟩ := build (a := a) view ok fit
    exact ⟨z,y,first.thenDo (next.thenDo ((a.fields u t ok fit).thenDo
      (made.thenDo (a.cleanUp z n y)))),(keep.trans last).trans stable,fresh⟩

end Insert.Make

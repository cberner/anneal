-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LastPage
import FirstInsertClient
import UpdateResult
import WordOrder

namespace Last
open Spec Update Update.Machine Trusted.Framework Trusted.MirSemantics
open WriterPage (page)
open FirstInsert (key value image)
open Direct.Example (backend Cache)

-- Only free changes the store on this path. The handler accepts it
-- only for the captured receiver, page number and allocation tracker.
def charges (ids : List Nat) : List PageLog.Request :=
  ids.filterMap fun id => if id = 116 then some ⟨page, .retire⟩ else none

def retire (x y : Cache) :=
  Direct.Run backend (FirstInsert.c true) x (charges calls) y

-- Service 116 releases exactly this page. The cache may keep
-- different private flags. Every outcome retires the lease and
-- clears the page without disturbing other addresses.
private theorem released (x : Cache) :
    (∃ y, retire x y) ∧ ∀ y, retire x y →
      y.read = PageLog.put x.read page none ∧ y.live = PageLog.put x.live page none := by
  unfold retire
  rw [show charges calls = [⟨page, .retire⟩] from rfl]
  constructor
  · let y := Cache.mk (PageLog.put x.read page none)
      (PageLog.put x.live page none) true
    exact ⟨y, .step (out := none) (y := y) rfl ⟨rfl, rfl⟩ (.nil _)⟩
  · intro y run
    cases run with
    | step got publish tail =>
      cases tail
      cases Option.some.inj (show some none = _ from got)
      exact publish

-- Use the actual store and output of the first insertion. A new
-- activation of remove borrows the same key and opens the same
-- header and page bytes. Scratch allocations need not be shared.
def RoundTrip (first : Out) :=
  let e := FirstInsert.engine true
  let q := FirstInsert.input true
  let a := FirstInsert.adapter true
  let s := backend.read (a.held first.callerMem)
  EmptyEdit.Invoked e (FirstInsert.resume true) q first ∧
    Memory.root e.program 7 q first.callerMem = some (some ⟨page, 999, 1⟩) ∧
    Memory.root Hit.engine.program 11 input input.callerMem =
      Memory.root e.program 7 q first.callerMem ∧
    Memory.buffer first.callerMem (EmptyEdit.ptr 14) 64 = some (image true) ∧
    Memory.buffer input.callerMem (EmptyEdit.ptr 14) 64 =
      Memory.buffer first.callerMem (EmptyEdit.ptr 14) 64 ∧
    s page = some (image true) ∧
    (∃ y, retire (a.held first.callerMem) y) ∧
    ∃ h t, WellFormedTree (FirstInsert.c true) s h t ∧ t.root = page ∧
      t.rows = [(key true, value true)] ∧
      ∀ y, retire (a.held first.callerMem) y →
        y.read page = none ∧ y.live page = none ∧
        Output true (FirstInsert.c true) compareWords s h (some t)
          (key true) none (some (value true)) y.read none 0

theorem roundTrip : ∃ first, RoundTrip first := by
  obtain ⟨_, _, _, ⟨out, raw⟩, all⟩ := FirstInsert.exercise.1
  obtain ⟨ran, _, _, _, _, root, buf, _, h, t, pre, p, rows⟩ := all out raw
  refine ⟨out, ran, root, ?_, buf, ?_, ?_, (released _).1, h, t, pre, p, rows, ?_⟩
  · refine Eq.trans ?_ root.symm
    redb_kernel_refl
  · rw [buf]
    redb_kernel_refl
  · change backend.read (FirstInsert.store true
      ((FirstInsert.saved true out.callerMem).toNat != 0))
      page = some (image true)
    have saved : FirstInsert.saved true out.callerMem = true := decide_eq_true buf
    rw [saved]
    rfl
  · intro y run
    obtain ⟨read, live⟩ := (released _).2 _ run
    refine ⟨?_, ?_, ?_⟩
    · rw [read]; rfl
    · rw [live]; rfl
    have post : Valid (FirstInsert.c true) y.read 0 none := rfl
    refine output true (WordOrder.total { Direct.Example.cfg with valueWidth := some 8 })
      (t := some t) (after := none) (n := 0) pre post rfl rfl (by decide) ?_ ?_
    · rw [Update.singleton, rows]
      redb_kernel_refl
    · rw [Update.singleton, rows]
      redb_kernel_refl

end Last

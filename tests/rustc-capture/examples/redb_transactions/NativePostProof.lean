-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativePostClient

namespace MVCC.NativePost
open Reclaim Isolation NativePrepare ServiceOps

variable {M : Type} {a : Api M} {x y : World M} {s t : State}
  {purge : Nat} {ps ids : List Nat} {job : Outcome.Job}

theorem restart (ok : Primary a x s) : Linked a x.start s := by
  let ⟨⟨allocator, live⟩, current, _⟩ := ok.physical
  rw [ok.empty] at allocator
  let ⟨bits, m⟩ := allocator.shards
  refine ⟨⟨⟨allocator.hash, allocator.blocks, allocator.contents,
    ⟨bits, m.accurate, m.unique, m.member, m.bits⟩, allocator.tracker⟩,
      live⟩, current, fun _ => rfl⟩

theorem selected {b : Nat → Nat → Prop} (ok : Primary a x s)
    (once : ps.Nodup) (due : ∀ p, p ∈ ps → Driver.Due x.window purge x.disk p) :
    Extracted (prepare x (Writers.start x.db) a (.epilogue purge) b) x.work ps := by
  refine ⟨once, ?_⟩
  intro p mem
  let ⟨r, k, entry, family, row, hits⟩ := due p mem
  have old := survivesNow (ok.valid.sound.inventory.2 p r entry).2
  refine ⟨r, entry, ?_, k, row, ?_, True.intro⟩
  · change survives x.source.id _
    rw [ok.source]; exact old
  · exact ((Reclaim.bounds x.window b k 0 r.family).2.2 purge).mpr ⟨family, hits⟩

theorem checkedPrefix {j} (ok : Primary a x s) (once : ps.Nodup)
    (due : ∀ p, p ∈ ps → Driver.Due x.window purge x.disk p)
    (work : PrefixWork a x s purge j t ps) : Driver.PartialWork a x purge j ps :=
  ⟨fun _ _ => False, (Run.refine work ok.valid.ready ok.valid.sound
      ok.physical.aligned ok.physical.current (selected ok once due)).1⟩

theorem failed {p ps purge} (failure : Driver.Failure job) :
    success (Driver.select purge job (p :: ps)) ≠ true := by
  cases failure <;> intro h <;> cases h

theorem Next.resume (run : Next a x s purge ps ids job y t) (laws : Laws a)
    (ok : Primary a x s) (once : ps.Nodup)
    (due : ∀ p, p ∈ ps → Driver.Due x.window purge x.disk p) :
    Driver.Continue a x purge ids ps job y ∧
      (success (Driver.select purge job ps) = true → Linked a y t) := by
  cases run with
  | idle => exact ⟨.idle _, fun _ => ok.physical⟩
  | failure stop work =>
    exact ⟨.error stop (checkedPrefix ok once due work), fun h => False.elim (failed stop h)⟩
  | @save b mid t pin nonempty finish calls =>
    have early := (ok.valid.continueWriter ok.available).1.1
    have pick := selected (b := b.present) ok once due
    have same : Extracted
        (prepare x.start (Writers.start x.db) a (.epilogue purge) b.present)
        x.start.work b.extracted := by
      refine ⟨once, ?_⟩
      intro p m
      let ⟨r, old, valid, hit⟩ := pick.2 p m
      change survives x.source.id r at valid
      rw [ok.source] at valid
      exact ⟨r, old, valid, hit⟩
    let ⟨prepared, align, current⟩ := finish.prepare early.ready early.sound
      (restart ok) ok.closed rfl (fun _ => nonempty) same
    have adopted := (Run.refine finish.operations early.ready early.sound
      (restart ok).aligned (restart ok).current same).2.2.2
    have empty : ∀ p, b.finalWork.adopted p = none := fun p => adopted rfl p rfl
    have result := DirectDrain.law _ a x.start _ _ b pin.failed mid [] t laws early
      rfl prepared align current
      (fun _ => ⟨⟨.nil, fun _ h => by cases h⟩, empty⟩) (fun _ => ok.settled) calls
    refine ⟨.save b pin rfl prepared, ?_⟩
    intro success
    apply result.2.2.2
    cases mem : b.extracted with
    | nil => exact False.elim (nonempty mem)
    | cons p tail =>
      rw [mem] at success
      change (!pin.failed) = true at success
      rw [Bool.not_eq_true'] at success
      exact success

theorem law : Law := by
  intro M a x s purge sweep y t laws ok run
  cases run with
  | interrupted n table read calls =>
    let ⟨decode, check⟩ := (NativeSweep.law M x).2.2.2 purge _ _ table
    let ⟨actual, unique, due⟩ := check n
    rw [actual] at read
    cases read
    refine ⟨.failed decode ⟨_, _, (List.take_append_drop n _).symm, rfl⟩
      (checkedPrefix ok unique due calls), fun h => by cases h⟩
  | @scanned file rows ps ids job y t table read next =>
    let ⟨decode, check⟩ := (NativeSweep.law M x).2.2.2 purge _ _ table
    have result := check rows.length
    rw [List.take_length] at result
    rw [result.1] at read
    cases read
    let ⟨services, stay⟩ := next.resume laws ok result.2.1 result.2.2
    exact ⟨.scanned decode services, stay⟩

end MVCC.NativePost

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LastCheck
import UpdateVerify
import LastTree

namespace Last
open Spec Update Update.Machine Trusted.Framework Trusted.MirSemantics
open Hit (engine)

-- The table no longer has a root. Even with an empty page store
-- the shared handle still resolves the borrowed value. The caller
-- owes no delayed removal.
def Observed (out : Out) :=
  out = published ∧
    Memory.root engine.program 11 input out.callerMem = some none ∧
    Memory.value resolve (fun _ => none) out = some (some (FirstInsert.value true)) ∧
    Memory.owed resolve out = some none ∧
    Memory.value EmptyEdit.closed (fun _ => none) out = none ∧
    Memory.buffer out.callerMem (EmptyEdit.ptr 14) 64 = some (FirstInsert.image true)

private theorem snapshotChecked : Observed published := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> redb_kernel_refl

theorem exercise :
    (∃ first, RoundTrip first) ∧
    Memory.inputs input true = some [.word FirstInsert.keyWord] ∧
    EmptyEdit.Invoked engine resume input published ∧
    ∃ x, engine.initial input x ∧
      EmptyEdit.Calls engine resume published calls x ∧
      Run engine (Caller.serve engine resume) (.done (.returned published)) x ∧
      ∀ v, Run engine (Caller.serve engine resume) (.done (.returned v)) x →
        Observed v := by
  refine ⟨roundTrip, ?_, ?_⟩
  · redb_kernel_refl
  · have full := sequence
    unfold EmptyEdit.record at full
    cases boot : engine.boot input with
    | error => rw [boot] at full; cases full
    | ok x =>
      rw [boot] at full
      obtain ⟨trace, halt, levels⟩ := EmptyEdit.inspect full
      unfold EmptyEdit.Invoked Caller.invoke Caller.heights
      rw [boot]
      refine ⟨⟨Caller.finite trace.run, ?_, halt, levels⟩, x, boot, trace, trace.run, ?_⟩
      · exact fun _ _ ok => trace.agrees (Caller.sound ok)
      · intro v run
        rw [trace.agrees run]
        exact snapshotChecked

open Hit (c)
open WriterPage (page)
open FirstInsert (key value)
open Direct.Example (Cache backend)
open TreeFlow Dispatch

-- Use the actual held store of the successful insert. The next call
-- consumes its single row and publishes the retirement before return.
def Verified :=
  (∃ first, RoundTrip first ∧
    (FirstInsert.adapter true).held first.callerMem = prior) ∧
  task.Ready method init backend history ∧
  (∃ n, ∀ k, Caller.invoke engine resume input (n + k) = some published) ∧
  (∀ k v, Caller.invoke engine resume input k = some v → v = published) ∧
  version published.callerMem = 1 ∧
  Direct.Run backend c prior [⟨page, .retire⟩] retired ∧
  Memory.value resolve retired.read published = some (some (value true)) ∧
  Memory.root engine.program 11 input published.callerMem = some none ∧
  Memory.owed resolve published = some none ∧
  (∃ y, Direct.Release backend c retired job y) ∧
  ∀ y, Direct.Release backend c retired job y →
    y = retired ∧ y.read page = none ∧ y.live page = none ∧
    Output true c compareWords prior.read 0 (some tree)
      (key true) none (some (value true)) y.read none 0

private theorem applyLaw
    (law : Delete true c compareWords Hit.pick Hit.body (Output true c compareWords)) :
    Verified := by
  have possible : Direct.Primitive.Success action := submit _ trivial
  obtain ⟨j, w, g, q, ret, sub, top, finish, cut, ⟨⟨_, _, _, _⟩, launch, _⟩, _⟩ :=
    law Cache backend prior dir (Direct.Example.Pages.validBackend true)
      tracked 0 tree Hit.supply (key true) 999 starts (fun _ => rfl) possible
  have eq : (j, w, g) = (job, .leaf, Hit.root) :=
    (ret (fun z => z = (job, .leaf, Hit.root))).mp (submit _ rfl)
  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj eq
  obtain ⟨i, v, slot, item, events, drops, effect⟩ := cut
  change [0] = [i] at slot
  cases (List.cons.inj slot).1
  change some (key true, value true) = some (key true, v) at item
  cases Option.some.inj item
  have eq : q = schedule := Schedule.eq_of_fields events drops finish effect sub top
  subst q
  obtain ⟨ready, certified⟩ :=
    EmptyEdit.checker.2 _ _ task method init backend history prepared checked
  obtain ⟨out, n, works, only, count, run, ⟨old, header, removed, next, post⟩,
      bytes, root, due⟩ := certified _ launch
  obtain ⟨⟨first, trip⟩, _, invoked, _⟩ := exercise
  have agrees : published = out := only _ _ invoked.2.2.1
  subst out
  obtain ⟨_, _, _, _, _, seen, _⟩ := removed
  refine ⟨⟨first, trip, ?_⟩, ready, ⟨n, works⟩, only, count, run, bytes _ old,
    (root none header).1, due.2 _ _ _ _ _ _ seen, next, ?_⟩
  · have present : FirstInsert.saved true first.callerMem = true :=
      decide_eq_true trip.2.2.2.1
    change FirstInsert.store true
      ((FirstInsert.saved true first.callerMem).toNat != 0) = prior
    rw [present]
    rfl
  · intro y release
    obtain ⟨_, fixed, _, map⟩ := post y release
    have eq : y = retired := fixed rfl
    refine ⟨eq, ?_, ?_, map⟩ <;> rw [eq] <;> rfl

theorem verified : Verified := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, words, _⟩ := Update.verify
  exact applyLaw (words Hit.base).2.2.2.2

end Last

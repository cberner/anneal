-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushFrameSpec

namespace TableProgress.Flush
open Spec Point TableApi
open Dispatch (Data unit)
open TreeFlow (boolean)

def Reset (a : Owner) := ∀ pos removed pins poison rewrite buffer,
  let old := Data.fields [pos, .vector removed, pins, poison, rewrite, buffer]
  let fresh := Data.fields [absent, .vector [], pins, .word 1, absent, absent]
  Writes .taint [a.editor old] [] unit (a.editor fresh)

def tree (a : Owner) := Multi.tree a.pool a.root
def lower (a : Owner) (s pending : Data) := Data.fields [tree a, s, pending]
def upper (low tx : Data) (failed closed : Bool) :=
  Data.fields [low, tx, boolean failed, boolean closed]

def answer : Option Data → Data
  | none => ok unit
  | some e => err e

def effects (low tx : Data) (poison : Bool) : Option Data → List Event
  | some _ => [⟨.poison, [tx], unit⟩]
  | none => ⟨.cursorPoisoned, [low], boolean poison⟩ ::
    if poison then [⟨.poison, [tx], unit⟩] else []

-- close marks the wrapper closed before calling finish. Its implicit
-- destructor skips that call. A client dropping an open wrapper still
-- runs finish and observes poisoning, but discards its return value.
def Closed (low fresh : Data) (poison : Bool) (failure : Option Data) :=
  ∀ tx failed,
    let opened := upper low tx failed false
    let closed := upper low tx failed true
    let done := upper fresh tx failed true
    let dropped := upper fresh tx failed false
    let out := answer failure
    let es := Event.mk .finishCursor [low] (.fields [out, fresh]) :: effects fresh tx poison failure
    Writes .cursorFinish [opened] es out dropped ∧ Writes .cursorFinish [closed] es out done ∧
    Writes .cursorClose [opened] [⟨.cursorFinish, [closed], .fields [out, done]⟩] out done ∧
    DropSite .cursorClose opened ⟨.cursorFinish, [closed], .fields [out, done]⟩ out done ∧
    Writes .cursorDrop [done] [] unit done ∧
    Writes .cursorDrop [opened] [⟨.cursorFinish, [opened], .fields [out, dropped]⟩] unit dropped

-- The closure returns the editor after flush. Move that editor into
-- into_state, release its pages, and only then inspect the poison bit.
def Finalize (a : Owner) (u : Install) (before pos buffer : Data) (poison : Bool)
    (failure : Option Data) :=
  let next := u.apply a
  let drained : Owner := ⟨{next.pool with retired := []}, next.root⟩
  let after := state pos buffer poison
  let out := answer failure
  Run .intoState [next.editor after] [] after ∧
  Run .editPoisoned [next.editor after] [] (boolean poison) ∧
  (∀ it free, Multi.Drain next.pool next.root it free) ∧
  ∀ pending,
    let old := lower a before pending
    let fresh := lower drained after pending
    let es := [Event.mk .flushInsert [a.editor before, .word 0] (.fields [out, next.editor after]),
      ⟨.intoState, [next.editor after], after⟩, ⟨.drainFreed, [tree next], unit⟩]
    Writes .withCursor [old, unit] es out fresh ∧
    Writes .finishCursor [old] es out fresh ∧
    Run .cursorPoisoned [fresh] [] (boolean poison) ∧ Closed old fresh poison failure

-- No live run, a newly opened empty run, and an already poisoned
-- cursor each have an independent route out of both finalizers.
def Quiet (a : Owner) (pos : Data) (r : Pending) :=
  let fresh := state pos absent false
  let empty := { r with count := 0 }
  (∀ reseek, Idle a pos r reseek) ∧
  Finalize a a.unchanged fresh pos absent false none ∧
  Finalize a a.unchanged (state pos (present empty.box) false) pos absent false none ∧
  ∀ buffer, Finalize a a.unchanged (state pos buffer true) pos buffer true (some (.tagged 4 []))

end TableProgress.Flush

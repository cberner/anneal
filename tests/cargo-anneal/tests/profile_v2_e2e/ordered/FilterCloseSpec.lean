-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiStepSpec

namespace TableProgress.Filter
open Spec Point TableApi
open Dispatch (Data unit)
open TreeFlow (boolean)

structure Context where
  range : Data
  predicate : Data

inductive Phase where
  | running
  | closed (lost : Bool)
  | errored (lost : Bool)

def previous := Data.tagged 4 []

def Phase.code : Phase → Data
  | .running => .tagged 0 []
  | .closed _ => .tagged 1 []
  | .errored _ => .tagged 2 []

def Phase.failed : Phase → Bool
  | .running => false
  | .closed b | .errored b => b

def Context.self (c : Context) (p : Phase) := Data.fields
  [c.range, c.predicate, .word 0, p.code, boolean p.failed]

def side : Scan.Side → Data
  | .front => .tagged 0 []
  | .back => .tagged 1 []

def answer : Option Data → Data
  | none => ok unit
  | some e => err e

-- close evaluates both ends, even on failure. It reports the first
-- error but records the loss of pending work even on an Ok return.
structure Finish where
  front : Option Data
  back : Option Data
  poisoned : Bool
  mid : Data
  last : Data

def Finish.error (f : Finish) := f.front.or f.back

def returned (out updated : Data) := Data.fields [out, updated]

-- The back flush takes the front's returned range. All later uses,
-- including a repeated close after an error, observe the final loan.
def Context.view (c : Context) (f : Finish) (p : Phase) :=
  let range := match p with | .running => c.range | _ => f.last
  Context.self ⟨range, c.predicate⟩ p

def Finish.events (f : Finish) (c : Context) : List Event :=
  [⟨.flushEnd, [c.range, side .front], returned (answer f.front) f.mid⟩,
   ⟨.flushEnd, [f.mid, side .back], returned (answer f.back) f.last⟩]

def Finish.close (f : Finish) (c : Context) : Phase → List Event
  | .running => f.events c ++ if f.error.isSome then []
      else [⟨.rangePoisoned, [f.last], boolean f.poisoned⟩]
  | _ => []

def Phase.after (f : Finish) : Phase → Phase
  | .running => .closed (f.error.isSome || f.poisoned)
  | p => p

def Phase.result (f : Finish) : Phase → Data
  | .running => answer f.error
  | .closed false => ok unit
  | _ => err previous

def closing (c : Context) (f : Finish) (p : Phase) : Event :=
  ⟨.extractClose, [c.view f p], returned (p.result f) (c.view f (p.after f))⟩

def publicHandle (v : Data) (tx : Option Data) := Data.fields [v, tx.elim absent present]

def poison (tx : Option Data) (lost : Bool) : List Event :=
  match tx, lost with
  | some t, true => [⟨.poison, [t], unit⟩]
  | _, _ => []

def Shutdown (c : Context) (f : Finish) (p : Phase) :=
  let next := p.after f
  let v := c.view f p
  Writes .extractClose [v] (f.close c p) (p.result f) (c.view f next) ∧
  Writes .extractDrop [v] [closing c f p] unit (c.view f next) ∧
  ∀ tx, let old := publicHandle v tx
        let new := publicHandle (c.view f next) tx
        Writes .publicClose [old] [closing c f p] (p.result f) new ∧
        Writes .publicDrop [old] (closing c f p :: poison tx next.failed) unit new

-- close takes self by value. Its implicit public destructor closes the
-- returned inner iterator again, then the field destructor sees that
-- same final range. Neither second close may replay the two flushes.
def AfterClose (c : Context) (f : Finish) (p : Phase) := ∀ tx,
  let next := p.after f
  let v := c.view f next
  let old := publicHandle (c.view f p) tx
  let new := publicHandle v tx
  let again := closing c f next
  DropSite .publicClose old (closing c f p) (p.result f) new ∧
  Writes .publicDrop [new] (again :: poison tx next.failed) unit new ∧
  Writes .extractDrop [v] [again] unit v

-- Dropping an open handle, closing then dropping, and dropping the
-- inner iterator after its enclosing wrapper all have finite paths.
def Finalize (c : Context) (f : Finish) (p : Phase) :=
  Writes .rangeClose [c.range] (f.events c) (answer f.error) f.last ∧
  Shutdown c f p ∧ Shutdown c f (p.after f) ∧ (p.after f).after f = p.after f ∧
  AfterClose c f p

def Latch (c : Context) (f : Finish) (p : Phase) :=
  Writes .latchError [c.view f p] [closing c f p] unit (c.view f (.errored (p.after f).failed))

end TableProgress.Filter

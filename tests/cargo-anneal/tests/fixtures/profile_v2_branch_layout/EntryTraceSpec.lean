-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryStepSpec

namespace Direct
open Spec Dispatch PageLog PlanDelete TreeFlow TreeFlow.Grow

-- The log includes arguments and results. The projected value of
-- the root cell survives jumps, calls and drops. Only the controller
-- itself and finish_deletion can change that cell. In the latter
-- case require a checked path through the callee's root write.
-- Record the remaining drops after drop elaboration, including
-- releases of writable pages via the page service.
inductive Execute (c : Config) (b : List Block) (effect : Option Data) :
    Nat → Regs → List Event → List Data → Data → Data → Prop where
  | jump {i s t j es ds v root} : step b i s = some (t, .jump j) →
    Execute c b effect j t es ds v root →
    Execute c b effect i s es ds v root
  | check {i s t p j es ds v root} : step b i s = some (t, .check p j) →
    p → Execute c b effect j t es ds v root →
    Execute c b effect i s es ds v root
  | drop {i s t x j es ds v root} : step b i s = some (t, .drop x j) →
    Execute c b effect j t es ds v root →
    Execute c b effect i s es (x :: ds) v root
  | call {i s t id xs dst j x es ds v root} :
    step b i s = some (t, .call id xs dst j) →
    Execute c b effect j (set t dst (some x)) es ds v root →
    Execute c b effect i s (.call id xs x :: es) ds v root
  | finish {i s t reply n dst j new es ds v root} :
    step b i s = some (t, .finish [helper c, reply, .word n] dst j) →
    effect = some new → (∃ events, Finish.Write c reply n events new) →
    Execute c b effect j
      (set (set t 1000 (some new)) dst (some (success unit))) es ds v root →
    Execute c b effect i s (Driver.finish c reply n :: es) ds v root
  | done {i s t v root} : step b i s = some (t, .done v root) →
    Execute c b effect i s [] [] v root

-- The specified return and cell must occur. They also characterize
-- every execution with these callback answers, regardless of its
-- sequence of drops.
def Returns (c : Config) (b : Instance) (s : Regs) (effect : Option Data)
    (es : List Event) (ds : List Data) (out root : Data) :=
  Execute c b.code effect 0 s es ds out root ∧
  ∀ xs value header, Execute c b.code effect 0 s es xs value header →
    xs = ds ∧ value = out ∧ header = root

def spawn (c : Config) (q : Page) (k v page : Bytes) :=
  let off := keyStart c 1 + k.length
  let w := Event.call Site.keyWidth [] (width c.keyWidth)
  [w, w, newLeaf c 1, .call Site.pushPair [leafBuilder, .bytes k, .bytes v] unit,
   .call Site.buildLeaf [leafBuilder] (success (writable q)),
   .call Site.writtenMemory [writable q] (.page page), w, w,
   .call Site.newLeafView [.page page, width c.keyWidth, width c.valueWidth]
     (view c page),
   .call Site.firstValue [view c page] (.word off),
   .call Site.builtNumber [writable q] (num q), newGuard q off v.length,
   setRoot q 999 1]

def create (b : Instance) (c : Config) (q : Page) (k v page : Bytes) :=
  Returns c b (initial c (.bytes k) (.bytes v) absent) none
    (spawn c q k v page) [] (success (.fields [absent, guard 0]))
    (present (header q 999 1))

-- Both the old length and the old checksum come from the header.
-- A split adds the second child of exactly the returned pair.
def promote (b : Instance) (a : Source) (r : Result) (x : Child) :=
  let n := r.length a.n
  let s := initial a.c (.bytes a.k) (.bytes a.v)
    (present (header a.p a.sum.toNat a.n))
  let finish := setRoot x.1 x.2.toNat n
  let ret := success (.fields [r.saved, r.inserted])
  let cell := present (header x.1 x.2.toNat n)
  match r.sibling with
  | none => Returns a.c b s none (start a r ++ [finish]) [] ret cell
  | some (k, y) =>
    Returns a.c b s none
      (start a r ++ [Event.call Site.keyWidth [] (width a.c.keyWidth),
        Branch.create a.c 2, pushChild r.left, pushKey Site.pushBorrowed k,
        pushChild y] ++ Branch.build x.1 ++ [finish])
      [writable x.1, .bytes k] ret cell

def empty (b : Instance) (c : Config) (key : Bytes) (allow : Bool) :=
  Returns c b (Driver.initial c key allow absent) none [] []
    (success absent) absent

def miss (b : Instance) (c : Config) (p : Page) (page key : Bytes)
    (sum n : Nat) (allow : Bool) :=
  let old := present (header p sum n)
  Returns c b (Driver.initial c key allow old) none
    [Driver.loaded c p page, Driver.descend c p page key allow false (subtree p)]
    [] (success absent) old

def remove (b : Instance) (c : Config) (p : Page) (page key : Bytes)
    (sum n : Nat) (allow : Bool) (res root : Data) :=
  let old := present (header p sum n)
  Returns c b (Driver.initial c key allow old) (some root)
    [Driver.loaded c p page, Driver.descend c p page key allow true res,
     Driver.finish c res (n - 1)]
    [] (success (Driver.found true)) root

end Direct

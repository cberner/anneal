-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutFrameSpec

namespace MutCursor
open Scan (Address Data Regs actuals load save unit absent present)

-- Events give both sides of each call left at the data and storage
-- boundary. A trace fixes the site, exact argument values, reply and
-- all mutable outputs. The caller must realize these finite services.
structure Event where
  site : Site
  args : List Data
  out : Data
  changes : List Data

inductive Return where
  | plain (dst : Nat)
  | wrap (tag dst : Nat)
  | discard
  | detach (root : Address) (dst : Nat)

structure Link where
  args : List Data
  addrs : List Address
  result : Return
  pc : Nat

private def put (s : Regs) (i : Nat) (v : Data) : Regs :=
  fun j => cond (Nat.beq i j) (some v) (s j)

def resume (s : Regs) (f : Link) (out : Data) (changes : List Data) : Option Regs := do
  let t ← Scan.writeBack s f.addrs changes
  match f.result with
  | .plain dst => some (put t dst out)
  | .wrap n dst => some (put t dst (.tag n [out]))
  | .discard => some t
  | .detach addr dst =>
    -- CursorTree::cursor loans its root to the temporary cursor. On
    -- return from the closure, write the resulting header through that
    -- loan. The caller still has to take the state out of the cursor.
    let [.fields (.shared root :: _)] := changes | none
    some (put (← save t addr (.shared root)) dst out)

inductive Exit where
  | jump (pc : Nat)
  | choice (p : Prop) (yes no : Nat)
  | check (p : Prop) (pc : Nat)
  | call (m : Method) (f : Link)
  | event (site : Site) (f : Link)
  | done (v : Data)

abbrev Transition := Option (Regs × Exit)

def result (s : Regs) (dst pc : Nat) (v : Data) : Transition :=
  some (put s dst v, .jump pc)

def invoke (s : Regs) (r : Return) (pc : Nat) (m : Method) (args : List Data) :
    Transition := do
  let (vs, addrs) ← actuals s args
  some (s, .call m ⟨vs, addrs, r, pc⟩)

def service (s : Regs) (dst pc : Nat) (site : Site) (args : List Data) :
    Transition := do
  let (vs, addrs) ← actuals s args
  some (s, .event site ⟨vs, addrs, .plain dst, pc⟩)

private def applied : Nat → Option Method
  | 100 => some .lowerBody
  | 101 => some .upperBody
  | 102 => some .reseek
  | 103 => some .applyBody
  | 104 => some .endBody
  | 105 => some .beforeBody
  | 106 => some .afterBody
  | 107 => some .inspectRight
  | 108 => some .inspectLeft
  | 109 => some .moveRight
  | 110 => some .moveLeft
  | 111 => some .deleteRight
  | 112 => some .deleteLeft
  | _ => none

def mapped (s : Regs) (dst pc : Nat) : Data → Data → Transition
  | .tag 0 [], _ => result s dst pc absent
  | .tag 1 [x], f@(.tag 114 []) => invoke s (.wrap 1 dst) pc .guards [f, x]
  | .tag 1 [x], .tag 115 [.alias a] => invoke s (.wrap 1 dst) pc .remember [.alias a, x]
  | .tag 1 [x], f@(.tag 116 [_]) => invoke s (.wrap 1 dst) pc .addKey [f, x]
  | .tag 1 [x], f@(.tag 117 []) => invoke s (.wrap 1 dst) pc .copyKey [f, x]
  | .tag 1 [x], f@(.tag 118 []) => invoke s (.wrap 1 dst) pc .copyFirst [f, x]
  | _, _ => none

def blankState :=
  Data.fields [absent, .fields [], .bits 0, .bits 0, absent, absent]

-- Keep the observable fields of the tree and the reborrowed cursor.
-- Allocator and transaction identities stay fixed in a history. Draining
-- the deferred free list must preserve every still-live guard and page.
def tree (root : Data) :=
  Data.fields [.shared root, .resolver, .hidden 0, .hidden 1, .hidden 2, unit, unit]

def active (root state : Data) :=
  Data.fields [.shared root, .shared .resolver, .hidden 2, .hidden 0, state, unit, unit, unit]

def attach (s : Regs) (dst pc : Nat) (a : Address) (state : Data) : Transition := do
  let .fields [.shared root, .resolver, _, _, _, _, _] ← load s a | none
  let loan := Data.alias ⟨a.slot, a.fields ++ [0]⟩
  result (put s 2000 loan) dst pc (active root state)

def applyCursor (s : Regs) (dst pc : Nat) : List Data → Transition
  | [f@(.tag n _), .fields [.alias a]] => do
    let .alias loan ← s 2000 | none
    invoke s (.detach loan dst) pc (← applied n) [f, .alias a]
  | _ => none

-- The temporary MutateHelper borrows the header. The mutable argument
-- of pop or splice is a loan of this helper, so follow both addresses.
def mutator (s : Regs) (dst pc : Nat) (a : Address) : Transition := do
  let .fields [_, _, _, _, .fields [_, _, _, _, .tag 0 [], .tag 0 []], _, _, _]
    ← load s a | none
  result s dst pc (.alias ⟨a.slot, a.fields ++ [0]⟩)

def update (s : Regs) (dst pc : Nat) (site : Site) : List Data → Transition
  | .alias a :: xs => do
    let .alias root ← load s a | none
    service s dst pc site (.alias root :: xs)
  | _ => none

end MutCursor

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ForwardSpec

namespace Update.Machine
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
open Spec Dispatch TreeFlow TreeEdit PageLog PlanDelete

variable {σ τ : Type}

-- One step of the controller consumes at most the next callback
-- or destructor. A finish callback must agree with the scheduled
-- effect as well as the path through the root builder.
inductive Take (c : Config) (effect : Option Data) (t : Regs) :
    Direct.Transfer → List Event → List Data →
    Nat → Regs → List Event → List Data → Prop where
  | jump {j es ds} : Take c effect t (.jump j) es ds j t es ds
  | check {p j es ds} : p → Take c effect t (.check p j) es ds j t es ds
  | drop {v j es ds} : Take c effect t (.drop v j) es (v :: ds) j t es ds
  | call {id xs dst j v es ds} : Take c effect t (.call id xs dst j)
    (.call id xs v :: es) ds j (Direct.set t dst (some v)) es ds
  | finish {reply n dst j new es ds} :
    effect = some new → (∃ events, Finish.Write c reply n events new) →
    Take c effect t (.finish [helper c, reply, .word n] dst j)
      (Driver.finish c reply n :: es) ds j
      (Direct.set (Direct.set t 1000 (some new)) dst (some (success unit))) es ds

def Received (e : Engine σ) (a : Adapter σ τ) (c : Config)
    (s : Schedule) (endOfBlock y : σ) (path : List (σ × σ))
    (t next : Regs) : Direct.Transfer → Prop
  | .jump _ => CoreResult e a.abi endOfBlock y t
  | .check _ _ => True
  | .drop v _ => Dropping e a.abi endOfBlock v
  | .call _ xs dst _ =>
    Incoming e a.abi endOfBlock xs ∧ a.abi.reg y dst = next dst
  | .finish xs dst _ =>
    Incoming e a.abi endOfBlock xs ∧ a.abi.reg y dst = some (success unit) ∧
    a.abi.cell y = s.effect ∧ path.all a.abi.valid = true ∧
    path.flatMap a.abi.replay = s.finish ∧
    ∃ reply n new, xs = [helper c, reply, .word n] ∧ s.effect = some new ∧
      Finish.Write c reply n (path.flatMap a.abi.write) new
  | .done _ _ => False

-- Bind the physical transitions to the selected callback. The prefix
-- of statements in this block preserves the private transaction.
def Settled (a : Adapter σ τ) (db : Direct.Backend τ) (c : Config)
    (q : Schedule) (op : Direct.Transfer) (x z : σ)
    (path : List (σ × σ)) (rs pending : List Request) :=
  a.state z = a.state x ∧ Pays a db c path ∧
    path.flatMap a.published = q.due op ∧ rs = q.due op ++ pending

-- This predicate describes an ABI invariant at the entry to a block.
-- The two lists of events and drops are the unconsumed suffixes.
abbrev WorkerInv (σ : Type) :=
  Nat → Regs → List Event → List Data → List Request → σ → Prop

-- The adapter handles one block on a related state. The return rule
-- does not prescribe the value, the root or the store. It checks
-- the two reads at the last instruction and requires no debt left.
structure Controller (e : Engine σ) (a : Adapter σ τ) (db : Direct.Backend τ)
    (c : Config) (id : Nat) (b : Direct.Instance) (q : Schedule)
    (live : WorkerInv σ) : Prop where
  advance : ∀ pc s es ds rs x t op j u tail rest,
    live pc s es ds rs x →
    Direct.step b.code pc s = some (t, op) →
    Take c q.effect t op es ds j u tail rest →
    ∃ z y path pending, Lead e id pc 0 x z ∧
      Segment e a.service (e.depth z) z y path ∧
      Received e a c q z y path t u op ∧
      Settled a db c q op x z path rs pending ∧
      live j u tail rest pending y
  close : ∀ pc s rs x t v root, live pc s [] [] rs x →
    Direct.step b.code pc s = some (t, .done v root) →
    ∃ z, Lead e id pc 0 x z ∧ ReturnsAt e id z ∧
      a.validExit z ∧ a.abi.reg z 0 = some v ∧ a.abi.cell z = some root ∧
      rs = [] ∧ a.state z = a.state x

end Update.Machine

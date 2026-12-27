-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryResponseSpec

namespace Direct.Replay
open Spec Dispatch TreeFlow TreeFlow.RemovePath

-- Re-run finish_deletion with only the service calls as inputs.
-- Use the cuts from Publish.rebuilt and Publish.retained, also
-- forgetting the reader temporaries before borrowing the tracker.
-- No cut can select a result or change the cell.
def live (pc : Nat) (s : Regs) :=
  match pc with
  | 11 => Dispatch.keep s [1, 2, 3, 10, 11, 12, 1000]
  | 40 => Dispatch.keep s [1, 2, 3, 79, 80, 91, 1000]
  | 47 => Dispatch.keep s [1, 2, 3, 79, 80, 108, 1000]
  | 68 => Dispatch.keep s [1, 2, 3, 10, 11, 12, 39, 1000]
  | _ => s

-- Dispatch.step leaves the tracker operation to its caller. Execute
-- that one receiver borrow here using the captured operands and the
-- captured destination, including its continuation block.
def stepAt (byte : Bool) (pc : Nat) (s : Regs) : Dispatch.Block := do
  let bb ← (Publish.finish byte).basicBlocks[pc]?
  let t ← statements s bb.statements
  match bb.terminator with
  | .coreCall .arcServiceRef ops ⟨dst, []⟩ (some j) .unreachable =>
    let [.token 6] ← operands t ops | none
    some (put t dst (some tracking), .jump j)
  | term => Dispatch.finish t term

def tick (byte : Bool) (pc : Nat) (s : Regs) : Dispatch.Block :=
  stepAt byte pc (live pc s)

-- No rule accepts the installed root. At the header call discard
-- the response field and compute the constructor on its actual inputs.
-- Only the value read back from cell 1000 at return is observable.
inductive Ended (byte : Bool) : Dispatch.Block → List Event → Data → Prop where
  | jump {s j es v} : Ended byte (tick byte j s) es v →
    Ended byte (some (s, .jump j)) es v
  | check {s p j es v} : p → Ended byte (tick byte j s) es v →
    Ended byte (some (s, .assert_ p j)) es v
  | yes {s p i j es v} : p → Ended byte (tick byte i s) es v →
    Ended byte (some (s, .choice p i j)) es v
  | no {s p i j es v} : ¬p → Ended byte (tick byte j s) es v →
    Ended byte (some (s, .choice p i j)) es v
  | call {s id args dst j x es v} :
    Ended byte (tick byte j (put s dst
      (if Nat.beq id 44 then newHeader byte args else some x))) es v →
    Ended byte (some (s, .invoke id args dst j)) (.call id args x :: es) v
  | done {s v} : s 1000 = some v → Ended byte (some (s, .done (success unit))) [] v

def services (byte : Bool) (c : Config) (n : Nat) (r : Reply) (grant : Page) :
    List Event :=
  match r with
  | .empty => []
  | .tree q => [Publish.set q 999 n]
  | .child x => [Publish.set x.1 x.2.toNat n]
  | .leaf j => Publish.read byte j.a ++ Publish.leaf byte j.a j.sel
  | .branch b => Publish.branch byte c b grant n

def Stored (byte : Bool) (c : Config) (n : Nat) (r : Reply) (grant : Page)
    (old cell : Data) :=
  Ended byte (tick byte 0 (Finish.initial c old r.arg n))
    (services byte c n r grant) cell

end Direct.Replay

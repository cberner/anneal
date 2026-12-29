-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PhysicalDriver
import GuardDrop

namespace MVCC.HeldGuard
open Isolation PhysicalDriver
open ServiceOps (State)

variable {M : Type}

-- The borrowed page and this table's map are off limits to sibling
-- operations. A reader is unrestricted. None of the operations can
-- publish the borrowed page or discard the writer before the drop.
def respects (p : Nat) (x y : World M) : Event M → Prop
  | .read _ => True
  | .admin => Delayed.Untouched p x y
  | .change c => Delayed.Untouched p x y ∧
    ∀ w, x.active w → c.data = w.version.user.data
  | _ => False

inductive Wait (a : Api M) (x : World M) (s : State) (p : Nat) :
    List (Driver.Input M) → World M → State → Prop where
  | nil : Wait a x s p [] x s
  | snoc {xs y t e z u} (past : Wait a x s p xs y t)
      (op : Invoke a y t (.client e) z u) (other : respects p y z e) :
      Wait a x s p (xs ++ [.client e]) z u

def Drop (a : Api M) (x : World M) (s : State) (xs : List (Driver.Input M))
    (y : World M) (t : State) (p : Nat) (w : Draft M) :=
  ∀ raw : Blob, Pages.capacity a.config.size p = raw.length →
  let j := y.work.write p raw
  ∀ k old directory table system m,
    a.present j.disk.arena.store directory →
    a.update y.store (a.effective y.store w.version.user.root w.pending)
      w.version.user.data k none (some old) j.disk.arena.store table m →
    let c := change (.update k none (some old)) directory m system j (some table)
    let z := y.edit w c j
    let input := xs ++ [.client (.change c)]
    Run a x s input z t ∧ Driver.Run a x input z ∧
      ∀ v, Protects y v →
        Preserves a.config.links (seed v.root) y.store z.store

def Law :=
  ∀ M (a : Api M) x s p xs y t w, Laws a → Valid a x → NativeDispatch.Usable a x s →
    x.active w → MemoryOps.allowed s.alloc p .remove true = some .edit →
    Wait a x s p xs y t →
      Delayed.Interval a p x (xs.map Driver.Input.event) y ∧
      y.store p = x.store p ∧ MemoryOps.allowed t.alloc p .remove true = some .edit ∧
      ∃ v, y.active v ∧ v.version.user.id = w.version.user.id ∧
        v.version.user.data = w.version.user.data ∧ Drop a x s xs y t p v

end MVCC.HeldGuard

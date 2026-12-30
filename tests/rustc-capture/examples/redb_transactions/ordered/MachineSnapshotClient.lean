-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MachineSnapshot

namespace MVCC.MachineSnapshot.Client
open PublicMap PublicIsolation MachineHistory
open GuardOps (State)

variable {M N E : Type} {i : OpenImage.Calls M N E} {r : ReadService.Replies}
  {f : File} {x y z : State} {s t u : ServiceOps.State}
  {c d l : RangeLog.Ledger} {xs ys : List Item} {g k : Handle} {a b : Snap}

theorem answers (openRead : Opened f x s c i r)
    (left : Keeps f x s c xs y t d g a) (right : Keeps f x s c ys z u l k b)
    {q one two} (first : QueryCalls.Reply f y.store a.root q one)
    (second : QueryCalls.Reply f z.store b.root q two) :
    one = two ∧ PhysicalDriver.Protected (api f) y t a ∧ PhysicalDriver.Protected (api f) z u b := by
  obtain ⟨_, _, _, _, _, _, each, both⟩ := openRead.compare
  have same := both _ _ _ _ _ _ _ _ _ _ _ _ left right
  exact ⟨same.unique _ _ _ first second, (each _ _ _ _ _ _ left).2.held.safe.protectedPages,
    (each _ _ _ _ _ _ right).2.held.safe.protectedPages⟩

end MVCC.MachineSnapshot.Client

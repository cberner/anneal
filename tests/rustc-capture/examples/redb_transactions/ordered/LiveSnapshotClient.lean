-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LiveSnapshot

namespace MVCC.LiveSnapshot.Client
open Isolation PublicMap PublicIsolation PublicAnswers
open GuardOps (State)

variable {f : File} {x y z : State} {s t u : ServiceOps.State}
  {c d r : RangeLog.Ledger} {xs zs : List LiveDriver.Item} {g k : Handle} {a b : Snap}

-- No equality of the eventual database states or owner names is
-- needed. Compare a point or complete range on the surviving handles.
theorem same (read : CanRead f x s c)
    (one : Keeps f x s c xs y t d g a) (two : Keeps f x s c zs z u r k b)
    {q : Query} {left right : Answer} (valid : Request q)
    (first : Ask f x y t g d q left) (last : Ask f x z u k r q right) :
    left = right := by
  obtain ⟨stack, run⟩ := read.1
  obtain ⟨_, _, _, _, _, _, each, _⟩ := (read.2 stack run).result
  have l := ((each _ _ _ _ _ _ one).2.2 q valid _).mp first
  have r := ((each _ _ _ _ _ _ two).2.2 q valid _).mp last
  exact l.2.2.trans r.2.2.symm

theorem held (read : CanRead f x s c) (one : Keeps f x s c xs y t d g a) :
    a = x.current.user ∧ PhysicalDriver.Protected (api f) y t a ∧
    GuardOps.references y a.id ≠ none := by
  obtain ⟨stack, run⟩ := read.1
  obtain ⟨_, _, _, _, _, _, each, _⟩ := (read.2 stack run).result
  have safe := (each _ _ _ _ _ _ one).2.1.held.safe
  exact ⟨safe.original, safe.protectedPages, safe.tracked⟩

end MVCC.LiveSnapshot.Client

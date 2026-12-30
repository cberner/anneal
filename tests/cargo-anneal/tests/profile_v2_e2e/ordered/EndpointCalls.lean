-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EndpointSpec
import TableMetadata

namespace TableRead.Edge
open Spec Dispatch Trusted.MirAst

private theorem insert {inner other}
    (a : Point.Functional inner) (b : Point.Functional other)
    (p : Program) (i : Nat) : Point.Functional (install p i inner other) := by
  intro id args x y
  unfold install
  split
  · exact uniqueRun a
  · exact b id args x y

private theorem unique {ask} (det : Point.Functional ask)
    (p : Program) (fixed last : Bool) (n : Nat) :
    Point.Functional (calls p fixed last ask n) := by
  have leaf := insert det (insert (show Point.Functional closed from
    fun _ _ _ _ h => False.elim h) det p (guard fixed)) p 35
  induction n with
  | zero => exact leaf
  | succ _ ih => exact insert ih leaf _ _

theorem result {p fixed last c s fault name t x}
    (run : Read p fixed last c s fault name t x) :
    ∀ out, Read p fixed last c s fault name t out ↔ out = x := by
  have det : Point.Functional (raw c s fault) :=
    fun _ _ _ _ a b => Option.some.inj (a.symm.trans b)
  intro out
  exact ⟨fun r => uniqueRun (fun _ _ _ _ a b =>
    uniqueRun (unique det _ _ _ _) a.2 b.2) r run, fun eq => eq.symm ▸ run⟩

theorem wrap {tb fixed last c s fault x} (name : Data) (t : List Data)
    (tree : RunAt (program tb) (start fixed last)
      (calls (program tb) fixed last (raw c s fault) 128) [.fields t] x) :
    Read (program tb) fixed last c s fault name (.fields t) x := by
  cases tb <;> cases fixed <;> cases last <;>
    exact ⟨_, rfl, rfl, rfl, [Event.call _ _ x],
      .tick rfl .call (.done rfl rfl), .cons ⟨rfl, tree⟩ .nil⟩

theorem vacant (tb fixed last c s name req) :
    Reads (program tb) fixed last c s name req none := by
  intro fault
  apply result
  apply wrap
  cases tb <;> cases fixed <;> cases last <;>
    exact ⟨_, rfl, rfl, rfl, [], .tick rfl .jump
      (.tick rfl .jump (.done rfl rfl)), .nil⟩

abbrev Visit (tb fixed last : Bool) (c : Config) (s : Store) (fault : Point.Fault)
    (n : Nat) (tree : Data) (r : Point.Snapshot) (d : Nat) (out : Data) :=
  RunAt (program tb) (helper fixed last)
    (calls (program tb) fixed last (raw c s fault) n)
    [tree, r.handle, .word d] out

theorem cached {tb fixed last c s fault x}
    (req : Point.ReadArgs) (r : Point.Snapshot) (size : Nat) (name : Data)
    (visit : Visit tb fixed last c s fault 127 (Point.cached req r size) r 0 x) :
    Read (program tb) fixed last c s fault name (Point.cached req r size) x := by
  apply wrap
  cases tb <;> cases fixed <;> cases last <;>
    exact ⟨_, rfl, rfl, rfl,
      [.call 22 [r.handle] r.handle, .call _ _ x],
      .tick rfl .jump (.tick rfl .call (.tick rfl .call
        (.tick rfl .jump (.done rfl rfl)))),
      .cons rfl (.cons visit .nil)⟩

end TableRead.Edge

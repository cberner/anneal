-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import HeldGuard
import GuardDropProof
import PhysicalSequence

namespace MVCC.HeldGuard.Client
open Isolation Isolation.Schedule Anneal.Redb PhysicalDriver.Client

def checks : List (Driver.Input Map) :=
  [.client (.read (.begin 0)), .client (.read (.attach 0 transaction table))]

-- A pending delete holds the new leaf. The table attached to the
-- reader of the previous version keeps its two old rows after Drop.
theorem release (law : Law) :
    Driver.Run db privateCopy (checks ++ [.client (.change Compound.eraseOne)])
      Compound.edited ∧
    opened.store 1 = some (data 44) ∧ Compound.edited.store 1 = some raw ∧
    db.read Compound.edited.store snapshot.root allRows (.rows oldRows) := by
  have laws := Maps.laws dir ord
  let ⟨ok, link⟩ := PhysicalDriver.starts starting
  have valid := written.1.refine laws ok (fun _ => link)
  have wait : Wait db privateCopy copied 1 checks opened copied :=
    .snoc (.snoc .nil (.read .begin) True.intro)
      (.read (.attach transaction .table (g := reg [transaction])
        rfl (.head _) True.intro rfl)) True.intro
  let ⟨_, _, _, v, live, _, _, drop⟩ := law _ _ _ _ _ _ _ _ Post.toClose laws
    valid.2.1 valid.2.2 rfl rfl wait
  have eq : Post.toClose = v := Option.some.inj live
  subst v
  have step := drop raw rfl [3] [44] (root 0) Compound.shrunk none single rfl
  have leafOk := singleLeaf (s := Compound.released.disk.arena.store) (p := 1) rfl
  have done := step ⟨update_at_gap [3] [] single.entries (some [44]) none gap
    (pair 44).sorted single.sorted, leafOk⟩
  exact ⟨done.2.1, rfl, rfl, Compound.removeOnDrop.2.2.2.2⟩

end MVCC.HeldGuard.Client

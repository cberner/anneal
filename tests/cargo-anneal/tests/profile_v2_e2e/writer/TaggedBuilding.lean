-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TaggedSegment

namespace FirstInsert.Tagged
open Trusted.MirSemantics Update Update.Machine EditCheck CallPause

variable {fixed : Bool} {n k : Nat} {ids : List Nat} {x y z : StateTb}

-- The first budget measures raw transitions from boot. The second
-- measures the builder check, including one stop test per segment.
structure Building (fixed : Bool) (source : StateTb) (n k : Nat) (ids : List Nat)
    (s : StateTb) : Prop where
  raw : Through fixed n ids s
  path : Prefix (test fixed) 3 skip k source s () ()

theorem Through.beginBuild (p : Through fixed n ids x) :
    Building fixed x n 0 ids x :=
  ⟨p, fun _ _ _ _ h => h⟩

theorem Building.next (p : Building fixed x n k ids y) (m : Nat) (more : List Nat)
    (got : segment (test fixed) m more y = some z) :
    Building fixed x (m+n) (m+1+k) (ids ++ more) z := by
  obtain ⟨hit, paid⟩ := joined _ got
  exact ⟨p.raw.next m more hit, p.path.next (prefixOf paid)⟩

noncomputable def leave (fixed : Bool) (m : Nat) (x y : StateTb) :=
  finish (test fixed) 3 skip m y () (linked (task fixed) x)

theorem Building.returned (p : Building fixed x n k ids y)
    (atLeaf : enterLeaf fixed = some x) (depth : (machine fixed).depth x = 3)
    (m : Nat) (budget : 3600 = m + k)
    (last : leave fixed m x y = some (z, ())) {view read page out : StateTb}
    (post : resumed fixed z = some (proposed fixed z))
    (built : afterBuild fixed z = some (beforeView fixed view))
    (seen : viewing fixed view = some (beforeRead fixed read))
    (got : reading fixed read = some (beforePage fixed page))
    (exit : workerExit fixed page = some (answer out))
    (accepted : wrappers fixed out = true) :
    (task fixed).check (method fixed) (init fixed) = true := by
  have observed := Prefix.finished (w := task fixed) p.path depth budget last
  exact splitAtCall (stop := builder) atLeaf observed.2 post
    (continued built (continued seen (continued got exit))) accepted

end FirstInsert.Tagged

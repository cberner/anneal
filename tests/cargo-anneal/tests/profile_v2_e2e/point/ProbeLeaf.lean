-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProbeBounds
import FlowVerify

namespace Point
open Spec Dispatch Trusted.MirSemantics

def headRegs (a : List Data) (q : Bytes) (lo hi : Nat) :=
  pack [(1, .fields a), (2, .bytes q), (3, .word lo), (4, .word hi)]

-- The only live values at the back edge are the accessor, the query
-- and the two endpoints. Both instantiations run this same loop.
theorem positionLoop (fixed : Bool) (a : List Data)
    {page offset ks cmp q lo hi probes i hit}
    (small : ks.length < 65536)
    (ok : Checked page offset ks cmp q lo hi probes i hit) :
    Flow (positionBody fixed) probeMask (pair i hit) 2 (headRegs a q lo hi)
      (calls fixed false (.fields a) q probes) := by
  induction ok with
  | miss =>
    cases fixed <;>
      exact .tick rfl (.no (Nat.lt_irrefl _))
        (.tick rfl .jump (.tick rfl .jump (.tick rfl .jump (.done rfl rfl))))
  | hit w =>
    rw [w.middle]
    cases fixed <;>
      exact .tick rfl (.yes w.lt) (.tick rfl .jump (.tick rfl .call (.tick rfl .call
        (.tick rfl .jump (.tick rfl .jump (.done rfl rfl))))))
  | left w _ _ ih =>
    rw [w.middle] at ih ⊢
    cases fixed <;>
      exact .tick rfl (.yes w.lt) (.tick rfl .jump (.tick rfl .call (.tick rfl .call
        (.tick rfl .jump (.tick rfl .jump (.tick rfl .jump ih))))))
  | right w _ _ ih =>
    have add := w.increment small
    rw [w.middle] at ih add ⊢
    cases fixed <;>
      exact .tick rfl (.yes w.lt) (.tick rfl .jump (.tick rfl .call (.tick rfl .call
        (.tick rfl .jump (.tick rfl (.check add) (.tick rfl .jump (.tick rfl .jump
          ih)))))))

theorem positionRun (fixed : Bool) (a : List Data)
    {page offset ks cmp q n probes i hit}
    (small : ks.length < 65536)
    (ok : Checked page offset ks cmp q 0 n probes i hit) :
    Route (positionBody fixed) probeMask [.fields a, .bytes q]
      (.call 29 [.fields a] (.word n) :: calls fixed false (.fields a) q probes)
      (pair i hit) := by
  have loop := positionLoop fixed a small ok
  cases fixed <;> exact .tick rfl .call (.tick rfl .jump loop)

theorem findRun (fixed : Bool) (a : List Data) (q : Bytes) (i : Nat)
    (hit : Bool) :
    let args := [Data.fields a, Data.bytes q]
    Route (findBody fixed) straight args
      [.call (if fixed then 47 else 39) args (pair i hit)] (index i hit) := by
  cases fixed <;> cases hit <;>
    exact .tick rfl .call (.tick rfl .jump (.tick rfl .jump (.done rfl rfl)))

end Point

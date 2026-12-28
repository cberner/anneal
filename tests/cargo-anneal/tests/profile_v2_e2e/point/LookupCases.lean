-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LookupLoop

namespace Point
open Spec Dispatch

theorem lookupMiss (fixed : Bool) (tree : List Data) (fallback : Snapshot)
    (c : Config) (q : Bytes) (r : Snapshot) (owned : Bool)
    {i : Nat} (room : i < 128) (kind : r.image.head? = some 1) (n j : Nat) :
    Loop fixed tree fallback q r owned i (ok absent)
      (leafCalls fixed c q r n j false ++ release owned r) := by
  have done := finish fixed r owned (ok absent)
  refine leafStep fixed tree fallback q r owned room kind ?_
  cases fixed <;>
    exact .tick rfl .call (.tick rfl .call (.tick rfl .call (.tick rfl .call (.tick rfl .call
      (.tick rfl .jump (.tick rfl .jump done))))))

theorem lookupHit (fixed : Bool) (tree : List Data) (fallback : Snapshot)
    (c : Config) (q : Bytes) (r : Snapshot) (owned : Bool)
    {i : Nat} (room : i < 128) (kind : r.image.head? = some 1)
    (n j : Nat) (g : Guard) :
    Loop fixed tree fallback q r owned i (ok (present g.repr))
      (leafCalls fixed c q r n j true ++
        mapped fixed r (leafArgs c r.image n) j g :: release owned r) := by
  have done := finish fixed r owned (ok (present g.repr))
  refine leafStep fixed tree fallback q r owned room kind ?_
  cases fixed <;>
    exact .tick rfl .call (.tick rfl .call (.tick rfl .call (.tick rfl .call (.tick rfl .call
      (.tick rfl .mapped (.tick rfl .jump done))))))

def inputs (req : ReadArgs) (root size : Data) :=
  [resolver, transaction, root, size, req.hint, unit, unit]

theorem lookupFail (req : ReadArgs) (fixed : Bool) (slot header : Data) (fallback : Snapshot)
    (c : Config) (q : Bytes) (r : Snapshot) (owned : Bool)
    {i : Nat} (room : i < 128) (kind : r.image.head? = some 2)
    (n j : Nat) (next : Page) (e : Data) :
    Loop fixed (inputs req slot header) fallback q r owned i (err e)
      (branchCalls req fixed c q r n j next (err e) ++ release owned r) := by
  have done := finish fixed r owned (err e)
  refine branchStep fixed _ fallback q r owned room kind ?_
  cases fixed <;>
    exact .tick rfl .call (.tick rfl .call (.tick rfl .call (.tick rfl .call (.tick rfl .jump
      (.tick rfl .jump (.tick rfl .jump (.tick rfl .jump (.tick rfl .jump done))))))))

theorem lookupChild (req : ReadArgs) (fixed : Bool) (slot header : Data) (fallback : Snapshot)
    (c : Config) (q : Bytes) (r : Snapshot) (owned : Bool)
    {i : Nat} (room : i < 128) (kind : r.image.head? = some 2)
    (n j : Nat) (next : Snapshot) {out : Data} {rest : List Event}
    (walk : Loop fixed (inputs req slot header) (original fallback r owned) q
      next true (i + 1) out rest) :
    Loop fixed (inputs req slot header) fallback q r owned i out
      (branchCalls req fixed c q r n j next.page (ok next.handle) ++
        release owned r ++ rest) := by
  refine branchStep fixed _ fallback q r owned room kind ?_
  cases fixed <;> cases owned
  all_goals
    first
    | exact .tick rfl .call (.tick rfl .call (.tick rfl .call (.tick rfl .call (.tick rfl .jump
        (.tick rfl .jump (.tick rfl .jump (.tick rfl .jump (.tick rfl .jump
          walk))))))))
    | exact .tick rfl .call (.tick rfl .call (.tick rfl .call (.tick rfl .call (.tick rfl .jump
        (.tick rfl .jump (.tick rfl .jump (.tick rfl .call (.tick rfl .jump (.tick rfl .jump
          walk)))))))))

end Point

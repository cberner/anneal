-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicIsolation

namespace MVCC.PublicIsolation.Client
open Isolation PublicMap
open GuardOps (State)

variable {f : File} {x y z : State} {s t u : ServiceOps.State} {xs zs : Steps}
  {g i : Handle} {a b : Snap}

-- Different owners, arbitrary commit boundaries and different numbers
-- of operations on either side.
theorem point (law : Law) (ok : Valid (api f) x) (mem : NativeDispatch.Usable (api f) x s)
    (left : Retained f x s xs y t g a) (right : Retained f x s zs z u i b)
    (key : Blob) (answer : Option Blob)
    (hit : (api f).read y.store a.root (.point key) (.point answer)) :
    (api f).read z.store b.root (.point key) (.point answer) ∧
    answer = get x.current.user.data key := by
  obtain ⟨_, _, _, one, pair⟩ := law f x s ok mem
  have eq := (((one _ _ _ _ _ left).reply _ _).mp hit).2
  exact ⟨((pair _ _ _ _ _ _ _ _ _ _ left right).1 _ _).mp hit, Answer.point.inj eq⟩

theorem missing (law : Law) (ok : Valid (api f) x) (mem : NativeDispatch.Usable (api f) x s)
    (retained : Retained f x s xs y t g a) (absent : bindingAt f x = none)
    (l r : Bound) :
    ¬(api f).read y.store a.root (.scan l r true) (.rows []) := by
  obtain ⟨_, _, _, _, pair⟩ := law f x s ok mem
  exact (pair _ _ _ _ _ _ _ _ _ _ retained retained).2.2.1 absent _ _

theorem vacant (law : Law) (ok : Valid (api f) x) (mem : NativeDispatch.Usable (api f) x s)
    (retained : Retained f x s xs y t g a) (empty : bindingAt f x = some none)
    (l r : Bound) :
    (api f).read y.store a.root (.scan l r true) (.rows []) := by
  obtain ⟨_, _, _, _, pair⟩ := law f x s ok mem
  exact ((pair _ _ _ _ _ _ _ _ _ _ retained retained).2.2.2 empty (.scan l r true)).1

end MVCC.PublicIsolation.Client

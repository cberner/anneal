-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PageRoutes

namespace MVCC.PageRoutes.Client
open Reclaim PublicMap TableBytes

-- An attempted build on a private but detached page is not a
-- reservation. Compare the very first request so the rejected
-- allocation cannot hide in the tail of a batch.
theorem detached {f s h x p old rows out rs v j y}
    (recorded : Trace f s h x (⟨p, .buildLeaf old rows⟩ :: rs) (out :: v) j y) :
    number p ∉ h.ledger.members := by
  cases recorded with
  | step _ issued _ _ =>
    cases issued with
    | allocate _ absent _ => exact absent

theorem inPlace {f s h x p l r k old value out rs v j y}
    (recorded : Trace f s h x (⟨p, .patch p l r k old value⟩ :: rs) (out :: v) j y) :
    number p ∈ h.ledger.members := by
  cases recorded with
  | step _ issued _ _ =>
    change Action _ _ _ _ p (kind p (.patch p l r k old value)) _ _ _ at issued
    simp only [kind, ite_true] at issued
    cases issued with
    | edit _ member _ => exact member

-- Equal bytes and equal destination are insufficient to replace
-- an in-place patch with a copy from another page.
theorem copied {f s h x p src l r k old value out rs v j y}
    (other : PageScope.key p ≠ PageScope.key src)
    (recorded : Trace f s h x (⟨p, .patch src l r k old value⟩ :: rs) (out :: v) j y) :
    number p ∉ h.ledger.members := by
  cases recorded with
  | step _ issued _ _ =>
    change Action _ _ _ _ p (kind p (.patch src l r k old value)) _ _ _ at issued
    rw [kind, ite_eq_right other] at issued
    cases issued with
    | allocate _ absent _ => exact absent

end MVCC.PageRoutes.Client

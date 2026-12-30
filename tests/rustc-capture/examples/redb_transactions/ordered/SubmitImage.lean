-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TagImage
import SubmitRun

namespace MVCC.SubmitImage
open SubmitRun SubmitCalls

-- Keep every invocation from commit to the action on latch drop.
-- Nested calls are joined by their result tags. Their actual nesting,
-- including the primitive service returns, is part of the call ABI.
structure Calls (M : Type) where
  outer : TagImage.Invocation M
  checked : TagImage.Invocation M
  arm : TagImage.Invocation M
  helper : TagImage.Invocation M
  latch : TagImage.Invocation M
  release : TagImage.Invocation M
  action : TagImage.Invocation M

variable {M : Type}

structure Started (i : Calls M) (q t : Bool) (r : Replies) : Prop where
  dispatch : TagImage.Accepts i.helper (helper q t r)
  latch : TagImage.Accepts i.latch (latched r.route.failed)
  arm : TagImage.Accepts i.arm armed
  release : TagImage.Accepts i.release (SubmitRun.release r.route.failed)
  action : TagImage.Accepts i.action (onDrop r.route.failed)
  enter : TagImage.Accepts i.checked (checked r.route.failed)
  call : TagImage.Accepts i.outer (outer r.route.failed)

structure Linked (i : Calls M) (q t : Bool) (r : Replies) (s : Stack) : Prop where
  dispatch : TagImage.Bound i.helper (helper q t r) s.helper
  latch : TagImage.Bound i.latch (latched r.route.failed) s.latch
  arm : TagImage.Bound i.arm armed s.arm
  release : TagImage.Bound i.release (SubmitRun.release r.route.failed) s.release
  action : TagImage.Bound i.action (onDrop r.route.failed) s.action
  enter : TagImage.Bound i.checked (checked r.route.failed) s.checked
  call : TagImage.Bound i.outer (outer r.route.failed) s.outer

structure Applied (i : Calls M) (q t : Bool) (r : Replies) (s : Stack) : Prop where
  link : Linked i q t r s
  bound : Bound q t r.route s
  seen : Seen q t r.route s
  selection : Selected q t r.route s
  invalid : invalidated s = r.route.failed
  returned : i.outer.output.result = .result (invalidated s)

-- Unused service replies can vary. Dispatch, the cause of failure
-- and the final store cannot, even with a newly constructed stack.
def Law :=
  (∀ q t r, ∃ i : Calls TagImage.Memory, Started i q t r) ∧
  ∀ M (i : Calls M) q t r, Started i q t r →
    (∃ s, Applied i q t r s) ∧
    (∀ s, Bound q t r.route s → Applied i q t r s) ∧
    ∀ k u a, Started i k u a → k = q ∧ u = t ∧ a.route = r.route

end MVCC.SubmitImage

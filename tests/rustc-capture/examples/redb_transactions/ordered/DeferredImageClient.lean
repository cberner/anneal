-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import DeferredImage
import TagImageProof
import PinRunProof

namespace MVCC.DeferredImage
open Outcome DeferredCalls

variable {M : Type} {more : Bool} {r : Deferred}

theorem available (more r) : ∃ i : Option (TagImage.Invocation TagImage.Memory),
    Adding more r i := by
  cases r with
  | register p =>
    obtain ⟨i, start⟩ := TagImage.available _ (PinRun.Client.checked more p)
    exact ⟨some i, start⟩
  | _ => exact ⟨none, trivial⟩

theorem register {i : TagImage.Invocation M} {p}
    (start : TagImage.Accepts i (PinRun.register more p)) :
    ∃ t, TagImage.Bound i (PinRun.register more p) t :=
  (TagImage.law.2 _ _ Links.law.allPublishMir.link_register
    (PinRun.law.1 more p) _ i start).1

theorem added {i : Option (TagImage.Invocation M)} (start : Adding more r i) :
    ∃ t, Added more r i t ∧ PinCall more r t := by
  cases r with
  | register p =>
    cases i with
    | none => cases start
    | some i =>
      obtain ⟨t, checked⟩ := register (i := i) (p := p) (more := more) start
      exact ⟨some t, checked, ((PinRun.law.1 more p).2.1 t).mpr checked.seen⟩
  | _ =>
    cases i with
    | none => exact ⟨none, trivial, trivial⟩
    | some _ => cases start

theorem same {i : Option (TagImage.Invocation M)} {other : Deferred}
    (start : Adding more r i) (again : Adding more other i) (ioEq : io other = io r) :
    other = r := by
  cases i with
  | none =>
    cases other with
    | register _ => cases again
    | io | lookup =>
      cases r with
      | register _ => cases start
      | io | lookup => first | rfl | cases ioEq
  | some i =>
    cases other with
    | io | lookup => cases again
    | register p =>
      cases r with
      | io | lookup => cases start
      | register k =>
        obtain ⟨_, left⟩ := register (i := i) (p := p) (more := more) again
        obtain ⟨_, right⟩ := register (i := i) (p := k) (more := more) start
        have eq := left.decisions.symm.trans right.decisions
        cases p <;> cases k <;> first | rfl | cases eq

end MVCC.DeferredImage

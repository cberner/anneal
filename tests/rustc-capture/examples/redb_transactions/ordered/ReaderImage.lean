-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TagImage
import LiveDriver

namespace MVCC.ReaderImage
open GuardOps ReaderLive PublicMap

-- One memory interpretation per frame. The caller's service replies
-- must describe the actual nested results for this attempt. Numeric
-- branch choices and synthetic call records are not inputs.
structure Calls (M : Type) where
  outer : TagImage.Invocation M
  allocated : TagImage.Invocation M
  register : TagImage.Invocation M

variable {M : Type}

def beginCase (a : Attempt) := ReaderRun.outer (failure a) (ReadService.pageError a)
def registerCase (a : Attempt) := ReaderRun.register (ReadService.registry a)

structure Started (i : Calls M) (a : Attempt) : Prop where
  outer : TagImage.Accepts i.outer (beginCase a)
  allocated : TagImage.Accepts i.allocated (ReaderRun.acquire (failure a))
  register : TagImage.Accepts i.register (registerCase a)

structure Linked (i : Calls M) (a : Attempt) (s : Stack) : Prop where
  outer : TagImage.Bound i.outer (beginCase a) s.outer
  allocated : TagImage.Bound i.allocated (ReaderRun.acquire (failure a)) s.allocated
  register : TagImage.Bound i.register (registerCase a) s.register

-- A constructor failure can leave the register call successful. The
-- outer result distinguishes it from a normal acquisition. The count
-- bound also applies when the constructor will compensate on failure.
structure Applied (f : File) (x : State) (service : ServiceOps.State) (i : Calls M)
    (a : Attempt) (stage : Stage) (s : Stack) : Prop where
  linked : Linked i a s
  nested : s.stage = stage
  returns : ReadService.Returns x s a
  live : LiveDriver.Checked f ⟨x, service, .acquire s a, (attempt x a).2, service⟩
  result : Derived f x service s a

def Law :=
  (∀ x (r : ReadService.Replies), ∃ i : Calls TagImage.Memory, ∃ stage,
    Started i (r.attempt x) ∧ ReadService.Inner x stage (r.attempt x)) ∧
  ∀ M (i : Calls M) a, Started i a →
    (∀ b, Started i b → b = a) ∧
    ∀ f x service, LiveDriver.Ready f x service → ReadService.Fits x a →
      ∀ stage, ReadService.Inner x stage a → ∃ s, Applied f x service i a stage s

end MVCC.ReaderImage

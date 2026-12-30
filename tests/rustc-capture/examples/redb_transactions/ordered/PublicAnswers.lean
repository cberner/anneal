-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicDriver

namespace MVCC.PublicAnswers
open Isolation PublicMap PublicIsolation QueryCalls OrderedCalls
open GuardOps (State)

def Request : Query → Prop
  | .point k => k.length < 2 ^ 63
  | .scan lo hi _ => BoundOK lo ∧ BoundOK hi

def Answers (f : File) (x : State) (s : Store) (r : Root) :=
  (∀ slot, Lookup f s r slot ↔ slot = bindingAt f x) ∧
  ∀ q, Request q → ∀ a, Reply f s r q a ↔
    (bindingAt f x).isSome = true ∧ a = expected x.current.user.data q

def Law :=
  ∀ f x n dir h tree y t a, SharedView.ReaderAt f x n dir h tree y t a →
    Answers f x y.store a.root

end MVCC.PublicAnswers

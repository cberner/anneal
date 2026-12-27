-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryCutsSpec

namespace Direct
open Spec Dispatch TreeEdit TreeFlow PageLog TreeFlow.Grow TreeFlow.RemovePath

-- Written uses the transaction's private image, even if the insert
-- guard still retains a writable lease. The cache claim applies only
-- after releasing the guard unchanged (see EntryVisibilitySpec).
def Written {σ : Type} (a : Backend σ) (c : Config) (x : σ)
    (d : Directory) (rs : List Request) (post : Store → Prop) :=
  (∃ y, Run a c x rs y) ∧
  ∀ y, Run a c x rs y → a.Tracks y (final d rs) ∧ post (a.read y)

-- The release adapter owes one successful erase and publication iff
-- remove_on_drop was selected. This is a separate boundary from the
-- call returning the guard. No data edit is due on any other path.
def Release {σ : Type} (a : Backend σ) (c : Config) (held : σ)
    (j : Job) (y : σ) :=
  if j.delayed then
    ∃ out, effect c (a.read held) j.a.p (.erase j.xs j.a.ids true) = some out ∧
      a.publish held j.a.p out y
  else y = held

-- The held read below inspects the guard's own image before erasure.
def Guarded {σ : Type} (a : Backend σ) (c : Config) (x : σ)
    (d : Directory) (before : List Request) (j : Job) (post : Store → Prop) :=
  (∃ held, Run a c x before held) ∧
  ∀ held, Run a c x before held →
    a.Tracks held (final d before) ∧
    (j.delayed = true → a.read held j.a.p = some j.a.page) ∧
    (∃ y, Release a c held j y) ∧
    ∀ y, Release a c held j y →
      Run a c held j.pending y ∧ Run a c x (before ++ j.pending) y ∧
      a.Tracks y (final d (before ++ j.pending)) ∧ post (a.read y)

end Direct

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiStepSpec

namespace TableProgress.Multi
open Spec Dispatch Point TableApi

-- A service decision is per unprocessed suffix, before that page is
-- freed. The iterator itself ranges over exactly the original vector.
abbrev Free := List Data → Bool

def get (op : Service) (it v : Data) : TableApi.Event := ⟨op, [it], v⟩
def attempt (p : Pool) (x : Data) (b : Bool) : TableApi.Event :=
  ⟨.tryFree, [p.allocator, x, p.tracker], .word (if b then 1 else 0)⟩
def defer (p : Pool) (x : Data) : TableApi.Event := ⟨.deferPage, [p.list, x], unit⟩

def release (p : Pool) (op : Service) (it : Data) (free : Free) :
    List Data → List TableApi.Event
  | [] => [get op it absent]
  | x :: rest =>
    let b := free (x :: rest)
    let tail := release p op it free rest
    get op it (present x) :: attempt p x b :: if b then tail else defer p x :: tail

def lock (p : Pool) : TableApi.Event := ⟨.lock, [p.list], Point.ok p.list⟩
def dropValue (inner : Data) : TableApi.Event := ⟨.dropValue, [present inner], unit⟩

-- Drop the live range before trying to free any of its pages. No lock
-- is acquired when the destructor has only the iterator to release.
def Final (p : Pool) (inner : Data) (n : Nat) (free : Free) :=
  let tail := if p.retired.isEmpty then [] else
    lock p :: release p .pageNext (.vector p.retired) free p.retired
  Returns .multiDrop [values p inner n] (dropValue inner :: tail) unit

def tree (p : Pool) (root : Data) := Data.fields
  [root, p.allocator, p.tracker, p.list, .vector p.retired, unit, unit]

def drain (p : Pool) (it : Data) : TableApi.Event :=
  ⟨.drain, [.vector p.retired, unit], it⟩

def Drain (p : Pool) (root it : Data) (free : Free) :=
  let calls := if p.retired.isEmpty then [] else
    lock p :: drain p it :: release p .drainNext it free p.retired
  Writes .drainFreed [tree p root] calls unit (tree {p with retired := []} root)

def Finished (p : Pool) (inner : Data) (n : Nat) :=
  metadata (values p inner n) n ∧ ∀ free, Final p inner n free

def FreeLaw := (∀ p inner n free, Final p inner n free) ∧ (∀ p root it free, Drain p root it free)

end TableProgress.Multi

-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import QueryCalls
import GuardOps

namespace MVCC.ReaderEvents
open Isolation GuardOps PublicMap QueryCalls

-- Handles for the selected table come from the saved directory.
-- Other names can keep a snapshot live but cannot read this name.
def Allowed (f : File) (s : Store) (r : Root) : Kind → Prop
  | .table => Opened f s r
  | .value => False
  | .otherTable => r.isSome = true ∧ f.other s r .otherTable
  | .untyped => r.isSome = true ∧ f.other s r .untyped
  | .multimap => r.isSome = true ∧ f.other s r .multimap
  | _ => True

inductive Invoke (f : File) (x : State) : Access → State → Prop where
  | start (a : Attempt) : Invoke f x (attempt x a).1 (attempt x a).2
  | reject : Invoke f x .reject x
  | attach {i g} (parent : Handle) (k : Kind)
      (atI : x.db.readers.active i = some g) (live : parent ∈ g.users)
      (kind : dependent parent.kind k) (opened : Allowed f x.store g.snap.root k) :
      Invoke f x (.attach i parent ⟨x.db.readers.next, k⟩)
        (x.readers (x.db.readers.attach i g k))
  | owned {i g} (parent : Handle) (action : Take)
      (atI : x.db.readers.active i = some g) (live : parent ∈ g.users)
      (kind : parent.kind = action.parent) (seen : Yield f x.store g.snap.root action) :
      Invoke f x (.owned i parent action) (x.collect i g action.output)
  | drop {i g} (h : Handle) (atI : x.db.readers.active i = some g)
      (live : h ∈ g.users) :
      Invoke f x (.drop i h) (x.readers (x.db.readers.release i g h))
  | answer {i h s} (q : Query) (v : Answer) (has : x.owns i h s)
      (use : serves h.kind q) (seen : Reply f x.store s.root q v) :
      Invoke f x (.answer i h q v) x

def Law := ∀ f x, Valid (api f) x →
  (∀ a, let pair := attempt x a
    execute x a = some (result x pair.1 pair.2) ∧ Invoke f x pair.1 pair.2) ∧
  (∀ op y, Invoke f x op y → Reading (api f) x op y ∧ Effect x op y) ∧
  ∀ s r, Opened f s r → (api f).present s r

end MVCC.ReaderEvents

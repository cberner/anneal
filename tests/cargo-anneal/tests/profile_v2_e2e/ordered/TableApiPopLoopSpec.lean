-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiEditSpec
import CursorSpec

namespace TableApi.Pop
open Spec Dispatch Point

-- Pop uses the single-slot deletion controller, not a second search
-- for the selected key. Each Hop names an actual parent page, child
-- index and intermediate deletion result in leaf-to-root order.
abbrev Hop := TreeFlow.Driver.Hop

def erase (op leaf : Data) (i : Nat) (result : Data) : Event :=
  ⟨.eraseSlot, [op, leaf, .word i, .word 1, .word 1], result⟩

def advance (path result : Data) : Event := ⟨.revNext, [.fields [path]], result⟩

def repair (op : Data) (h : Hop) (child result : Data) : Event :=
  ⟨.repair, [op, h.parent.a.old, .word h.parent.i, child], result⟩

def install (op root : Data) (n : Nat) (result : Data) : Event :=
  ⟨.commitEdit, [op, root, .word (n - 1)], result⟩

-- The fault oracle on the remaining path includes failure on final
-- installation (the empty suffix). Stop at the first error. There is
-- no fuel or trace input and no claim of rollback on a storage error.
def ascend (op path key value : Data) (n : Nat) (fault : List Hop → Option Data) :
    List Hop → Data → List Event × Data
  | [], r =>
    match fault [] with
    | none => ([advance path absent, install op r n (ok unit)], ok (.fields [key, value]))
    | some e => ([advance path absent, install op r n (err e)], err e)
  | h :: hs, r =>
    let select := advance path (present h.entry)
    match fault (h :: hs) with
    | some e => ([select, repair op h r (err e)], err e)
    | none =>
      let rest := ascend op path key value n fault hs h.after
      (select :: repair op h r (ok h.after) :: rest.1, rest.2)

def body (c : Config) (p : Page) (sum n : Nat) :=
  Update.operation c (present (TreeFlow.header p sum n))

def PopLoop (c : Config) (p : Page) (sum n : Nat) (leaf : Data) (i : Nat)
    (hs : List Hop) (result key value : Data) :=
  let op := body c p sum n
  let path := TreeFlow.Driver.path hs
  let args := [op, leaf, path, Data.word i]
  let start := erase op leaf i (ok (.fields [result, present key, value]))
  (∀ e, Returns .popLeaf args [erase op leaf i (err e)] (err e)) ∧
  (∀ fault, let run := ascend op path key value n fault hs result
            Returns .popLeaf args (start :: run.1) run.2) ∧
  let run := ascend op path key value n (fun _ => none) hs result
  run.2 = ok (.fields [key, value])

def LoopLaw := ∀ c p sum n, 0 < n → ∀ leaf i hs result key value,
  PopLoop c p sum n leaf i hs result key value

end TableApi.Pop

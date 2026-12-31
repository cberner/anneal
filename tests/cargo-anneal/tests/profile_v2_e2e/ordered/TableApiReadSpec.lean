-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiRunSpec
import EndpointSpec
import OwnedSpec

namespace TableApi
open Spec Dispatch Point

-- The transaction field denotes the identity returned by transaction_guard.
-- Freed pages, allocator and tracker are separate handles, not page images.
structure Handles where
  name : Data
  allocator : Data
  freed : Data
  scratch : Data
  tracker : Data

def writer (h : Handles) (root : Data) :=
  Data.fields [h.name, transaction, .fields [h.allocator, transaction, root,
    h.freed, h.scratch, h.tracker, unit, unit]]

-- BtreeMut::read_tree always requests PageHint::None (tag 0).
-- ReadTransaction::open_table passes Clean (tag 1). Index receivers
-- by the forwarded tag so the same rows cover both paths, including
-- read-only calls on a snapshot with the writer's hint.
def request (sum : Nat) : ReadArgs := ⟨0, sum⟩

def emptyTree (hint : Nat) := receiver (.tagged hint []) absent absent

def treeAt (sum : Nat) (r : Snapshot) (n hint : Nat) :=
  cached ⟨hint, sum⟩ r n

def retain : Event := ⟨.cloneTx, [transaction], transaction⟩

def opening (h : Handles) (root out : Data) : List Event :=
  [retain, ⟨.resolver, [h.allocator], resolver⟩,
    ⟨.fresh, [root, .tagged 0 [], transaction, resolver], out⟩]

-- An error before the read releases the temporary owners (Created) and
-- propagates unchanged. In particular, it must not be reported as a miss.
def OpenError (h : Handles) (root key e : Data) :=
  let w := writer h root
  let es := opening h root (err e)
  Run .writeGet [w, key] es (err e) ∧ Run .writeFirst [w] es (err e) ∧
  Run .writeLast [w] es (err e) ∧ Run .writeLen [w] es (err e) ∧
  Run .writeEmpty [w] es (err e)

def Count (tb fixed : Bool) (h : Handles) (root tree : Data) (xs : List Entry) :=
  let value := ok (.word xs.length)
  let es := opening h root (ok tree) ++ [⟨.len, [tree], value⟩]
  TableRead.lengthCalls (TableRead.program tb) fixed (if fixed then 35 else 34)
    [tree] value ∧ Run .writeLen [writer h root] es value ∧
  Run .writeEmpty [writer h root] es (ok (.test (xs = [])))

def OwnedResult : Reply → Data
  | .miss => ok absent
  | .failed _ e => err e
  | .hit g => ok (present (TableRead.Owned.wrap g transaction))

def ownedCalls : Reply → List Event
  | .hit _ => [retain]
  | _ => []

-- The executions can pass different hints to the resolver, but must
-- agree on the exact reply. Only an owned hit creates another transaction
-- owner. The returned owner keeps the guard live after the table drops.
def LookupAt (tb fixed : Bool) (c : Config) (cmp : Compare) (s : Store)
    (h : Handles) (root : Data) (tree : Nat → Data) (xs : List Entry)
    (k : Bytes) (fault : Fault) (reply : Reply) :=
  let key := asValue fixed k
  let event := fun hint => Event.mk .get [tree hint, key] reply.result
  (∀ hint, Execution fixed c cmp s fault (tree hint) k reply.result) ∧
  Correct fixed fault (lookup k xs) reply ∧
  Run .writeGet [writer h root, key] (opening h root (ok (tree 0)) ++ [event 0])
    reply.result ∧
  (∀ hint, Run .readGetOwned [TableRead.table h.name (tree hint), key]
    (event hint :: ownedCalls reply) (OwnedResult reply)) ∧
  ∀ g, reply = .hit g → ∃ v, lookup k xs = some v ∧
    TableRead.Owned.Build (TableRead.program tb) fixed g transaction
      (TableRead.Owned.wrap g transaction) ∧
    ∀ b, Held g.source b → ∀ out,
      TableRead.Owned.Read (TableRead.program tb) fixed g b
        (TableRead.Owned.wrap g transaction) out ↔ out = asValue fixed v

def Lookup (tb fixed : Bool) (c : Config) (cmp : Compare) (s : Store)
    (h : Handles) (root : Data) (tree : Nat → Data) (xs : List Entry) :=
  ∀ k, typed fixed k → ∀ fault, ∃ reply : Reply,
    LookupAt tb fixed c cmp s h root tree xs k fault reply

def Edge (tb fixed last : Bool) (c : Config) (s : Store) (h : Handles)
    (root tree : Data) (fault : Fault) (out : Data) :=
  let p := TableRead.program tb
  TableRead.RunAt p (TableRead.Edge.start fixed last)
    (TableRead.Edge.calls p fixed last (TableRead.Edge.raw c s fault) 128) [tree] out ∧
  Run (if last then .writeLast else .writeFirst) [writer h root]
    (opening h root (ok tree) ++ [⟨if last then .last else .first, [tree], out⟩]) out

def Reads (tb fixed : Bool) (c : Config) (cmp : Compare) (s : Store)
    (h : Handles) (sum : Nat) : Option View → Prop
  | none =>
    (∀ hint, Empty ⟨hint, sum⟩ fixed) ∧ Count tb fixed h absent (emptyTree 0) [] ∧
    Lookup tb fixed c cmp s h absent emptyTree [] ∧
    ∀ last fault, Edge tb fixed last c s h absent (emptyTree 0) fault (ok absent)
  | some t => ∃ image, s t.root = some image ∧
    let req := request sum
    let r : Snapshot := ⟨t.root, image⟩
    let root := present (header req t.root t.rows.length)
    let tree := treeAt sum r t.rows.length
    (∀ hint, Created ⟨hint, sum⟩ fixed r t.rows.length) ∧
    (∀ key e, OpenError h root key e) ∧
    Count tb fixed h root (tree 0) t.rows ∧ Lookup tb fixed c cmp s h root tree t.rows ∧
    ∀ last fault, ∃ reply,
      TableRead.Edge.Descent last c s fault r reply ∧
      TableRead.Edge.Correct fixed last s fault t reply ∧
      Edge tb fixed last c s h root (tree 0) fault reply.result

def ReadLaw := ∀ tb fixed c cmp, Types fixed c → KeyOrder c cmp →
  ∀ s d root, Update.Valid c s d root → (Update.rows root).length < 2 ^ 64 →
  ∀ h sum, Reads tb fixed c cmp s h sum root

end TableApi
